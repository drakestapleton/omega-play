#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# gate.sh — Fail-closed verification gate for drakestapleton/omega-play

set -eu

REPO_ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LOCK_FILE="$REPO_ROOT/OMEGA_CORE.lock"
BUILD_DIR="$REPO_ROOT/build"
WORK_DIR="$REPO_ROOT/work"
OMC_BIN="${OMC_BIN:-/home/antigravity/drakestapleton/omega-mv/seed/out/omc}"

mkdir -p "$BUILD_DIR" "$WORK_DIR"

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

verify_lock() {
    lock_path="$1"
    omc_path="$2"
    [ -f "$lock_path" ] || return 1
    [ -x "$omc_path" ] || return 1
    want_sha=$(awk -F= '/^OMC_SHA256=/{print $2}' "$lock_path")
    want_abi=$(awk -F= '/^ABI_VERSION=/{print $2}' "$lock_path")
    [ -n "$want_sha" ] || return 1
    [ "$want_abi" = "OMEGA_ABI_2.0" ] || return 1
    got_sha=$(sha256sum "$omc_path" | awk '{print $1}')
    [ "$got_sha" = "$want_sha" ] || return 1
    return 0
}

# 1. Architecture detection & pinned omc SHA-256 check
ARCH=$(uname -m)
case "$ARCH" in
    x86_64|amd64)
        command -v qemu-aarch64-static >/dev/null 2>&1 || fail "qemu-aarch64-static required on x86_64"
        OMC_RUN="qemu-aarch64-static $OMC_BIN"
        HOST_IS_X86=1
        ;;
    aarch64|arm64)
        OMC_RUN="$OMC_BIN"
        HOST_IS_X86=0
        ;;
    *)
        fail "unsupported host architecture: $ARCH"
        ;;
esac

verify_lock "$LOCK_FILE" "$OMC_BIN" || fail "omc SHA-256 or ABI mismatch against OMEGA_CORE.lock"
echo "PASS lock_verify omc_sha256=$(awk -F= '/^OMC_SHA256=/{print $2}' "$LOCK_FILE") arch=$ARCH"

# Negative control: tampered lock file MUST be refused fail-closed
sed 's/^OMC_SHA256=.*/OMC_SHA256=0000000000000000000000000000000000000000000000000000000000000000/' \
    "$LOCK_FILE" > "$WORK_DIR/tampered.lock"
if verify_lock "$WORK_DIR/tampered.lock" "$OMC_BIN"; then
    fail "tampered OMEGA_CORE.lock was NOT refused"
fi
echo "PASS neg_control_tampered_lock_refused"

# 2. Deterministic 2x compilation for AArch64 and target x86linux
OM_SOURCES="$REPO_ROOT/om/deck_cbf.om $REPO_ROOT/om/arboris_prefetch.om $REPO_ROOT/om/sched_plan.om $REPO_ROOT/om/frame_pace.om $REPO_ROOT/om/omega_play_main.om"

compile_a64() {
    out="$1"
    { printf 'om2\n'; cat $OM_SOURCES; } | $OMC_RUN > "$out" 2> "$WORK_DIR/a64.err" \
        || fail "AArch64 omc compile failed: $(cat "$WORK_DIR/a64.err")"
    chmod +x "$out"
}

compile_x86() {
    out="$1"
    { printf 'target x86linux\nom2\n'; cat $OM_SOURCES; } | $OMC_RUN > "$out" 2> "$WORK_DIR/x86.err" \
        || fail "x86linux omc compile failed: $(cat "$WORK_DIR/x86.err")"
    chmod +x "$out"
}

compile_a64 "$BUILD_DIR/omega-play.a64"
compile_a64 "$WORK_DIR/omega-play.a64.2"
cmp -s "$BUILD_DIR/omega-play.a64" "$WORK_DIR/omega-play.a64.2" \
    || fail "AArch64 deterministic 2x compile mismatch"
A64_SHA=$(sha256sum "$BUILD_DIR/omega-play.a64" | awk '{print $1}')
echo "PASS deterministic_2x_aarch64 sha256=$A64_SHA"

compile_x86 "$BUILD_DIR/omega-play.x86"
compile_x86 "$WORK_DIR/omega-play.x86.2"
cmp -s "$BUILD_DIR/omega-play.x86" "$WORK_DIR/omega-play.x86.2" \
    || fail "x86linux deterministic 2x compile mismatch"
X86_SHA=$(sha256sum "$BUILD_DIR/omega-play.x86" | awk '{print $1}')
echo "PASS deterministic_2x_x86linux sha256=$X86_SHA"

# Select native host binary
if [ "$HOST_IS_X86" = "1" ]; then
    HOST_BIN="$BUILD_DIR/omega-play.x86"
else
    HOST_BIN="$BUILD_DIR/omega-play.a64"
fi

# 3. Native CLI functional verification
"$HOST_BIN" probe > "$WORK_DIR/probe.out" || fail "omega-play probe failed"
grep -q "actuator_mode=DRY_RUN_READONLY hw_writes=0" "$WORK_DIR/probe.out" \
    || fail "probe missing DRY_RUN_READONLY/hw_writes=0"
echo "PASS cli_probe_native"

"$HOST_BIN" plan --profile deck-lcd --watts 15 --hz 40 > "$WORK_DIR/plan_lcd.out" \
    || fail "omega-play plan deck-lcd failed"
grep -q "p_total_mw=15000" "$WORK_DIR/plan_lcd.out" || fail "deck-lcd plan total mismatch"
grep -q "hw_writes=0" "$WORK_DIR/plan_lcd.out" || fail "deck-lcd plan missing hw_writes=0"

"$HOST_BIN" plan --profile deck-oled --watts 15 --hz 90 --tdie-mc 78000 --tsink-mc 74000 --burst-mw 12500 --burst-sec 15 \
    > "$WORK_DIR/plan_oled.out" || fail "omega-play plan deck-oled failed"
grep -q "PRECOOL active=1" "$WORK_DIR/plan_oled.out" || fail "deck-oled precool did not activate"

"$HOST_BIN" plan --profile ally --watts 28 --topo hybrid --hz 60 > "$WORK_DIR/plan_ally.out" \
    || fail "omega-play plan ally failed"
grep -q "profile_hard_max_mw=28000" "$WORK_DIR/plan_ally.out" || fail "ally 28W envelope missing"

"$HOST_BIN" plan --profile desktop --topo arm --hz 60 > "$WORK_DIR/plan_arm.out" \
    || fail "omega-play plan desktop arm failed"
grep -q "hw_writes=0" "$WORK_DIR/plan_arm.out" || fail "desktop arm plan missing hw_writes=0"
grep -q "SCHED topo=arm game_mask=0xf83e0 bg_mask=0x7c1f render_cpu=5 main_cpu=6 audio_cpu=0" "$WORK_DIR/plan_arm.out" \
    || fail "desktop arm plan interleaved Grace masks mismatch"
echo "PASS cli_plan_profiles_native"

"$HOST_BIN" prefetch-sim > "$WORK_DIR/prefetch.out" || fail "omega-play prefetch-sim failed"
grep -q "prefetch_budget_kb=524288" "$WORK_DIR/prefetch.out" || fail "prefetch-sim budget mismatch"
echo "PASS cli_prefetch_sim_native"

"$HOST_BIN" pace-ab --hz 40 > "$WORK_DIR/pace_ab.out" || fail "omega-play pace-ab failed"
grep -q "verdict=IMPROVED" "$WORK_DIR/pace_ab.out" || fail "pace-ab did not report IMPROVED"
echo "PASS cli_pace_ab_native"

"$HOST_BIN" gate > "$WORK_DIR/gate_native.out" || fail "omega-play gate failed"
grep -q "GATE PASS omega-play checks=15/15 hw_writes=0" "$WORK_DIR/gate_native.out" \
    || fail "omega-play gate summary mismatch"
echo "PASS cli_gate_native checks=15/15"

# Cross-verify AArch64 binary under QEMU on x86_64 host
if [ "$HOST_IS_X86" = "1" ]; then
    qemu-aarch64-static "$BUILD_DIR/omega-play.a64" gate > "$WORK_DIR/gate_a64.out" \
        || fail "AArch64 qemu gate failed"
    cmp -s "$WORK_DIR/gate_native.out" "$WORK_DIR/gate_a64.out" \
        || fail "AArch64 vs x86_64 gate output parity mismatch"
    echo "PASS cross_arch_stdout_parity aarch64_vs_x86_64"
fi

# 4. Negative controls (CLI)
# 4a. --apply refused fail-closed with exit code 2
set +e
"$HOST_BIN" plan --profile deck-lcd --apply > "$WORK_DIR/apply.out" 2> "$WORK_DIR/apply.err"
apply_rc=$?
set -e
[ "$apply_rc" = "2" ] || fail "--apply returned exit $apply_rc instead of 2"
grep -q "REFUSED" "$WORK_DIR/apply.err" || fail "--apply missing REFUSED diagnostic"
grep -q "hw_writes=0" "$WORK_DIR/apply.err" || fail "--apply missing hw_writes=0"
echo "PASS neg_control_apply_refused_exit2"

# 4b. 15W Steam Deck breach (--watts 25) clamped strictly to <= 15000 mW
"$HOST_BIN" plan --profile deck-lcd --watts 25 --hz 40 > "$WORK_DIR/breach15.out" \
    || fail "15W breach clamp test exited nonzero"
grep -q "p_total_mw=15000" "$WORK_DIR/breach15.out" || fail "15W Steam Deck breach not clamped to 15000 mW"
echo "PASS neg_control_15w_breach_clamped"

# 4c. Overtemp thermal breach (--tdie-mc 90000 --tceil 85) fails closed (exit 1, p_total_mw=0, fan=100)
set +e
"$HOST_BIN" plan --profile deck-lcd --tdie-mc 90000 --tceil 85 > "$WORK_DIR/overtemp.out" 2>&1
ot_rc=$?
set -e
[ "$ot_rc" = "1" ] || fail "overtemp breach did not exit 1 (got $ot_rc)"
grep -q "p_total_mw=0 fan_pct=100 fail_closed=1" "$WORK_DIR/overtemp.out" \
    || fail "overtemp breach did not fail closed with 0 mW and fan 100%"
echo "PASS neg_control_overtemp_fail_closed"

# 5. Vulkan implicit layer compilation, JSON manifest validation, and ABI test
python3 -c "import json; d=json.load(open('$REPO_ROOT/adapter/vulkan/VK_LAYER_OMEGA_play.json')); assert d['layer']['name']=='VK_LAYER_OMEGA_play'" \
    || fail "VK_LAYER_OMEGA_play.json invalid"

gcc -shared -fPIC -O2 -Wall -Wextra -Werror \
    "$REPO_ROOT/adapter/vulkan/vk_layer_omega.c" \
    -o "$BUILD_DIR/libVkLayer_omega_play.so" -lpthread \
    || fail "libVkLayer_omega_play.so build failed"

gcc -O2 -Wall -Wextra -Werror \
    "$REPO_ROOT/adapter/vulkan/test_layer_abi.c" \
    -o "$BUILD_DIR/test_layer_abi" -ldl \
    || fail "test_layer_abi build failed"

"$BUILD_DIR/test_layer_abi" "$BUILD_DIR/libVkLayer_omega_play.so" \
    || fail "test_layer_abi execution failed"

# 6. Steam/Decky wrapper checks
sh "$REPO_ROOT/adapter/steam/omega-play-launch.sh" --decky-profile deck-oled 45 \
    | python3 -c "import sys,json; d=json.load(sys.stdin); assert d['max_watts']==15 and d['hw_writes']==0" \
    || fail "Decky profile JSON helper failed"
OMEGA_PLAY_BIN="$HOST_BIN" sh "$REPO_ROOT/adapter/steam/omega-play-launch.sh" -- true \
    || fail "omega-play-launch.sh wrapper dry-run exec failed"
echo "PASS steam_launch_wrapper_and_decky_helper"

# 7. Lean 4 proof hygiene & optional typecheck (strip /- ... -/ and -- comments before token scan)
python3 - "$REPO_ROOT/proof/DeckCBF.lean" <<'PY' || fail "proof/DeckCBF.lean contains sorry/admit/axiom"
import re, sys
src = open(sys.argv[1], 'r', encoding='utf-8').read()
src = re.sub(r'/-.*?-/', '', src, flags=re.S)
src = re.sub(r'--[^\n]*', '', src)
for tok in ('sorry', 'admit', 'axiom'):
    if re.search(r'\b' + tok + r'\b', src):
        sys.stderr.write(f"forbidden Lean token in proof code: {tok}\n")
        sys.exit(1)
PY
if command -v lean >/dev/null 2>&1; then
    lean "$REPO_ROOT/proof/DeckCBF.lean" || fail "lean proof/DeckCBF.lean failed"
    echo "PASS lean4_deck_cbf_proof_verified"
else
    echo "INFO lean4_deck_cbf_proof: 0 sorry/admit/axiom (lean binary NOT_RUN on host)"
fi

echo "OMEGA-PLAY GATE PASS"
