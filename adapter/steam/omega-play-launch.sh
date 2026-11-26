#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# adapter/steam/omega-play-launch.sh
#
# Zero-systemd Steam & SteamOS launch wrapper (`omega-play-launch.sh %command%`)
# plus Decky-friendly profile helper.
#
# Anti-cheat safety guarantee:
#   - Tier 1 (default): Strictly read-only planner + clean process exec.
#     Zero LD_PRELOAD, zero memory injection, zero kernel modules, zero game patching.
#   - Tier 2 (opt-in via OMEGA_PLAY_VK_LAYER=1): Official Khronos Vulkan implicit layer
#     via VK_ADD_IMPLICIT_LAYER_PATH (disable for strict kernel anti-cheat titles).

set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)

PROFILE="${OMEGA_PLAY_PROFILE:-deck-lcd}"
TARGET_HZ="${OMEGA_PLAY_HZ:-40}"
WATTS="${OMEGA_PLAY_WATTS:-}"
TOPO="${OMEGA_PLAY_TOPO:-}"
VK_LAYER="${OMEGA_PLAY_VK_LAYER:-0}"
BIN="${OMEGA_PLAY_BIN:-}"

usage() {
    cat <<'EOF'
omega-play-launch.sh — Zero-systemd Steam / SteamOS / Decky game launch wrapper

Steam Launch Options (Tier 1, 100% anti-cheat safe):
  /path/to/omega-play/adapter/steam/omega-play-launch.sh %command%

Steam Launch Options (Tier 2, opt-in official Khronos Vulkan implicit layer):
  OMEGA_PLAY_PROFILE=deck-oled OMEGA_PLAY_HZ=45 OMEGA_PLAY_VK_LAYER=1 \
    /path/to/omega-play/adapter/steam/omega-play-launch.sh %command%

Decky / Profile Helpers:
  omega-play-launch.sh --decky-profile <deck-lcd|deck-oled|ally|desktop> [hz]
  omega-play-launch.sh --print-env
  omega-play-launch.sh --help

Environment variables:
  OMEGA_PLAY_PROFILE   deck-lcd | deck-oled | ally | desktop (default: deck-lcd)
  OMEGA_PLAY_HZ        40 | 45 | 60 | 90 (default: 40)
  OMEGA_PLAY_WATTS     Optional integer Watt cap (clamped by CBF hard envelope)
  OMEGA_PLAY_TOPO      Optional CPU topology override: deck | x3d | hybrid | arm
  OMEGA_PLAY_VK_LAYER  0 (default, Tier 1) | 1 (opt-in Tier 2 Khronos Vulkan layer)
  OMEGA_PLAY_BIN       Path to compiled omega-play binary (auto-detected if omitted)
EOF
}

emit_decky_profile() {
    p="$1"
    hz="${2:-40}"
    case "$p" in
        deck-lcd)
            max_w=15; tceil=85; topo="deck"; def_hz=40
            ;;
        deck-oled)
            max_w=15; tceil=83; topo="deck"; def_hz=45
            ;;
        ally)
            max_w=28; tceil=88; topo="hybrid"; def_hz=60
            ;;
        desktop)
            max_w=120; tceil=85; topo="x3d"; def_hz=60
            ;;
        *)
            echo "omega-play-launch: unknown profile '$p'" >&2
            exit 1
            ;;
    esac
    if [ -z "${2:-}" ]; then
        hz="$def_hz"
    fi
    printf '{"profile":"%s","max_watts":%s,"t_ceil_c":%s,"topology":"%s","target_hz":%s,"actuator_mode":"DRY_RUN_READONLY","hw_writes":0,"vk_layer_opt_in":false}\n' \
        "$p" "$max_w" "$tceil" "$topo" "$hz"
}

find_bin() {
    if [ -n "$BIN" ] && [ -x "$BIN" ]; then
        printf '%s\n' "$BIN"
        return 0
    fi
    arch=$(uname -m)
    case "$arch" in
        x86_64|amd64)
            if [ -x "$REPO_ROOT/build/omega-play.x86" ]; then
                printf '%s\n' "$REPO_ROOT/build/omega-play.x86"
                return 0
            fi
            ;;
        aarch64|arm64)
            if [ -x "$REPO_ROOT/build/omega-play.a64" ]; then
                printf '%s\n' "$REPO_ROOT/build/omega-play.a64"
                return 0
            fi
            ;;
    esac
    if [ -x "$REPO_ROOT/build/omega-play" ]; then
        printf '%s\n' "$REPO_ROOT/build/omega-play"
        return 0
    fi
    return 1
}

if [ "$#" -eq 0 ]; then
    usage
    exit 0
fi

case "$1" in
    -h|--help)
        usage
        exit 0
        ;;
    --decky-profile)
        shift
        if [ "$#" -lt 1 ]; then
            echo "omega-play-launch: --decky-profile requires a profile name" >&2
            exit 1
        fi
        emit_decky_profile "$1" "${2:-}"
        exit 0
        ;;
    --print-env)
        printf 'OMEGA_PLAY_PROFILE=%s\nOMEGA_PLAY_HZ=%s\nOMEGA_PLAY_VK_LAYER=%s\nOMEGA_PLAY_ACTUATOR_MODE=DRY_RUN_READONLY\n' \
            "$PROFILE" "$TARGET_HZ" "$VK_LAYER"
        exit 0
        ;;
    --)
        shift
        ;;
esac

if [ "$#" -eq 0 ]; then
    echo "omega-play-launch: missing game command (%command%)" >&2
    exit 1
fi

# Reject --apply explicitly (fail-closed)
for arg in "$@"; do
    if [ "$arg" = "--apply" ]; then
        echo "omega-play-launch: --apply REFUSED (Stage-1 DRY_RUN_READONLY build; hw_writes=0)" >&2
        exit 2
    fi
done

# Run read-only omega-play planner if binary is built (never modifies hardware state)
if FOUND_BIN=$(find_bin); then
    if [ -n "$WATTS" ] && [ -n "$TOPO" ]; then
        "$FOUND_BIN" plan --profile "$PROFILE" --hz "$TARGET_HZ" --watts "$WATTS" --topo "$TOPO" >/dev/null 2>&1 || true
    elif [ -n "$WATTS" ]; then
        "$FOUND_BIN" plan --profile "$PROFILE" --hz "$TARGET_HZ" --watts "$WATTS" >/dev/null 2>&1 || true
    elif [ -n "$TOPO" ]; then
        "$FOUND_BIN" plan --profile "$PROFILE" --hz "$TARGET_HZ" --topo "$TOPO" >/dev/null 2>&1 || true
    else
        "$FOUND_BIN" plan --profile "$PROFILE" --hz "$TARGET_HZ" >/dev/null 2>&1 || true
    fi
fi

# Tier 2 opt-in: official Khronos Vulkan implicit layer (zero LD_PRELOAD, zero memory injection)
if [ "$VK_LAYER" = "1" ]; then
    LAYER_DIR="$REPO_ROOT/adapter/vulkan"
    if [ -f "$LAYER_DIR/VK_LAYER_OMEGA_play.json" ] && [ -f "$REPO_ROOT/build/libVkLayer_omega_play.so" ]; then
        export OMEGA_PLAY_VK_LAYER=1
        export OMEGA_PLAY_TARGET_HZ="$TARGET_HZ"
        if [ -n "${VK_ADD_IMPLICIT_LAYER_PATH:-}" ]; then
            export VK_ADD_IMPLICIT_LAYER_PATH="$REPO_ROOT/build:$LAYER_DIR:$VK_ADD_IMPLICIT_LAYER_PATH"
        else
            export VK_ADD_IMPLICIT_LAYER_PATH="$REPO_ROOT/build:$LAYER_DIR"
        fi
    fi
else
    export DISABLE_OMEGA_PLAY_VK_LAYER=1
fi

exec "$@"
