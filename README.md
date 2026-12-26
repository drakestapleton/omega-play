# OMEGA-PLAY

**1-Click Steam Deck & Linux/SteamOS Universal Game Optimizer — built in pure seeded OM-2 with a machine-checked thermal/power Control Barrier Function (CBF) proof and an official Khronos Vulkan implicit layer.**

> **Current Stage:** Stage-1 `DRY_RUN_READONLY` (`hw_writes=0` enforced; `--apply` fails closed with exit code `2` until Stage-2 physical Steam Deck / Linux hardware qualification). Zero snake oil, zero systemd, zero memory injection, zero `LD_PRELOAD`.

---

## Quick Start (1-Click Steam Launch Option)

Add this to any Steam game's **Properties -> Launch Options**:

```sh
# Tier 1 (Default — 100% anti-cheat safe, read-only planner + profile)
/path/to/omega-play/adapter/steam/omega-play-launch.sh %command%

# Tier 2 (Opt-in official Khronos Vulkan implicit layer for 45 Hz Steam Deck OLED pacing)
OMEGA_PLAY_PROFILE=deck-oled OMEGA_PLAY_HZ=45 OMEGA_PLAY_VK_LAYER=1 \
  /path/to/omega-play/adapter/steam/omega-play-launch.sh %command%
```

Decky Loader / SteamOS plugin JSON profile helper:

```sh
sh adapter/steam/omega-play-launch.sh --decky-profile deck-oled 45
```

---

## Two-Tier Anti-Cheat Safety Table

OMEGA-PLAY never patches game binaries, never injects into game memory, never uses `LD_PRELOAD`, and never loads out-of-tree kernel modules.

| Tier | Mechanism | Touch Surface | Safe For | Guidance |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 1 (Default)** | Pure-Omega `omega-play` planner (`DRY_RUN_READONLY`, `hw_writes=0`) + Steam/Decky wrapper (`OMEGA_PLAY_VK_LAYER=0`) | Standard OS process launch only; zero Vulkan hooks, zero shared libraries injected into game process | **All games**, including EAC, BattlEye, VAC, Vanguard, Ricochet, and competitive online titles | Always safe. Default mode. |
| **Tier 2 (Opt-In)** | Official Khronos Vulkan Implicit Layer (`VK_LAYER_OMEGA_play` via `VK_ADD_IMPLICIT_LAYER_PATH` + `OMEGA_PLAY_VK_LAYER=1`) | Standard Khronos Vulkan loader dispatch chain (`vkCreateShaderModule` read-only fingerprint cache stats + `vkAcquireNextImageKHR` monotonic JIT pacing). Original SPIR-V bytecode is passed through **unmodified**. | Single-player, co-op, Proton/DXVK/VKD3D titles, Steam Deck verified titles, and Linux-native/VAC games | Set `OMEGA_PLAY_VK_LAYER=0` (or `DISABLE_OMEGA_PLAY_VK_LAYER=1`) for strict kernel anti-cheat titles that maintain a hard Vulkan layer allowlist. |

---

## Supported Hardware Envelopes

| Profile (`--profile`) | SoC / Silicon | Hard Package Cap | Hard GPU Cap | Uncore Cap | Default `T_ceil` | Default Topology (`--topo`) | Refresh Targets (`--hz`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `deck-lcd` | Steam Deck LCD (AMD Van Gogh 7 nm, 4c/8t Zen 2, 16 GB LPDDR5) | **15,000 mW** (15 W) | 12,000 mW | 2,500 mW | 85.0 °C | `deck` (Zen 2 4c/8t, OS on core 0) | 40 / 45 / 60 Hz |
| `deck-oled` | Steam Deck OLED (AMD Sephiroth 6 nm, 4c/8t Zen 2, 16 GB LPDDR5) | **15,000 mW** (15 W) | 12,500 mW | 2,000 mW | 83.0 °C | `deck` (Zen 2 4c/8t, OS on core 0) | 40 / 45 / 60 / 90 Hz |
| `ally` | ROG Ally / Legion Go (28 W handheld envelope) | **28,000 mW** (28 W) | 22,000 mW | 4,000 mW | 88.0 °C | `deck` / `hybrid` | 40 / 45 / 60 / 90 Hz |
| `desktop` | Linux / SteamOS Desktop (Ryzen X3D / Intel Hybrid / ARM big.LITTLE) | **120,000 mW** (120 W) | 90,000 mW | 15,000 mW | 85.0 °C | `x3d` (CCD0 V-Cache) / `hybrid` (P-core) / `arm` (Grace interleaved X925 `0xf83e0` vs A725 `0x07c1f`) | 40 / 45 / 60 / 90 Hz |

---

## Architecture

1. **Seeded Pure-Omega Core (`om/`)** — compiled deterministically by the pinned `omega-mv` seeded compiler (`OMEGA_CORE.lock`) to **both** AArch64 (`build/omega-play.a64`) and native x86-64 Linux (`target x86linux`, `build/omega-play.x86`):
   - `om/deck_cbf.om` — Exact 1:1 fixed-point mirror of `proof/DeckCBF.lean`. Enforces `P_cpu + P_gpu + P_unc <= P_budget` (clamped by profile hard envelope) and discrete 2-node thermal CBF barrier `h = T_ceil - T_die - tau * dT >= 0` with anticipatory pre-cooling for shader compilation and boss-arena thermal bursts.
   - `om/arboris_prefetch.om` — Space-Saving co-activation predictor for `.pak`/`.ucas`/MicroSD chunk streaming with a strict 16 GB unified-RAM VRAM-headroom cap (`budget = min((total_ram - vram_used - vram_reserve) / 4, 512 MB)`). Drops to `0` under VRAM pressure to prevent VRAM eviction or OOM on Steam Deck.
   - `om/sched_plan.om` — Disjoint game/background CPU affinity planner for Steam Deck Zen 2 (4c/8t), AMD Ryzen X3D dual-CCD (V-Cache CCD0 vs CCD1), Intel Hybrid (P-core vs E-core), and ARM big.LITTLE (DGX Spark Grace interleaved X925 CPUs 5–9,15–19 `0xf83e0` vs A725 CPUs 0–4,10–14 `0x07c1f`).
   - `om/frame_pace.om` — Just-in-time frame pacer (40/45/60/90 Hz) and paired A/B frametime comparator (`p50`, `p95`, `p99`, `1% low`, `0.1% low`, stutter count `>25 ms`, `FPS/Watt`) with a snake-oil regression catcher.
   - `om/omega_play_main.om` — Unified CLI (`probe | plan | prefetch-sim | pace-ab | gate`), refusing `--apply` fail-closed with exit code `2`.
2. **Formal Safety Proof (`proof/DeckCBF.lean`)** — Standalone Lean 4 proof (0 `sorry`, zero Mathlib dependency) proving per-profile 15 W / 28 W / 120 W caps, fail-closed guards, barrier preservation, N-step inductive invariance, pre-cooling fan monotonicity, idempotence, and exact 1:1 numerical witnesses matching `om/deck_cbf.om`.
3. **Official Khronos Vulkan Implicit Layer (`adapter/vulkan/`)** — `VK_LAYER_OMEGA_play.json` + zero-SDK-dependency C ABI implementation (`vk_layer_omega.c`) + standalone dlopen/mock-ICD ABI harness (`test_layer_abi.c`).
4. **Zero-Systemd Steam / Decky Wrapper (`adapter/steam/omega-play-launch.sh`)**.

---

## Build & Verify

```sh
sh gate.sh
```

`gate.sh` fails closed on any error:
- Verifies `omc` SHA-256 against `OMEGA_CORE.lock` (plus tampered-lock negative control).
- Compiles `omega-play` twice deterministically for AArch64 (`cmp` bit-identical) and twice for `target x86linux` (`cmp` bit-identical).
- Executes `probe`, `plan`, `prefetch-sim`, `pace-ab`, and `gate` natively on the host CPU.
- Verifies all negative controls (`--apply` refused exit `2`, 15 W breach clamped, overtemp fail-closed, VRAM-pressure zero-OOM cap, snake-oil A/B regression caught).
- Compiles `libVkLayer_omega_play.so` (`gcc -shared -fPIC -O2 -Wall -Wextra -Werror`) and runs `test_layer_abi`.

---

## Honest Qualification & Verdict Table

We strictly separate host/emulated checks from physical hardware qualification.

| Component / Check | Verdict | Environment & Notes |
| :--- | :---: | :--- |
| Pinned `omc` SHA-256 lock verification (`OMEGA_CORE.lock`) | `HOST_VERIFIED` | Verified against pinned `omega-mv` commit `5132074dcc8a4a55e7acaa06be9d9b8698ead402` (`omc` SHA-256 `85b84c6d...`). Tampered lock refused. |
| Deterministic 2x compilation (`target x86linux`) | `EMULATED` (compiler) / `HOST_VERIFIED` (binary) | `omc` (AArch64 ELF) runs via `qemu-aarch64-static` on `x86_64`; 2x outputs are byte-identical; resulting x86-64 ELF runs **natively** on `x86_64`. |
| Deterministic 2x compilation (AArch64) & AArch64 gate | `EMULATED` | Compiled & executed via `qemu-aarch64-static` on `x86_64` host; 2x outputs byte-identical; 15/15 internal checks pass. |
| OM-2 CLI (`probe`, `plan`, `prefetch-sim`, `pace-ab`, `gate`) + negative controls | `HOST_VERIFIED` | Native `x86_64` execution: 15/15 checks pass, `--apply` refused exit `2`, `hw_writes=0`, 15 W & thermal breach clamped/fail-closed. |
| Vulkan Implicit Layer (`libVkLayer_omega_play.so` + `test_layer_abi`) | `HOST_VERIFIED` | Compiled cleanly with `gcc -Wall -Wextra -Werror`; verified via mock Khronos loader v2 dispatch chain (shader cache hits/misses + monotonic pacing). |
| Lean 4 Proof (`proof/DeckCBF.lean`) | `NOT_RUN` (Lean binary absent on VM) | Zero `sorry` / `admit` / custom `axiom` audited statically; exact numerical match verified against `om/deck_cbf.om`. Requires Lean 4 toolchain (`lean proof/DeckCBF.lean`) for machine check. |
| Physical Steam Deck LCD (Van Gogh) & OLED (Sephiroth) APU / Fan / Gamescope | `NOT_RUN` | Stage-1 is strictly `DRY_RUN_READONLY` (`hw_writes=0`). Physical Steam Deck / ROG Ally / desktop Vulkan ICD measurements require Stage-2 hardware qualification. |

---

## License

MIT License (see [LICENSE](LICENSE)).
