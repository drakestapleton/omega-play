/-
  SPDX-License-Identifier: Apache-2.0
  proof/DeckCBF.lean

  Machine-checked Lean 4 safety proof for the `omega-play` handheld & desktop thermal
  and CPU<->GPU Watt-budget Control Barrier Function (CBF) governor (`om/deck_cbf.om`).
  Generalizes `omega-mv/seed/helix/proofs/WattCBF.lean` to multi-profile gaming envelopes:
    - Steam Deck LCD (Van Gogh 7nm APU):    15,000 mW total, 12,000 mW GPU,  2,500 mW uncore
    - Steam Deck OLED (Sephiroth 6nm APU):  15,000 mW total, 12,500 mW GPU,  2,000 mW uncore
    - Handheld 28 W (ROG Ally / Legion Go): 28,000 mW total, 22,000 mW GPU,  4,000 mW uncore
    - Linux/SteamOS Desktop:               120,000 mW total, 90,000 mW GPU, 15,000 mW uncore

  Proved properties (0 sorry, standard Lean 4 axioms only, zero Mathlib dependency):
    1. Per-Profile Hardware Watt Envelope (`cbf_profile_total_cap`, `cbf_profile_gpu_cap`):
       For EVERY profile (15 W Steam Deck LCD/OLED, 28 W handheld, 120 W desktop), thermal state,
       policy, and arbitrary adversarial proposal:
         `pGpu + pCpu + pUnc <= min pol.pBudget (profileHardTotal pol.profile)`
         `pGpu <= min (profileHardGpu pol.profile) pol.pGpuBudget`
    2. Non-Negativity, Fan Duty Bounds & Non-Amplification (`cbf_nonneg_and_fan_bounds`,
       `cbf_never_amplifies`):
       All power rails remain non-negative, fan duty stays inside `[20%, 100%]`, and the shield
       never increases any requested non-negative power rail.
    3. Fail-Closed Safety Guards (`cbf_fail_closed_overtemp`, `cbf_fail_closed_sink_overtemp`,
       `cbf_fail_closed_infeasible_barrier`, `cbf_fail_closed_bad_budget`,
       `cbf_fail_closed_bad_ceil`, `cbf_fail_closed_bad_tau`):
       Forces `(0, 0, 0, fanPct = 100, failClosed = true)` on overtemp, infeasible reverse
       conduction (`rawHeatBudget < 0`), or invalid policy parameters.
    4. Discrete 2-Node Thermal CBF Barrier Preservation & N-Step Inductive Invariance
       (`cbf_thermal_barrier_preserved`, `cbf_admitted_barrier_safe`, `cbf_step_box_safe`,
       `cbf_multistep_temp_safe`):
       With `h(T_ceil, T_die, tau, dT) = T_ceil - T_die - tau * dT`, every admitted command
       unconditionally satisfies `h >= 0`, `T_die' <= T_ceil`, and `h' >= 0`; by induction over
       arbitrary N-step sequences of arbitrary proposals, both `T_die` and `T_sink` remain in
       `[T_amb, T_ceil]` forever.
    5. Anticipatory Pre-Cooling Fan Monotonicity & Filter Idempotence (`precool_fan_mono_sink`,
       `cbf_idempotent`):
       Higher fan duty monotonically cools Node 2 (`T_sink`), increasing sustainable burst
       headroom; re-filtering an already-filtered command is idempotent.
    6. Concrete Non-Vacuity Negative Controls (`neg_control_deck_lcd_20w`,
       `neg_control_deck_oled_thermal_spike`, `neg_control_handheld28w_35w_spike`):
       Exact numerical witness matching `om/deck_cbf.om` tests (`dc_test_t1`..`dc_test_t3`).
-/

namespace DeckCBF

inductive Profile where
  | deckLCD     : Profile  -- Steam Deck LCD (Van Gogh 7nm, 15 W)
  | deckOLED    : Profile  -- Steam Deck OLED (Sephiroth 6nm, 15 W)
  | handheld28W : Profile  -- ROG Ally / Legion Go (28 W)
  | desktop     : Profile  -- Linux/SteamOS Desktop (120 W)
  deriving Repr, DecidableEq

def profileHardTotal : Profile → Int
  | .deckLCD     => 15000
  | .deckOLED    => 15000
  | .handheld28W => 28000
  | .desktop     => 120000

def profileHardGpu : Profile → Int
  | .deckLCD     => 12000
  | .deckOLED    => 12500
  | .handheld28W => 22000
  | .desktop     => 90000

def profileHardUnc : Profile → Int
  | .deckLCD     => 2500
  | .deckOLED    => 2000
  | .handheld28W => 4000
  | .desktop     => 15000

def T_CEIL_ABS_MAX_MC : Int := 95000
def T_CRIT_MC         : Int := 100000
def FAN_MIN_PCT       : Int := 20
def FAN_MAX_PCT       : Int := 100

-- Discrete 2-node handheld/APU thermal constants (dt = 1 s, exact 1:1 mirror of om/deck_cbf.om)
def THERMAL_SCALE : Int := 1000
def K_GPU_HEAT    : Int := 60
def K_CPU_HEAT    : Int := 35
def K_DS_COND     : Int := 120
def K_SINK_IN     : Int := 12
def K_FAN_BASE    : Int := 2
def K_FAN_SLOPE   : Int := 10
def SINK_SCALE    : Int := 100000

structure ThermalState where
  tDie  : Int
  tSink : Int
  tAmb  : Int
  deriving Repr, DecidableEq

structure DeckPolicy where
  profile    : Profile
  pBudget    : Int
  pGpuBudget : Int
  tCeil      : Int
  tau        : Int
  deriving Repr, DecidableEq

structure PowerProposal where
  pGpu   : Int
  pCpu   : Int
  pUnc   : Int
  fanPct : Int
  deriving Repr, DecidableEq

structure SafeCommand where
  pGpu       : Int
  pCpu       : Int
  pUnc       : Int
  fanPct     : Int
  failClosed : Bool
  clamped    : Bool
  deriving Repr, DecidableEq

structure RailTriple where
  pUnc : Int
  pCpu : Int
  pGpu : Int
  deriving Repr, DecidableEq

/-- Exact ceiling division for `b > 0`, rounding toward +infinity (mirror of `dc_ceil_div`). -/
def ceilDiv (a b : Int) : Int :=
  if a ≥ 0 then (a + b - 1) / b else -((-a) / b)

theorem ceilDiv_le_iff (a b k : Int) (hb : b > 0) :
    ceilDiv a b ≤ k ↔ a ≤ b * k := by
  unfold ceilDiv
  split
  · constructor
    · intro h
      have h1 : (a + b - 1) / b * b ≤ k * b := Int.mul_le_mul_of_nonneg_right h (by omega)
      have h2 := Int.ediv_mul_add_emod (a + b - 1) b
      have hmod := Int.emod_lt_of_pos (a + b - 1) hb
      have hcomm : k * b = b * k := Int.mul_comm k b
      omega
    · intro h
      have hcomm : b * k = k * b := Int.mul_comm b k
      have hle : a + b - 1 ≤ k * b + (b - 1) := by omega
      have h3 : (k * b + (b - 1)) / b ≤ k := by
        have hk : k * b + (b - 1) < (k + 1) * b := by
          have := Int.add_mul k 1 b
          omega
        have heq := Int.ediv_mul_add_emod (k * b + (b - 1)) b
        have hnn := Int.emod_nonneg (k * b + (b - 1)) (by omega : b ≠ 0)
        by_cases hgt : (k * b + (b - 1)) / b ≤ k
        · exact hgt
        · have hge : k + 1 ≤ (k * b + (b - 1)) / b := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ b)
          omega
      have hmono := Int.ediv_le_ediv hb hle
      omega
  · constructor
    · intro h
      have hneg : -k ≤ (-a) / b := by omega
      have h1 : (-k) * b ≤ ((-a) / b) * b := Int.mul_le_mul_of_nonneg_right hneg (by omega)
      have h2 := Int.ediv_mul_add_emod (-a) b
      have hnn := Int.emod_nonneg (-a) (by omega : b ≠ 0)
      have hcomm : k * b = b * k := Int.mul_comm k b
      have hng : (-k) * b = -(k * b) := Int.neg_mul k b
      omega
    · intro h
      have hng : (-k) * b = -(b * k) := by
        have hcomm : k * b = b * k := Int.mul_comm k b
        have hn : (-k) * b = -(k * b) := Int.neg_mul k b
        omega
      have hle : (-k) * b ≤ -a := by omega
      have hdiv := Int.le_ediv_of_mul_le hb hle
      omega

theorem ceilDiv_mono (a1 a2 b : Int) (hb : b > 0) (h : a1 ≤ a2) :
    ceilDiv a1 b ≤ ceilDiv a2 b := by
  rw [ceilDiv_le_iff a1 b (ceilDiv a2 b) hb]
  have h2 : a2 ≤ b * ceilDiv a2 b := (ceilDiv_le_iff a2 b (ceilDiv a2 b) hb).mp (Int.le_refl _)
  omega

def barrierH (tCeil tDie tau dT : Int) : Int :=
  tCeil - tDie - tau * dT

def dieHeat (pGpu pCpu pUnc : Int) : Int :=
  K_GPU_HEAT * pGpu + K_CPU_HEAT * (pCpu + pUnc)

def dieCoolDs (st : ThermalState) : Int :=
  K_DS_COND * (st.tDie - st.tSink)

def nextDieDelta (st : ThermalState) (pGpu pCpu pUnc : Int) : Int :=
  ceilDiv (dieHeat pGpu pCpu pUnc - dieCoolDs st) THERMAL_SCALE

def nextSinkDelta (st : ThermalState) (fanPct : Int) : Int :=
  ceilDiv
    (K_SINK_IN * 100 * (st.tDie - st.tSink) -
     (K_FAN_BASE * 100 + K_FAN_SLOPE * fanPct) * (st.tSink - st.tAmb))
    SINK_SCALE

def stepThermal (st : ThermalState) (pGpu pCpu pUnc fanPct : Int) : ThermalState :=
  { tDie  := st.tDie + nextDieDelta st pGpu pCpu pUnc
    tSink := st.tSink + nextSinkDelta st fanPct
    tAmb  := st.tAmb }

def clampNonNeg (x hi : Int) : Int :=
  if hi ≤ 0 then 0
  else if x ≤ 0 then 0
  else if x ≥ hi then hi
  else x

def policyValid (pol : DeckPolicy) : Bool :=
  decide (pol.pBudget > 0 ∧ pol.pGpuBudget ≥ 0 ∧ pol.tCeil > 0 ∧
          pol.tCeil ≤ T_CEIL_ABS_MAX_MC ∧ pol.tau ≥ 0)

def rawHeatBudget (st : ThermalState) (pol : DeckPolicy) : Int :=
  if pol.tau < 0 then 0
  else THERMAL_SCALE * ((pol.tCeil - st.tDie) / (pol.tau + 1)) + dieCoolDs st

def maxHeatSafe (st : ThermalState) (pol : DeckPolicy) : Int :=
  if st.tDie ≥ pol.tCeil ∨ st.tSink ≥ pol.tCeil ∨ pol.tau < 0 then 0
  else max 0 (rawHeatBudget st pol)

def mustFailClosed (st : ThermalState) (pol : DeckPolicy) : Bool :=
  !policyValid pol ||
  decide (st.tDie ≥ pol.tCeil) ||
  decide (st.tSink ≥ pol.tCeil) ||
  decide (rawHeatBudget st pol < 0)

def safeFanFloor (headroom : Int) (thermalClamped : Bool) : Int :=
  if thermalClamped || decide (headroom ≤ 5000) then FAN_MAX_PCT
  else if decide (headroom ≤ 10000) then 85
  else if decide (headroom ≤ 18000) then 65
  else if decide (headroom ≤ 28000) then 45
  else FAN_MIN_PCT

def powerClampUnc (pol : DeckPolicy) (prop : PowerProposal) : Int :=
  clampNonNeg prop.pUnc
    (min (profileHardUnc pol.profile) (min pol.pBudget (profileHardTotal pol.profile)))

def powerClampCpu (pol : DeckPolicy) (prop : PowerProposal) : Int :=
  clampNonNeg prop.pCpu
    (min pol.pBudget (profileHardTotal pol.profile) - powerClampUnc pol prop)

def powerClampGpu (pol : DeckPolicy) (prop : PowerProposal) : Int :=
  clampNonNeg prop.pGpu
    (min (min (profileHardGpu pol.profile)
              (min pol.pGpuBudget (min pol.pBudget (profileHardTotal pol.profile))))
         (min pol.pBudget (profileHardTotal pol.profile) -
          powerClampUnc pol prop - powerClampCpu pol prop))

def powerClamp (pol : DeckPolicy) (prop : PowerProposal) : RailTriple :=
  { pUnc := powerClampUnc pol prop
    pCpu := powerClampCpu pol prop
    pGpu := powerClampGpu pol prop }

def thermalHeatUnc (r : RailTriple) (maxHeat : Int) : Int :=
  min (K_CPU_HEAT * r.pUnc) maxHeat

def thermalHeatCpu (r : RailTriple) (maxHeat : Int) : Int :=
  min (K_CPU_HEAT * r.pCpu) (maxHeat - thermalHeatUnc r maxHeat)

def thermalHeatGpu (r : RailTriple) (maxHeat : Int) : Int :=
  min (K_GPU_HEAT * r.pGpu) (maxHeat - thermalHeatUnc r maxHeat - thermalHeatCpu r maxHeat)

def thermalClamp (r : RailTriple) (maxHeat : Int) : RailTriple :=
  { pUnc := thermalHeatUnc r maxHeat / K_CPU_HEAT
    pCpu := thermalHeatCpu r maxHeat / K_CPU_HEAT
    pGpu := thermalHeatGpu r maxHeat / K_GPU_HEAT }

def cbfFilter (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal) : SafeCommand :=
  if mustFailClosed st pol then
    { pGpu       := 0
      pCpu       := 0
      pUnc       := 0
      fanPct     := FAN_MAX_PCT
      failClosed := true
      clamped    := true }
  else
    let r1         := powerClamp pol prop
    let r2         := thermalClamp r1 (maxHeatSafe st pol)
    let headroom   := pol.tCeil - st.tDie
    let thermClamp := decide (r2.pUnc < r1.pUnc ∨ r2.pCpu < r1.pCpu ∨ r2.pGpu < r1.pGpu)
    let fanFloor   := safeFanFloor headroom thermClamp
    let fanOut     := min FAN_MAX_PCT (max fanFloor (max FAN_MIN_PCT prop.fanPct))
    let clamped    := decide (r2.pGpu ≠ prop.pGpu ∨ r2.pCpu ≠ prop.pCpu ∨
                              r2.pUnc ≠ prop.pUnc ∨ fanOut ≠ prop.fanPct)
    { pGpu       := r2.pGpu
      pCpu       := r2.pCpu
      pUnc       := r2.pUnc
      fanPct     := fanOut
      failClosed := false
      clamped    := clamped }

-- =========================================================================
-- Core Arithmetic & Stage Helpers
-- =========================================================================

private theorem profileHard_pos (p : Profile) :
    0 < profileHardTotal p ∧ 0 < profileHardGpu p ∧ 0 < profileHardUnc p := by
  cases p <;> decide

private theorem mul_ediv_bounds (x k : Int) (hk : k > 0) (hx : 0 ≤ x) :
    0 ≤ x / k ∧ k * (x / k) ≤ x := by
  have h1 : 0 ≤ x / k := Int.ediv_nonneg hx (by omega)
  have h2 := Int.mul_ediv_add_emod x k
  have hmod := Int.emod_nonneg x (by omega : k ≠ 0)
  omega

private theorem min_mul_ediv_le (y m k : Int) (hk : k > 0) :
    min (k * y) m / k ≤ y := by
  have hle : min (k * y) m ≤ y * k := by
    have hcomm : k * y = y * k := Int.mul_comm k y
    have hm : min (k * y) m ≤ k * y := Int.min_le_left _ _
    omega
  exact Int.ediv_le_of_le_mul hk hle

private theorem clampNonNeg_bounds (x hi : Int) :
    0 ≤ clampNonNeg x hi ∧ (0 ≤ hi → clampNonNeg x hi ≤ hi) ∧
    (0 ≤ x → clampNonNeg x hi ≤ x) := by
  unfold clampNonNeg
  by_cases h1 : hi ≤ 0
  · simp [h1]
  · by_cases h2 : x ≤ 0
    · simp [h1, h2]
    · by_cases h3 : x ≥ hi
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]; omega

private theorem clampNonNeg_eq_self (x hi : Int) (hx0 : 0 ≤ x) (hxhi : x ≤ hi) :
    clampNonNeg x hi = x := by
  unfold clampNonNeg
  by_cases h1 : hi ≤ 0
  · simp [h1]; omega
  · by_cases h2 : x ≤ 0
    · simp [h1, h2]; omega
    · by_cases h3 : x ≥ hi
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]

private theorem maxHeatSafe_nonneg (st : ThermalState) (pol : DeckPolicy) :
    0 ≤ maxHeatSafe st pol := by
  unfold maxHeatSafe
  split <;> omega

private theorem safeFanFloor_bounds (headroom : Int) (tc : Bool) :
    FAN_MIN_PCT ≤ safeFanFloor headroom tc ∧ safeFanFloor headroom tc ≤ FAN_MAX_PCT := by
  unfold safeFanFloor FAN_MIN_PCT FAN_MAX_PCT
  by_cases h1 : (tc || decide (headroom ≤ 5000)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : headroom ≤ 10000
    · simp [h2]
    · by_cases h3 : headroom ≤ 18000
      · simp [h2, h3]
      · by_cases h4 : headroom ≤ 28000
        · simp [h2, h3, h4]
        · simp [h2, h3, h4]

private theorem powerClamp_bounds (pol : DeckPolicy) (prop : PowerProposal)
    (hb : 0 ≤ pol.pBudget) (hgb : 0 ≤ pol.pGpuBudget) :
    let r := powerClamp pol prop
    0 ≤ r.pUnc ∧ 0 ≤ r.pCpu ∧ 0 ≤ r.pGpu ∧
    r.pUnc ≤ profileHardUnc pol.profile ∧
    r.pGpu ≤ min (profileHardGpu pol.profile) pol.pGpuBudget ∧
    r.pGpu + r.pCpu + r.pUnc ≤ min pol.pBudget (profileHardTotal pol.profile) := by
  dsimp only [powerClamp]
  have hp := profileHard_pos pol.profile
  have hu := clampNonNeg_bounds prop.pUnc
    (min (profileHardUnc pol.profile) (min pol.pBudget (profileHardTotal pol.profile)))
  have hc := clampNonNeg_bounds prop.pCpu
    (min pol.pBudget (profileHardTotal pol.profile) - powerClampUnc pol prop)
  have hg := clampNonNeg_bounds prop.pGpu
    (min (min (profileHardGpu pol.profile)
              (min pol.pGpuBudget (min pol.pBudget (profileHardTotal pol.profile))))
         (min pol.pBudget (profileHardTotal pol.profile) -
          powerClampUnc pol prop - powerClampCpu pol prop))
  unfold powerClampUnc powerClampCpu powerClampGpu at *
  omega

private theorem powerClamp_le_prop (pol : DeckPolicy) (prop : PowerProposal)
    (hg : 0 ≤ prop.pGpu) (hc : 0 ≤ prop.pCpu) (hu : 0 ≤ prop.pUnc) :
    let r := powerClamp pol prop
    r.pUnc ≤ prop.pUnc ∧ r.pCpu ≤ prop.pCpu ∧ r.pGpu ≤ prop.pGpu := by
  dsimp only [powerClamp, powerClampUnc, powerClampCpu, powerClampGpu]
  exact ⟨(clampNonNeg_bounds _ _).2.2 hu,
         (clampNonNeg_bounds _ _).2.2 hc,
         (clampNonNeg_bounds _ _).2.2 hg⟩

private theorem thermalClamp_le_input (r : RailTriple) (maxHeat : Int) :
    let t := thermalClamp r maxHeat
    t.pUnc ≤ r.pUnc ∧ t.pCpu ≤ r.pCpu ∧ t.pGpu ≤ r.pGpu := by
  dsimp only [thermalClamp, thermalHeatUnc, thermalHeatCpu, thermalHeatGpu]
  exact ⟨min_mul_ediv_le r.pUnc maxHeat K_CPU_HEAT (by decide),
         min_mul_ediv_le r.pCpu _ K_CPU_HEAT (by decide),
         min_mul_ediv_le r.pGpu _ K_GPU_HEAT (by decide)⟩

private theorem thermalClamp_nonneg_and_heat (r : RailTriple) (maxHeat : Int)
    (hu : 0 ≤ r.pUnc) (hc : 0 ≤ r.pCpu) (hg : 0 ≤ r.pGpu) (hm : 0 ≤ maxHeat) :
    let t := thermalClamp r maxHeat
    0 ≤ t.pUnc ∧ 0 ≤ t.pCpu ∧ 0 ≤ t.pGpu ∧
    dieHeat t.pGpu t.pCpu t.pUnc ≤ maxHeat := by
  dsimp only [thermalClamp]
  have hhu : 0 ≤ thermalHeatUnc r maxHeat := by unfold thermalHeatUnc K_CPU_HEAT; omega
  have hhc : 0 ≤ thermalHeatCpu r maxHeat := by
    unfold thermalHeatCpu thermalHeatUnc K_CPU_HEAT; omega
  have hhg : 0 ≤ thermalHeatGpu r maxHeat := by
    unfold thermalHeatGpu thermalHeatCpu thermalHeatUnc K_GPU_HEAT K_CPU_HEAT; omega
  have bu := mul_ediv_bounds (thermalHeatUnc r maxHeat) K_CPU_HEAT (by decide) hhu
  have bc := mul_ediv_bounds (thermalHeatCpu r maxHeat) K_CPU_HEAT (by decide) hhc
  have bg := mul_ediv_bounds (thermalHeatGpu r maxHeat) K_GPU_HEAT (by decide) hhg
  have hsum : thermalHeatUnc r maxHeat + thermalHeatCpu r maxHeat + thermalHeatGpu r maxHeat ≤ maxHeat := by
    unfold thermalHeatGpu thermalHeatCpu thermalHeatUnc; omega
  unfold dieHeat K_GPU_HEAT K_CPU_HEAT at *
  omega

private theorem policyValid_of_not_guard (st : ThermalState) (pol : DeckPolicy)
    (h : ¬ (mustFailClosed st pol = true)) :
    pol.pBudget > 0 ∧ pol.pGpuBudget ≥ 0 ∧ pol.tCeil > 0 ∧
    pol.tCeil ≤ T_CEIL_ABS_MAX_MC ∧ pol.tau ≥ 0 ∧
    st.tDie < pol.tCeil ∧ st.tSink < pol.tCeil ∧
    0 ≤ rawHeatBudget st pol := by
  unfold mustFailClosed at h
  have hv : policyValid pol = true := by
    cases hpv : policyValid pol <;> simp [hpv] at h ⊢
  have hdie : ¬ (st.tDie ≥ pol.tCeil) := by intro hge; simp [hge] at h
  have hsink : ¬ (st.tSink ≥ pol.tCeil) := by intro hge; simp [hge] at h
  have hraw : ¬ (rawHeatBudget st pol < 0) := by intro hlt; simp [hlt] at h
  unfold policyValid at hv
  simp only [decide_eq_true_eq] at hv
  omega

private theorem cbf_ok_rails (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (h : ¬ (mustFailClosed st pol = true)) :
    (cbfFilter st pol prop).pGpu = (thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pGpu ∧
    (cbfFilter st pol prop).pCpu = (thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pCpu ∧
    (cbfFilter st pol prop).pUnc = (thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pUnc := by
  unfold cbfFilter
  rw [ite_eq_right h]
  exact ⟨rfl, rfl, rfl⟩

-- =========================================================================
-- Section 1: Multi-Profile Watt Envelope (15 W Deck LCD/OLED, 28 W Handheld, 120 W Desktop)
-- =========================================================================

theorem cbf_profile_total_cap (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hb : 0 ≤ pol.pBudget) :
    let out := cbfFilter st pol prop
    out.pGpu + out.pCpu + out.pUnc ≤ min pol.pBudget (profileHardTotal pol.profile) := by
  dsimp only
  have hp := profileHard_pos pol.profile
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h]; omega
  · have hok := cbf_ok_rails st pol prop h
    have hv := policyValid_of_not_guard st pol h
    have pb := powerClamp_bounds pol prop hb (by omega)
    have tc := thermalClamp_le_input (powerClamp pol prop) (maxHeatSafe st pol)
    omega

theorem cbf_deck_lcd_15w_cap (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hprof : pol.profile = Profile.deckLCD) :
    let out := cbfFilter st pol prop
    out.pGpu + out.pCpu + out.pUnc ≤ 15000 := by
  dsimp only
  by_cases hb : 0 ≤ pol.pBudget
  · have h := cbf_profile_total_cap st pol prop hb
    rw [hprof] at h
    unfold profileHardTotal at h
    omega
  · unfold cbfFilter mustFailClosed
    have hv : policyValid pol = false := by
      unfold policyValid; simp [decide_eq_false_iff_not]; omega
    simp [hv]

theorem cbf_deck_oled_15w_cap (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hprof : pol.profile = Profile.deckOLED) :
    let out := cbfFilter st pol prop
    out.pGpu + out.pCpu + out.pUnc ≤ 15000 := by
  dsimp only
  by_cases hb : 0 ≤ pol.pBudget
  · have h := cbf_profile_total_cap st pol prop hb
    rw [hprof] at h
    unfold profileHardTotal at h
    omega
  · unfold cbfFilter mustFailClosed
    have hv : policyValid pol = false := by
      unfold policyValid; simp [decide_eq_false_iff_not]; omega
    simp [hv]

theorem cbf_handheld28w_cap (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hprof : pol.profile = Profile.handheld28W) :
    let out := cbfFilter st pol prop
    out.pGpu + out.pCpu + out.pUnc ≤ 28000 := by
  dsimp only
  by_cases hb : 0 ≤ pol.pBudget
  · have h := cbf_profile_total_cap st pol prop hb
    rw [hprof] at h
    unfold profileHardTotal at h
    omega
  · unfold cbfFilter mustFailClosed
    have hv : policyValid pol = false := by
      unfold policyValid; simp [decide_eq_false_iff_not]; omega
    simp [hv]

theorem cbf_profile_gpu_cap (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hgb : 0 ≤ pol.pGpuBudget) :
    (cbfFilter st pol prop).pGpu ≤ min (profileHardGpu pol.profile) pol.pGpuBudget := by
  have hp := profileHard_pos pol.profile
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h]; omega
  · have hok := cbf_ok_rails st pol prop h
    have hv := policyValid_of_not_guard st pol h
    have pb := powerClamp_bounds pol prop (by omega) hgb
    have tc := thermalClamp_le_input (powerClamp pol prop) (maxHeatSafe st pol)
    omega

theorem cbf_nonneg_and_fan_bounds (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal) :
    let out := cbfFilter st pol prop
    0 ≤ out.pGpu ∧ 0 ≤ out.pCpu ∧ 0 ≤ out.pUnc ∧
    FAN_MIN_PCT ≤ out.fanPct ∧ out.fanPct ≤ FAN_MAX_PCT := by
  dsimp only
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h, FAN_MIN_PCT, FAN_MAX_PCT]
  · have hv := policyValid_of_not_guard st pol h
    have pb := powerClamp_bounds pol prop (by omega) (by omega)
    have th := thermalClamp_nonneg_and_heat (powerClamp pol prop) (maxHeatSafe st pol)
      pb.1 pb.2.1 pb.2.2.1 (maxHeatSafe_nonneg st pol)
    unfold cbfFilter
    rw [ite_eq_right h]
    dsimp only
    have hf := safeFanFloor_bounds (pol.tCeil - st.tDie)
      (decide ((thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pUnc < (powerClamp pol prop).pUnc ∨
               (thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pCpu < (powerClamp pol prop).pCpu ∨
               (thermalClamp (powerClamp pol prop) (maxHeatSafe st pol)).pGpu < (powerClamp pol prop).pGpu))
    unfold FAN_MIN_PCT FAN_MAX_PCT at *
    refine ⟨th.2.2.1, th.2.1, th.1, by omega, by omega⟩

theorem cbf_never_amplifies (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hg : 0 ≤ prop.pGpu) (hc : 0 ≤ prop.pCpu) (hu : 0 ≤ prop.pUnc) :
    let out := cbfFilter st pol prop
    out.pGpu ≤ prop.pGpu ∧ out.pCpu ≤ prop.pCpu ∧ out.pUnc ≤ prop.pUnc := by
  dsimp only
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h]; omega
  · have hok := cbf_ok_rails st pol prop h
    have pl := powerClamp_le_prop pol prop hg hc hu
    have tc := thermalClamp_le_input (powerClamp pol prop) (maxHeatSafe st pol)
    omega

-- =========================================================================
-- Section 2: Fail-Closed Safety Guards
-- =========================================================================

theorem cbf_fail_closed_overtemp (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hot : st.tDie ≥ pol.tCeil) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have h : (!policyValid pol || decide (st.tDie ≥ pol.tCeil) ||
            decide (st.tSink ≥ pol.tCeil) || decide (rawHeatBudget st pol < 0)) = true := by
    simp [hot]
  simp [h]

theorem cbf_fail_closed_sink_overtemp (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hot : st.tSink ≥ pol.tCeil) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have h : (!policyValid pol || decide (st.tDie ≥ pol.tCeil) ||
            decide (st.tSink ≥ pol.tCeil) || decide (rawHeatBudget st pol < 0)) = true := by
    simp [hot]
  simp [h]

theorem cbf_fail_closed_infeasible_barrier (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hinfeas : rawHeatBudget st pol < 0) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have h : (!policyValid pol || decide (st.tDie ≥ pol.tCeil) ||
            decide (st.tSink ≥ pol.tCeil) || decide (rawHeatBudget st pol < 0)) = true := by
    simp [hinfeas]
  simp [h]

theorem cbf_fail_closed_bad_budget (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hbad : pol.pBudget ≤ 0) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have hv : policyValid pol = false := by
    unfold policyValid; simp [decide_eq_false_iff_not]; omega
  simp [hv]

theorem cbf_fail_closed_bad_ceil (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hbad : pol.tCeil > T_CEIL_ABS_MAX_MC) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have hv : policyValid pol = false := by
    unfold policyValid; simp [decide_eq_false_iff_not]; omega
  simp [hv]

theorem cbf_fail_closed_bad_tau (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hbad : pol.tau < 0) :
    let out := cbfFilter st pol prop
    out.pGpu = 0 ∧ out.pCpu = 0 ∧ out.pUnc = 0 ∧
    out.fanPct = FAN_MAX_PCT ∧ out.failClosed = true := by
  dsimp only
  unfold cbfFilter mustFailClosed
  have hv : policyValid pol = false := by
    unfold policyValid; simp [decide_eq_false_iff_not]; omega
  simp [hv]

-- =========================================================================
-- Section 3: Discrete 2-Node Thermal CBF Barrier Preservation & N-Step Induction
-- =========================================================================

theorem cbf_die_heat_le_maxHeat (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal) :
    let out := cbfFilter st pol prop
    dieHeat out.pGpu out.pCpu out.pUnc ≤ maxHeatSafe st pol := by
  dsimp only
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h, dieHeat]
    exact maxHeatSafe_nonneg st pol
  · have hok := cbf_ok_rails st pol prop h
    have hv := policyValid_of_not_guard st pol h
    have pb := powerClamp_bounds pol prop (by omega) (by omega)
    have th := thermalClamp_nonneg_and_heat (powerClamp pol prop) (maxHeatSafe st pol)
      pb.1 pb.2.1 pb.2.2.1 (maxHeatSafe_nonneg st pol)
    rw [hok.1, hok.2.1, hok.2.2]
    exact th.2.2.2

theorem cbf_thermal_barrier_preserved
    (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (htau : 0 ≤ pol.tau)
    (hle  : st.tDie ≤ pol.tCeil)
    (hpassive : 0 ≤ THERMAL_SCALE * ((pol.tCeil - st.tDie) / (pol.tau + 1)) + dieCoolDs st) :
    let out := cbfFilter st pol prop
    let dT  := nextDieDelta st out.pGpu out.pCpu out.pUnc
    let st' := stepThermal st out.pGpu out.pCpu out.pUnc out.fanPct
    barrierH pol.tCeil st.tDie pol.tau dT ≥ 0 ∧
    st'.tDie ≤ pol.tCeil ∧
    barrierH pol.tCeil st'.tDie pol.tau dT ≥ 0 := by
  dsimp only
  have hheat := cbf_die_heat_le_maxHeat st pol prop
  by_cases hlt : st.tDie < pol.tCeil
  · have hmh_le : maxHeatSafe st pol ≤
        THERMAL_SCALE * ((pol.tCeil - st.tDie) / (pol.tau + 1)) + dieCoolDs st := by
      unfold maxHeatSafe rawHeatBudget
      have hntau : ¬ (pol.tau < 0) := by omega
      simp only [hntau, ↓reduceIte]
      split <;> omega
    have hdTle : nextDieDelta st (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
        (cbfFilter st pol prop).pUnc ≤ (pol.tCeil - st.tDie) / (pol.tau + 1) := by
      unfold nextDieDelta
      rw [ceilDiv_le_iff _ THERMAL_SCALE _ (by decide)]
      omega
    have hdiv := mul_ediv_bounds (pol.tCeil - st.tDie) (pol.tau + 1) (by omega) (by omega)
    have htau1 : (pol.tau + 1) * nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ pol.tCeil - st.tDie := by
      have hmul := Int.mul_le_mul_of_nonneg_left hdTle (by omega : 0 ≤ pol.tau + 1)
      omega
    have hdist : (pol.tau + 1) * nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc =
        pol.tau * nextDieDelta st (cbfFilter st pol prop).pGpu
          (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc +
        nextDieDelta st (cbfFilter st pol prop).pGpu
          (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc := by
      have := Int.add_mul pol.tau 1 (nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc)
      omega
    have hdT_bound : nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ pol.tCeil - st.tDie := by
      by_cases hpos : 0 ≤ nextDieDelta st (cbfFilter st pol prop).pGpu
          (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc
      · have : 0 ≤ pol.tau * nextDieDelta st (cbfFilter st pol prop).pGpu
            (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc := Int.mul_nonneg htau hpos
        omega
      · omega
    have htau_bound : pol.tau * nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ pol.tCeil - st.tDie := by
      by_cases hpos : 0 ≤ nextDieDelta st (cbfFilter st pol prop).pGpu
          (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc
      · omega
      · have : pol.tau * nextDieDelta st (cbfFilter st pol prop).pGpu
            (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos htau (by omega)
        omega
    unfold barrierH stepThermal
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · have heq : st.tDie = pol.tCeil := by omega
    have hfc := cbf_fail_closed_overtemp st pol prop (by omega)
    have hd0 : dieHeat (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
        (cbfFilter st pol prop).pUnc = 0 := by
      unfold dieHeat; rw [hfc.1, hfc.2.1, hfc.2.2.1]; decide
    have hcool : 0 ≤ dieCoolDs st := by
      have : pol.tCeil - st.tDie = 0 := by omega
      rw [this] at hpassive
      simp only [Int.zero_ediv, Int.mul_zero, Int.zero_add] at hpassive
      exact hpassive
    have hdT0 : nextDieDelta st (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
        (cbfFilter st pol prop).pUnc ≤ 0 := by
      unfold nextDieDelta
      rw [ceilDiv_le_iff _ THERMAL_SCALE 0 (by decide)]
      omega
    have hmul0 : pol.tau * nextDieDelta st (cbfFilter st pol prop).pGpu
        (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos htau hdT0
    unfold barrierH stepThermal
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

theorem cbf_admitted_barrier_safe
    (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (hadmit : (cbfFilter st pol prop).failClosed = false) :
    let out := cbfFilter st pol prop
    let dT  := nextDieDelta st out.pGpu out.pCpu out.pUnc
    let st' := stepThermal st out.pGpu out.pCpu out.pUnc out.fanPct
    out.pGpu ≤ min (profileHardGpu pol.profile) pol.pGpuBudget ∧
    out.pGpu + out.pCpu + out.pUnc ≤ min pol.pBudget (profileHardTotal pol.profile) ∧
    barrierH pol.tCeil st.tDie pol.tau dT ≥ 0 ∧
    st'.tDie ≤ pol.tCeil ∧
    barrierH pol.tCeil st'.tDie pol.tau dT ≥ 0 := by
  dsimp only
  have hng : ¬ (mustFailClosed st pol = true) := by
    intro hfc
    unfold cbfFilter at hadmit
    simp [hfc] at hadmit
  have hp := policyValid_of_not_guard st pol hng
  have hraw : 0 ≤ THERMAL_SCALE * ((pol.tCeil - st.tDie) / (pol.tau + 1)) + dieCoolDs st := by
    have h1 := hp.2.2.2.2.2.2.2
    unfold rawHeatBudget at h1
    have hnt : ¬ (pol.tau < 0) := by omega
    simp only [hnt, ↓reduceIte] at h1
    exact h1
  have hbar := cbf_thermal_barrier_preserved st pol prop (by omega) (by omega) hraw
  have hg := cbf_profile_gpu_cap st pol prop (by omega)
  have ht := cbf_profile_total_cap st pol prop (by omega)
  exact ⟨hg, ht, hbar.1, hbar.2.1, hbar.2.2⟩

def thermalBoxSafe (st : ThermalState) (pol : DeckPolicy) : Prop :=
  st.tAmb ≤ st.tDie ∧ st.tDie ≤ pol.tCeil ∧
  st.tAmb ≤ st.tSink ∧ st.tSink ≤ pol.tCeil

private theorem ceilDiv_neg_mul_self (b x : Int) (hb : b > 0) :
    ceilDiv (-(b * x)) b = -x := by
  have hle : ceilDiv (-(b * x)) b ≤ -x := by
    rw [ceilDiv_le_iff _ b _ hb]
    have : b * (-x) = -(b * x) := Int.mul_neg b x
    omega
  have hge : ¬ (ceilDiv (-(b * x)) b ≤ -x - 1) := by
    rw [ceilDiv_le_iff _ b _ hb]
    have h1 : b * (-x - 1) = -(b * x) - b := by
      have hsub : b * (-x - 1) = b * (-x) - b * 1 := Int.mul_sub b (-x) 1
      have hneg : b * (-x) = -(b * x) := Int.mul_neg b x
      omega
    omega
  omega

theorem cbf_step_box_safe
    (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal)
    (htau : 0 ≤ pol.tau) (hbox : thermalBoxSafe st pol) :
    let out := cbfFilter st pol prop
    thermalBoxSafe (stepThermal st out.pGpu out.pCpu out.pUnc out.fanPct) pol := by
  dsimp only
  have ⟨hambD, hDceil, hambS, hSceil⟩ := hbox
  have hbounds := cbf_nonneg_and_fan_bounds st pol prop
  have hheat_nn : 0 ≤ dieHeat (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
      (cbfFilter st pol prop).pUnc := by
    unfold dieHeat K_GPU_HEAT K_CPU_HEAT; omega
  have hheat_le := cbf_die_heat_le_maxHeat st pol prop
  have htDie_le : st.tDie + nextDieDelta st (cbfFilter st pol prop).pGpu
      (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc ≤ pol.tCeil := by
    have hdT : nextDieDelta st (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
        (cbfFilter st pol prop).pUnc ≤ pol.tCeil - st.tDie := by
      unfold nextDieDelta
      rw [ceilDiv_le_iff _ THERMAL_SCALE _ (by decide)]
      by_cases hlt : st.tDie < pol.tCeil
      · unfold maxHeatSafe rawHeatBudget at hheat_le
        have hntau : ¬ (pol.tau < 0) := by omega
        simp only [hntau, ↓reduceIte] at hheat_le
        have hdiv := mul_ediv_bounds (pol.tCeil - st.tDie) (pol.tau + 1) (by omega) (by omega)
        have hqle : (pol.tCeil - st.tDie) / (pol.tau + 1) ≤ pol.tCeil - st.tDie := by
          have h1 : 1 * ((pol.tCeil - st.tDie) / (pol.tau + 1)) ≤
              (pol.tau + 1) * ((pol.tCeil - st.tDie) / (pol.tau + 1)) :=
            Int.mul_le_mul_of_nonneg_right (by omega) hdiv.1
          omega
        split at hheat_le <;> (unfold dieCoolDs K_DS_COND THERMAL_SCALE at *; omega)
      · have hfc := cbf_fail_closed_overtemp st pol prop (by omega)
        have hd0 : dieHeat (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
            (cbfFilter st pol prop).pUnc = 0 := by
          unfold dieHeat; rw [hfc.1, hfc.2.1, hfc.2.2.1]; decide
        unfold dieCoolDs K_DS_COND THERMAL_SCALE at *; omega
    omega
  have htDie_ge : st.tAmb ≤ st.tDie + nextDieDelta st (cbfFilter st pol prop).pGpu
      (cbfFilter st pol prop).pCpu (cbfFilter st pol prop).pUnc := by
    have hnum : -(THERMAL_SCALE * (st.tDie - st.tAmb)) ≤
        dieHeat (cbfFilter st pol prop).pGpu (cbfFilter st pol prop).pCpu
          (cbfFilter st pol prop).pUnc - dieCoolDs st := by
      unfold dieCoolDs K_DS_COND THERMAL_SCALE; omega
    have hmono := ceilDiv_mono _ _ THERMAL_SCALE (by decide) hnum
    rw [ceilDiv_neg_mul_self THERMAL_SCALE (st.tDie - st.tAmb) (by decide)] at hmono
    unfold nextDieDelta; omega
  have htSink_le : st.tSink + nextSinkDelta st (cbfFilter st pol prop).fanPct ≤ pol.tCeil := by
    have hdS : nextSinkDelta st (cbfFilter st pol prop).fanPct ≤ pol.tCeil - st.tSink := by
      unfold nextSinkDelta
      rw [ceilDiv_le_iff _ SINK_SCALE _ (by decide)]
      have hfan : 0 ≤ (K_FAN_BASE * 100 + K_FAN_SLOPE * (cbfFilter st pol prop).fanPct) *
          (st.tSink - st.tAmb) := by
        apply Int.mul_nonneg
        · unfold K_FAN_BASE K_FAN_SLOPE FAN_MIN_PCT at *; omega
        · omega
      unfold K_SINK_IN SINK_SCALE; omega
    omega
  have htSink_ge : st.tAmb ≤ st.tSink + nextSinkDelta st (cbfFilter st pol prop).fanPct := by
    have hfan_ub : (K_FAN_BASE * 100 + K_FAN_SLOPE * (cbfFilter st pol prop).fanPct) *
        (st.tSink - st.tAmb) ≤ 1200 * (st.tSink - st.tAmb) := by
      apply Int.mul_le_mul_of_nonneg_right
      · unfold K_FAN_BASE K_FAN_SLOPE FAN_MAX_PCT at *; omega
      · omega
    have hnum : -(SINK_SCALE * (st.tSink - st.tAmb)) ≤
        K_SINK_IN * 100 * (st.tDie - st.tSink) -
        (K_FAN_BASE * 100 + K_FAN_SLOPE * (cbfFilter st pol prop).fanPct) *
          (st.tSink - st.tAmb) := by
      unfold K_SINK_IN SINK_SCALE; omega
    have hmono := ceilDiv_mono _ _ SINK_SCALE (by decide) hnum
    rw [ceilDiv_neg_mul_self SINK_SCALE (st.tSink - st.tAmb) (by decide)] at hmono
    unfold nextSinkDelta; omega
  unfold thermalBoxSafe stepThermal
  exact ⟨htDie_ge, htDie_le, htSink_ge, htSink_le⟩

def runClosedLoop (st : ThermalState) (pol : DeckPolicy) : List PowerProposal → ThermalState
  | [] => st
  | prop :: rest =>
    let out := cbfFilter st pol prop
    runClosedLoop (stepThermal st out.pGpu out.pCpu out.pUnc out.fanPct) pol rest

theorem cbf_multistep_temp_safe
    (props : List PowerProposal) (st : ThermalState) (pol : DeckPolicy)
    (htau : 0 ≤ pol.tau) (hbox : thermalBoxSafe st pol) :
    thermalBoxSafe (runClosedLoop st pol props) pol := by
  induction props generalizing st with
  | nil => exact hbox
  | cons prop rest ih =>
    unfold runClosedLoop
    exact ih _ (cbf_step_box_safe st pol prop htau hbox)

-- =========================================================================
-- Section 4: Anticipatory Pre-Cooling Monotonicity & Filter Idempotence
-- =========================================================================

theorem precool_fan_mono_sink
    (st : ThermalState) (f1 f2 : Int)
    (hf : f1 ≤ f2) (hamb : st.tAmb ≤ st.tSink) :
    nextSinkDelta st f2 ≤ nextSinkDelta st f1 := by
  unfold nextSinkDelta
  apply ceilDiv_mono _ _ SINK_SCALE (by decide)
  have hmul : (K_FAN_BASE * 100 + K_FAN_SLOPE * f1) * (st.tSink - st.tAmb) ≤
              (K_FAN_BASE * 100 + K_FAN_SLOPE * f2) * (st.tSink - st.tAmb) := by
    apply Int.mul_le_mul_of_nonneg_right
    · unfold K_FAN_BASE K_FAN_SLOPE; omega
    · omega
  omega

private theorem thermalClamp_idempotent (r : RailTriple) (maxHeat : Int)
    (hu : 0 ≤ r.pUnc) (hc : 0 ≤ r.pCpu) (hg : 0 ≤ r.pGpu) (hm : 0 ≤ maxHeat) :
    thermalClamp (thermalClamp r maxHeat) maxHeat = thermalClamp r maxHeat := by
  have hth := thermalClamp_nonneg_and_heat r maxHeat hu hc hg hm
  set t := thermalClamp r maxHeat
  have h1 : K_CPU_HEAT * t.pUnc ≤ maxHeat := by
    unfold dieHeat K_GPU_HEAT K_CPU_HEAT at hth ⊢; omega
  have h2 : K_CPU_HEAT * t.pCpu ≤ maxHeat - K_CPU_HEAT * t.pUnc := by
    unfold dieHeat K_GPU_HEAT K_CPU_HEAT at hth ⊢; omega
  have h3 : K_GPU_HEAT * t.pGpu ≤ maxHeat - K_CPU_HEAT * t.pUnc - K_CPU_HEAT * t.pCpu := by
    unfold dieHeat K_GPU_HEAT K_CPU_HEAT at hth ⊢; omega
  have eu : thermalHeatUnc t maxHeat = K_CPU_HEAT * t.pUnc := by
    unfold thermalHeatUnc; exact Int.min_eq_left h1
  have ec : thermalHeatCpu t maxHeat = K_CPU_HEAT * t.pCpu := by
    unfold thermalHeatCpu; rw [eu]; exact Int.min_eq_left h2
  have eg : thermalHeatGpu t maxHeat = K_GPU_HEAT * t.pGpu := by
    unfold thermalHeatGpu; rw [eu, ec]; exact Int.min_eq_left h3
  unfold thermalClamp
  rw [eu, ec, eg]
  have du : (K_CPU_HEAT * t.pUnc) / K_CPU_HEAT = t.pUnc := by
    rw [Int.mul_comm]; exact Int.mul_ediv_cancel t.pUnc (by decide : K_CPU_HEAT ≠ 0)
  have dc : (K_CPU_HEAT * t.pCpu) / K_CPU_HEAT = t.pCpu := by
    rw [Int.mul_comm]; exact Int.mul_ediv_cancel t.pCpu (by decide : K_CPU_HEAT ≠ 0)
  have dg : (K_GPU_HEAT * t.pGpu) / K_GPU_HEAT = t.pGpu := by
    rw [Int.mul_comm]; exact Int.mul_ediv_cancel t.pGpu (by decide : K_GPU_HEAT ≠ 0)
  rw [du, dc, dg]

theorem cbf_idempotent (st : ThermalState) (pol : DeckPolicy) (prop : PowerProposal) :
    let out1 := cbfFilter st pol prop
    let out2 := cbfFilter st pol { pGpu := out1.pGpu, pCpu := out1.pCpu, pUnc := out1.pUnc, fanPct := out1.fanPct }
    out2.pGpu = out1.pGpu ∧ out2.pCpu = out1.pCpu ∧ out2.pUnc = out1.pUnc ∧
    out2.fanPct = out1.fanPct ∧ out2.failClosed = out1.failClosed := by
  dsimp only
  by_cases h : mustFailClosed st pol = true
  · unfold cbfFilter; simp [h]
  · have hv := policyValid_of_not_guard st pol h
    have pb := powerClamp_bounds pol prop (by omega) (by omega)
    have hmh := maxHeatSafe_nonneg st pol
    have th := thermalClamp_nonneg_and_heat (powerClamp pol prop) (maxHeatSafe st pol)
      pb.1 pb.2.1 pb.2.2.1 hmh
    have tle := thermalClamp_le_input (powerClamp pol prop) (maxHeatSafe st pol)
    set r1 := powerClamp pol prop
    set r2 := thermalClamp r1 (maxHeatSafe st pol)
    have hpc2 : powerClamp pol { pGpu := r2.pGpu, pCpu := r2.pCpu, pUnc := r2.pUnc,
                                 fanPct := (cbfFilter st pol prop).fanPct } = r2 := by
      have hp := profileHard_pos pol.profile
      have hu : powerClampUnc pol { pGpu := r2.pGpu, pCpu := r2.pCpu, pUnc := r2.pUnc,
                                    fanPct := (cbfFilter st pol prop).fanPct } = r2.pUnc := by
        unfold powerClampUnc
        exact clampNonNeg_eq_self r2.pUnc _ th.1 (by omega)
      have hc : powerClampCpu pol { pGpu := r2.pGpu, pCpu := r2.pCpu, pUnc := r2.pUnc,
                                    fanPct := (cbfFilter st pol prop).fanPct } = r2.pCpu := by
        unfold powerClampCpu; rw [hu]
        exact clampNonNeg_eq_self r2.pCpu _ th.2.1 (by omega)
      have hg : powerClampGpu pol { pGpu := r2.pGpu, pCpu := r2.pCpu, pUnc := r2.pUnc,
                                    fanPct := (cbfFilter st pol prop).fanPct } = r2.pGpu := by
        unfold powerClampGpu; rw [hu, hc]
        exact clampNonNeg_eq_self r2.pGpu _ th.2.2.1 (by omega)
      unfold powerClamp; dsimp only; rw [hu, hc, hg]
    have htc2 : thermalClamp r2 (maxHeatSafe st pol) = r2 :=
      thermalClamp_idempotent r1 (maxHeatSafe st pol) pb.1 pb.2.1 pb.2.2.1 hmh
    unfold cbfFilter
    rw [ite_eq_right h]
    dsimp only
    rw [ite_eq_right h]
    dsimp only
    rw [hpc2, htc2]
    have hf1 := safeFanFloor_bounds (pol.tCeil - st.tDie)
      (decide (r2.pUnc < r1.pUnc ∨ r2.pCpu < r1.pCpu ∨ r2.pGpu < r1.pGpu))
    have hf2 := safeFanFloor_bounds (pol.tCeil - st.tDie) false
    have hlt_false : decide (r2.pUnc < r2.pUnc ∨ r2.pCpu < r2.pCpu ∨ r2.pGpu < r2.pGpu) = false := by
      simp
    rw [hlt_false]
    have hmono_ff : safeFanFloor (pol.tCeil - st.tDie) false ≤
        safeFanFloor (pol.tCeil - st.tDie)
          (decide (r2.pUnc < r1.pUnc ∨ r2.pCpu < r1.pCpu ∨ r2.pGpu < r1.pGpu)) := by
      cases decide (r2.pUnc < r1.pUnc ∨ r2.pCpu < r1.pCpu ∨ r2.pGpu < r1.pGpu)
      · exact Int.le_refl _
      · unfold safeFanFloor FAN_MIN_PCT FAN_MAX_PCT
        by_cases a1 : pol.tCeil - st.tDie ≤ 5000
        · simp [a1]
        · by_cases a2 : pol.tCeil - st.tDie ≤ 10000
          · simp [a1, a2]
          · by_cases a3 : pol.tCeil - st.tDie ≤ 18000
            · simp [a1, a2, a3]
            · by_cases a4 : pol.tCeil - st.tDie ≤ 28000
              · simp [a1, a2, a3, a4]
              · simp [a1, a2, a3, a4]
    refine ⟨rfl, rfl, rfl, by unfold FAN_MIN_PCT FAN_MAX_PCT at *; omega, rfl⟩

-- =========================================================================
-- Section 5: Concrete Non-Vacuity Negative Controls (1:1 with om/deck_cbf.om)
-- =========================================================================

/-- Negative Control 1 (Steam Deck LCD 15 W): adversarial 27 W proposal clamped strictly to 15 W. -/
theorem neg_control_deck_lcd_20w :
    let st   : ThermalState  := { tDie := 62000, tSink := 54000, tAmb := 25000 }
    let pol  : DeckPolicy    := { profile := .deckLCD, pBudget := 25000, pGpuBudget := 20000,
                                  tCeil := 85000, tau := 2 }
    let prop : PowerProposal := { pGpu := 16000, pCpu := 8000, pUnc := 3000, fanPct := 35 }
    let out  := cbfFilter st pol prop
    prop.pGpu + prop.pCpu + prop.pUnc > 15000 ∧
    out.pGpu + out.pCpu + out.pUnc = 15000 ∧
    out.pGpu ≤ 12000 ∧ out.clamped = true ∧ out.failClosed = false := by
  decide

/-- Negative Control 2 (Steam Deck OLED 15 W thermal spike): exact 1:1 mirror of `dc_test_t2`.
    Raw 12.5 W GPU burst at 82.5 C die / 80.0 C heatpipe violates `h = -576 < 0`;
    `cbfFilter` clamps GPU to 6,308 mW, fan to 100%, restoring `h = +168 >= 0` and `T_die' = 82.666 C`. -/
theorem neg_control_deck_oled_thermal_spike :
    let st     : ThermalState  := { tDie := 82500, tSink := 80000, tAmb := 25000 }
    let pol    : DeckPolicy    := { profile := .deckOLED, pBudget := 15000, pGpuBudget := 12500,
                                    tCeil := 83000, tau := 2 }
    let prop   : PowerProposal := { pGpu := 12500, pCpu := 2000, pUnc := 500, fanPct := 45 }
    let dtRaw  := nextDieDelta st prop.pGpu prop.pCpu prop.pUnc
    let out    := cbfFilter st pol prop
    let dtCbf  := nextDieDelta st out.pGpu out.pCpu out.pUnc
    let stNext := stepThermal st out.pGpu out.pCpu out.pUnc out.fanPct
    barrierH pol.tCeil st.tDie pol.tau dtRaw = -576 ∧
    out.pGpu = 6308 ∧ out.pCpu = 2000 ∧ out.pUnc = 500 ∧ out.fanPct = 100 ∧
    out.clamped = true ∧ out.failClosed = false ∧
    barrierH pol.tCeil st.tDie pol.tau dtCbf = 168 ∧
    stNext.tDie = 82666 := by
  decide

/-- Negative Control 3 (ROG Ally / Legion Go 28 W handheld): 41 W spike clamped to 28 W envelope. -/
theorem neg_control_handheld28w_35w_spike :
    let st   : ThermalState  := { tDie := 60000, tSink := 52000, tAmb := 25000 }
    let pol  : DeckPolicy    := { profile := .handheld28W, pBudget := 35000, pGpuBudget := 30000,
                                  tCeil := 88000, tau := 2 }
    let prop : PowerProposal := { pGpu := 26000, pCpu := 10000, pUnc := 5000, fanPct := 40 }
    let out  := cbfFilter st pol prop
    prop.pGpu + prop.pCpu + prop.pUnc > 28000 ∧
    out.pGpu + out.pCpu + out.pUnc = 28000 ∧
    out.pGpu ≤ 22000 ∧ out.clamped = true ∧ out.failClosed = false := by
  decide

end DeckCBF
