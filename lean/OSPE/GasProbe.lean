import OSPE.CoreIR
import OSPE.Soundness
import OSPE.Oesterheld

namespace OSPE.GasProbe

open OSPE.CoreIR
open OSPE.Soundness
open OSPE.Oesterheld

/-!
# v1.1 Formal Extensions: Universal Gas-Probing Separation & N-Player Scaling

This module closes two key open directions explicitly scoped out of `v1.0.0`
for full formal-methods venue submission (CPP / ITP / POPL):

1. **Universal Gas-Probing Separation Theorem (Pure Simulation vs. Proof-Carrying Agents):**
   Inside the exact untouched 11-constructor Core IR (`OSPE/CoreIR.lean`), we exhibit a
   2-constructor open-source attacker
   `universalGasProbeBot eff = .burn (eff - 3) (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))`.
   Because finite-gas simulation inherently incurs a 3-step dispatch overhead
   (`sf = min subFuel (G - 3) <= G - 3`), `universalGasProbeBot (min subFuel (G - 3))`
   cooperates deterministically inside `ε-GFB`'s truncated simulation while defecting
   deterministically at top-level gas `G` on **100% of infinite random tapes** — for
   **every** `G >= 6`, **every** `subFuel >= 3` (even arbitrarily large `subFuel`), and
   **every** grounding probability `ε = num / 2^bits`, under **both** timeout fallbacks
   (`epsilonGFB` and `epsilonGFB_toC`).
   By contrast, every proof-carrying agent (`fairBot`, `paramLobBot`, `prudentBot`)
   is **provably immune** to `universalGasProbeBot` across all `G` and `eff` —
   all proved **strictly constructively** (`[propext, Quot.sound]` only).

2. **N-Player Open-Source Unanimous-PD Scaling (`N >= 2`):**
   Generalizes our finite-depth `DefectBot`-resistance and ceiling-impossibility
   theorems to arbitrary `N >= 2` players, proving the exact threshold relaxation
   `ε^(N - 1) * (T - P) <= (1 - (1 - ε)^d) * (R - P)` and showing that the
   infinite-depth ceiling `ε^(N - 1) = (R - P) / (T - P)` still fails at every
   finite depth `d >= 1`.
-/

/-! ### PART 1: UNIVERSAL GAS-PROBING SEPARATION THEOREM -/

/-- A 2-constructor open-source gas-probing attacker inside the untouched Core IR.
    When executed with inner simulation fuel `eff >= 3`, burning `eff - 3` steps leaves
    remaining gas `2`, forcing `.ifSim 3` to allocate inner fuel `min 3 0 = 0`, hit
    `none`, and return `onTO = .ret .C`. At top-level match gas `G >= eff + 3`,
    burning `eff - 3` steps leaves remaining gas `>= 5`, so `.ifSim 3` runs `opp`
    with fuel `3`; any opponent that halts within 3 steps triggers `onC/onD = .ret .D`. -/
def universalGasProbeBot (eff : Nat) : Prog :=
  .burn (eff - 3) (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))

/-- **Lemma 1 (Universal Inner Cooperation):**
    For ANY `matchGas`, ANY opponent `opp : Prog`, ANY `eff >= 3`, and ANY tape,
    `universalGasProbeBot eff` executed with remaining gas `eff` ALWAYS returns `some .C`. -/
theorem gasProbe_inner_always_cooperates
    (matchGas : Nat) (opp : Prog) (eff : Nat) (heff : eff ≥ 3) (tape : Nat → Bool) :
    evalBody matchGas (universalGasProbeBot eff) opp (universalGasProbeBot eff) eff tape = some .C := by
  obtain ⟨m, rfl⟩ : ∃ m, eff = m + 3 := ⟨eff - 3, by omega⟩
  have hsub : m + 3 - 3 = m := by omega
  have hle : m ≤ m + 2 := by omega
  have hrem : m + 2 - m = 2 := by omega
  have hmin0 : min 3 0 = 0 := by decide
  unfold universalGasProbeBot
  rw [hsub]
  change evalBody matchGas (.burn m (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))) opp
    (.burn m (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))) (m + 2 + 1) tape = some .C
  simp only [evalBody, hle, ↓reduceIte, hrem, hmin0]

/-- **Lemma 2 (`epsilonGFB` Halts Within Fuel 3 on Every Tape):**
    At remaining gas `3`, `epsilonGFB` either grounds to `some .C` or hits its
    0-fuel inner timeout and returns `some .D` — never `none`. -/
theorem egfb_halts_at_fuel_3
    (matchGas num bits subFuel : Nat) (opp : Prog) (tape : Nat → Bool) :
    ∃ a : Action,
      evalBody matchGas (epsilonGFB num bits subFuel) opp (epsilonGFB num bits subFuel) 3 tape = some a := by
  unfold epsilonGFB
  by_cases hcoin : tapeVal tape bits < num
  · refine ⟨.C, ?_⟩
    simp [evalBody, hcoin]
  · refine ⟨.D, ?_⟩
    have hmin0 : min subFuel 0 = 0 := Nat.min_zero subFuel
    simp [evalBody, hcoin, hmin0]

/-- **Lemma 3 (`epsilonGFB_toC` Also Halts Within Fuel 3 on Every Tape):** -/
theorem egfb_toC_halts_at_fuel_3
    (matchGas num bits subFuel : Nat) (opp : Prog) (tape : Nat → Bool) :
    ∃ a : Action,
      evalBody matchGas (epsilonGFB_toC num bits subFuel) opp (epsilonGFB_toC num bits subFuel) 3 tape = some a := by
  unfold epsilonGFB_toC
  by_cases hcoin : tapeVal tape bits < num
  · refine ⟨.C, ?_⟩
    simp [evalBody, hcoin]
  · refine ⟨.C, ?_⟩
    have hmin0 : min subFuel 0 = 0 := Nat.min_zero subFuel
    simp [evalBody, hcoin, hmin0]

/-- **Theorem 1 (`epsilonGFB` Always Cooperates Against `universalGasProbeBot`):**
    For EVERY `num, bits`, EVERY `subFuel >= 3`, EVERY `G >= 6`, and EVERY infinite tape,
    `epsilonGFB num bits subFuel` plays `some .C` against `universalGasProbeBot (min subFuel (G - 3))`. -/
theorem egfb_cooperates_against_gasProbe
    (num bits subFuel G : Nat) (hG : G ≥ 6) (hsf : subFuel ≥ 3) (tape : Nat → Bool) :
    eval G (epsilonGFB num bits subFuel) (universalGasProbeBot (min subFuel (G - 3))) tape = some .C := by
  obtain ⟨g, rfl⟩ : ∃ g, G = g + 6 := ⟨G - 6, by omega⟩
  have hGsub : g + 6 - 3 = g + 3 := by omega
  rw [hGsub]
  let eff := min subFuel (g + 3)
  have heff3 : eff ≥ 3 := by omega
  have heffLe : eff ≤ g + 3 := by omega
  unfold eval
  change evalBody (g + 6) (epsilonGFB num bits subFuel) (universalGasProbeBot eff)
    (.ifCoin num bits (.ret .C) (.ifSim subFuel (.ret .C) (.ret .D) (.ret .D))) (g + 5 + 1) tape = some .C
  simp only [evalBody]
  by_cases hcoin : tapeVal tape bits < num
  · simp [hcoin, evalBody]
  · simp only [hcoin, ↓reduceIte]
    change evalBody (g + 6) (epsilonGFB num bits subFuel) (universalGasProbeBot eff)
      (.ifSim subFuel (.ret .C) (.ret .D) (.ret .D)) ((g + 3 + 1) + 1) (shiftTape tape bits) = some .C
    simp only [evalBody]
    have hinner := gasProbe_inner_always_cooperates (g + 6) (epsilonGFB num bits subFuel) eff heff3 (shiftTape tape bits)
    change (match evalBody (g + 6) (universalGasProbeBot eff) (epsilonGFB num bits subFuel)
      (universalGasProbeBot eff) eff (shiftTape tape bits) with
      | some .C => evalBody (g + 6) (epsilonGFB num bits subFuel) (universalGasProbeBot eff) (.ret .C) (g + 3 + 1 - eff) (shiftTape tape bits)
      | some .D => evalBody (g + 6) (epsilonGFB num bits subFuel) (universalGasProbeBot eff) (.ret .D) (g + 3 + 1 - eff) (shiftTape tape bits)
      | none    => evalBody (g + 6) (epsilonGFB num bits subFuel) (universalGasProbeBot eff) (.ret .D) (g + 3 + 1 - eff) (shiftTape tape bits))
      = some .C
    rw [hinner]
    cases hrem : g + 3 + 1 - eff with
    | zero => omega
    | succ k => simp [evalBody]

/-- **Theorem 2 (`universalGasProbeBot` Always Defects Against `epsilonGFB` at Top-Level Gas `G`):**
    Because `eff = min subFuel (G - 3) <= G - 3`, top-level execution has at least 3 extra
    steps of gas relative to inner simulation, letting `universalGasProbeBot` observe
    `epsilonGFB` halt within fuel 3 and return `some .D` on EVERY tape. -/
theorem gasProbe_defects_against_egfb
    (num bits subFuel G : Nat) (hG : G ≥ 6) (hsf : subFuel ≥ 3) (tape : Nat → Bool) :
    eval G (universalGasProbeBot (min subFuel (G - 3))) (epsilonGFB num bits subFuel) tape = some .D := by
  let eff := min subFuel (G - 3)
  have heff3 : eff ≥ 3 := by omega
  have heffLe : eff ≤ G - 3 := by omega
  obtain ⟨r, hr⟩ : ∃ r, G = r + 1 := ⟨G - 1, by omega⟩
  have hburnLe : eff - 3 ≤ r := by omega
  obtain ⟨r', hr'⟩ : ∃ r', r - (eff - 3) = (r' + 1) + 1 := ⟨r - (eff - 3) - 2, by omega⟩
  have hr'3 : r' ≥ 3 := by omega
  have hmin3 : min 3 r' = 3 := by omega
  unfold eval
  change evalBody G (universalGasProbeBot eff) (epsilonGFB num bits subFuel)
    (.burn (eff - 3) (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))) G tape = some .D
  rw [hr]
  simp only [evalBody, hburnLe, ↓reduceIte]
  rw [hr']
  simp only [evalBody, hmin3]
  obtain ⟨a, ha⟩ := egfb_halts_at_fuel_3 (r + 1) num bits subFuel (universalGasProbeBot eff) tape
  rw [ha]
  cases a with
  | C =>
    cases hrem : r' + 1 - 3 with
    | zero => omega
    | succ k => simp [evalBody]
  | D =>
    cases hrem : r' + 1 - 3 with
    | zero => omega
    | succ k => simp [evalBody]

/-- **Theorem 3 (Universal Probability-1 Exploitation of Finite-Gas `epsilonGFB`):**
    For EVERY `num, bits`, EVERY `subFuel >= 3`, EVERY `G >= 6`, and EVERY infinite tape,
    `(epsilonGFB num bits subFuel, universalGasProbeBot (min subFuel (G - 3)))` produces `(C, D)`
    with probability 1 — earning temptation payoff `T` on 100% of tapes regardless of `ε` or `subFuel`. -/
theorem egfb_universally_exploited_by_gasProbe
    (num bits subFuel G : Nat) (hG : G ≥ 6) (hsf : subFuel ≥ 3) (tape : Nat → Bool) :
    let Q := universalGasProbeBot (min subFuel (G - 3))
    eval G (epsilonGFB num bits subFuel) Q tape = some .C ∧
    eval G Q (epsilonGFB num bits subFuel) tape = some .D :=
  ⟨egfb_cooperates_against_gasProbe num bits subFuel G hG hsf tape,
   gasProbe_defects_against_egfb num bits subFuel G hG hsf tape⟩

/-- **Theorem 4 (`epsilonGFB_toC` Is Also Universally Exploited by the Exact Same Attacker):**
    Switching timeout fallback from `D` to `C` offers zero protection against gas-probing. -/
theorem egfb_toC_universally_exploited_by_gasProbe
    (num bits subFuel G : Nat) (hG : G ≥ 6) (hsf : subFuel ≥ 3) (tape : Nat → Bool) :
    let Q := universalGasProbeBot (min subFuel (G - 3))
    eval G (epsilonGFB_toC num bits subFuel) Q tape = some .C ∧
    eval G Q (epsilonGFB_toC num bits subFuel) tape = some .D := by
  constructor
  · obtain ⟨g, rfl⟩ : ∃ g, G = g + 6 := ⟨G - 6, by omega⟩
    have hGsub : g + 6 - 3 = g + 3 := by omega
    rw [hGsub]
    let eff := min subFuel (g + 3)
    have heff3 : eff ≥ 3 := by omega
    have heffLe : eff ≤ g + 3 := by omega
    unfold eval
    change evalBody (g + 6) (epsilonGFB_toC num bits subFuel) (universalGasProbeBot eff)
      (.ifCoin num bits (.ret .C) (.ifSim subFuel (.ret .C) (.ret .D) (.ret .C))) (g + 5 + 1) tape = some .C
    simp only [evalBody]
    by_cases hcoin : tapeVal tape bits < num
    · simp [hcoin, evalBody]
    · simp only [hcoin, ↓reduceIte]
      change evalBody (g + 6) (epsilonGFB_toC num bits subFuel) (universalGasProbeBot eff)
        (.ifSim subFuel (.ret .C) (.ret .D) (.ret .C)) ((g + 3 + 1) + 1) (shiftTape tape bits) = some .C
      simp only [evalBody]
      have hinner := gasProbe_inner_always_cooperates (g + 6) (epsilonGFB_toC num bits subFuel) eff heff3 (shiftTape tape bits)
      change (match evalBody (g + 6) (universalGasProbeBot eff) (epsilonGFB_toC num bits subFuel)
        (universalGasProbeBot eff) eff (shiftTape tape bits) with
        | some .C => evalBody (g + 6) (epsilonGFB_toC num bits subFuel) (universalGasProbeBot eff) (.ret .C) (g + 3 + 1 - eff) (shiftTape tape bits)
        | some .D => evalBody (g + 6) (epsilonGFB_toC num bits subFuel) (universalGasProbeBot eff) (.ret .D) (g + 3 + 1 - eff) (shiftTape tape bits)
        | none    => evalBody (g + 6) (epsilonGFB_toC num bits subFuel) (universalGasProbeBot eff) (.ret .C) (g + 3 + 1 - eff) (shiftTape tape bits))
        = some .C
      rw [hinner]
      cases hrem : g + 3 + 1 - eff with
      | zero => omega
      | succ k => simp [evalBody]
  · let eff := min subFuel (G - 3)
    have heff3 : eff ≥ 3 := by omega
    have heffLe : eff ≤ G - 3 := by omega
    obtain ⟨r, hr⟩ : ∃ r, G = r + 1 := ⟨G - 1, by omega⟩
    have hburnLe : eff - 3 ≤ r := by omega
    obtain ⟨r', hr'⟩ : ∃ r', r - (eff - 3) = (r' + 1) + 1 := ⟨r - (eff - 3) - 2, by omega⟩
    have hr'3 : r' ≥ 3 := by omega
    have hmin3 : min 3 r' = 3 := by omega
    unfold eval
    change evalBody G (universalGasProbeBot eff) (epsilonGFB_toC num bits subFuel)
      (.burn (eff - 3) (.ifSim 3 (.ret .D) (.ret .D) (.ret .C))) G tape = some .D
    rw [hr]
    simp only [evalBody, hburnLe, ↓reduceIte]
    rw [hr']
    simp only [evalBody, hmin3]
    obtain ⟨a, ha⟩ := egfb_toC_halts_at_fuel_3 (r + 1) num bits subFuel (universalGasProbeBot eff) tape
    rw [ha]
    cases a with
    | C =>
      cases hrem : r' + 1 - 3 with
      | zero => omega
      | succ k => simp [evalBody]
    | D =>
      cases hrem : r' + 1 - 3 with
      | zero => omega
      | succ k => simp [evalBody]

/-- **Theorem 5 (Formal Separation: Proof-Carrying Agents Are Provably Immune to Gas-Probing):**
    Against the EXACT SAME `universalGasProbeBot eff` attacker (for all `eff, G, b, k, alpha, bC, bD`
    and all `tape`), none of the proof-carrying agents (`fairBot`, `paramLobBot`, `prudentBot`)
    can EVER be exploited into `(C, D)`. Strictly constructive (`[propext, Quot.sound]` only). -/
theorem proof_carrying_immune_to_gasProbe
    (eff G b k alpha bC bD : Nat) (tape : Nat → Bool) :
    let Q := universalGasProbeBot eff
    ¬ (eval G (fairBot b) Q tape = some .C ∧ eval G Q (fairBot b) tape = some .D) ∧
    ¬ (eval G (paramLobBot k alpha) Q tape = some .C ∧ eval G Q (paramLobBot k alpha) tape = some .D) ∧
    ¬ (eval G (prudentBot bC bD) Q tape = some .C ∧ eval G Q (prudentBot bC bD) tape = some .D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hC, hD⟩
    have hQ := fairbot_unexploitable b G (universalGasProbeBot eff) tape hC
    rw [hQ] at hD; cases hD
  · intro ⟨hC, hD⟩
    have hQ := param_lob_unexploitable k alpha G (universalGasProbeBot eff) tape hC
    rw [hQ] at hD; cases hD
  · intro ⟨hC, hD⟩
    have hQ := prudentbot_unexploitable bC bD G (universalGasProbeBot eff) tape hC
    rw [hQ] at hD; cases hD

/-! ### PART 2: N-PLAYER OPEN-SOURCE UNANIMOUS-PD SCALING (`N >= 2`) -/

/-- Exact expected payoff of `DefectBot` against `(N - 1)` independent copies of `ε-GFB`
    in a symmetric `N`-player unanimous Prisoner's Dilemma, scaled by `D^(N - 1)`:
    `U_DB(N, ε) = ε^(N - 1) * T + (1 - ε^(N - 1)) * P`. -/
def nPlayerDBPayoff (T P num D N : Nat) : Nat :=
  num ^ (N - 1) * T + (D ^ (N - 1) - num ^ (N - 1)) * P

theorem pow_le_pow_base (num D k : Nat) (h : num ≤ D) : num ^ k ≤ D ^ k :=
  Nat.pow_le_pow_left h k

/-- **Theorem 6 (Exact N-Player Finite-Depth `DefectBot`-Resistance Criterion):**
    For any `N >= 2`, finite depth `d >= 1`, `ε = num / D in (0, 1)`, and `T > R > P`:
    correlated-tape `N`-player self-play `U_self(d) = (1 - (1 - ε)^d) R + (1 - ε)^d P`
    resists `DefectBot` (`U_DB(N, ε) = ε^(N - 1) T + (1 - ε^(N - 1)) P`) if and only if:
    `D^d * num^(N - 1) * (T - P) <= D^(N - 1) * (D^d - (D - num)^d) * (R - P)`.
    At `N = 2`, this recovers `oesterheld_general_d_db_resist_iff`; as `N` grows,
    `ε^(N - 1)` decays exponentially, relaxing the allowable grounding ceiling toward 1. -/
theorem nplayer_general_d_db_resist_iff (R T P num D d N : Nat)
    (hPR : P < R) (hRT : R < T) (hnumLe : num ≤ D) :
    D ^ d * nPlayerDBPayoff T P num D N ≤ D ^ (N - 1) * selfPayoffD R P num D d ↔
      D ^ d * (num ^ (N - 1) * (T - P)) ≤
        D ^ (N - 1) * ((D ^ d - (D - num) ^ d) * (R - P)) := by
  have hpowN : num ^ (N - 1) ≤ D ^ (N - 1) := pow_le_pow_base num D (N - 1) hnumLe
  have hpowD : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  have hDB : nPlayerDBPayoff T P num D N = D ^ (N - 1) * P + num ^ (N - 1) * (T - P) := by
    unfold nPlayerDBPayoff
    have h1 : num ^ (N - 1) * T = num ^ (N - 1) * P + num ^ (N - 1) * (T - P) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have h2 : num ^ (N - 1) * P + (D ^ (N - 1) - num ^ (N - 1)) * P = D ^ (N - 1) * P := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hpowN]
    omega
  have hSelf : selfPayoffD R P num D d = D ^ d * P + (D ^ d - (D - num) ^ d) * (R - P) := by
    unfold selfPayoffD
    have h1 : (D ^ d - (D - num) ^ d) * R =
        (D ^ d - (D - num) ^ d) * P + (D ^ d - (D - num) ^ d) * (R - P) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have h2 : (D ^ d - (D - num) ^ d) * P + (D - num) ^ d * P = D ^ d * P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpowD]
    omega
  rw [hDB, hSelf, Nat.mul_add, Nat.mul_add]
  have hcommon : D ^ d * (D ^ (N - 1) * P) = D ^ (N - 1) * (D ^ d * P) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (D ^ d) (D ^ (N - 1))]
  rw [hcommon]
  exact Nat.add_le_add_iff_left

/-- **Theorem 7 (N-Player Infinite-Depth Ceiling Still Fails at Every Finite Depth `d >= 1`):**
    Even for `N >= 2` players, whenever `ε^(N - 1) * (T - P) = (R - P)` (exact infinite-depth
    boundary), `DefectBot` STRICTLY beats finite-depth self-play at EVERY `d >= 1`. -/
theorem nplayer_ceiling_fails_finite_d (R T P num D d N : Nat)
    (hPR : P < R) (hRT : R < T) (hnumPos : num > 0) (hnumLt : num < D)
    (hceil : num ^ (N - 1) * (T - P) = D ^ (N - 1) * (R - P)) :
    D ^ (N - 1) * selfPayoffD R P num D d < D ^ d * nPlayerDBPayoff T P num D N := by
  have hiff := nplayer_general_d_db_resist_iff R T P num D d N hPR hRT (by omega)
  have hlt : D ^ (N - 1) * ((D ^ d - (D - num) ^ d) * (R - P)) <
      D ^ d * (num ^ (N - 1) * (T - P)) := by
    have hrPos : (D - num) ^ d > 0 := Nat.pow_pos (by omega)
    have hDpos : D ^ (N - 1) > 0 := Nat.pow_pos (by omega)
    have hstrict : (D ^ d - (D - num) ^ d) < D ^ d := by
      have hle := pow_sub_le_pow num D d
      omega
    have h1 : (D ^ d - (D - num) ^ d) * (R - P) < D ^ d * (R - P) :=
      Nat.mul_lt_mul_of_pos_right hstrict (by omega)
    have h2 : D ^ (N - 1) * ((D ^ d - (D - num) ^ d) * (R - P)) <
        D ^ (N - 1) * (D ^ d * (R - P)) :=
      Nat.mul_lt_mul_of_pos_left h1 hDpos
    have hrhs : D ^ d * (num ^ (N - 1) * (T - P)) = D ^ (N - 1) * (D ^ d * (R - P)) := by
      rw [hceil, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (D ^ d) (D ^ (N - 1))]
    omega
  exact Nat.lt_of_not_le (fun hle => by
    have hbad := hiff.mp hle
    omega)

/-- **Theorem 8 (N-Player Monotone Threshold Relaxation):**
    Adding another player (`N -> N + 1`) strictly reduces `DefectBot`'s exploitation probability
    `ε^N < ε^(N - 1)` for all `ε in (0, 1)`, strictly lowering `DefectBot`'s expected payoff
    against `ε-GFB`. -/
theorem nplayer_db_payoff_strictly_decreases (T P num D N : Nat)
    (hPT : P < T) (hnumPos : num > 0) (hnumLt : num < D) (hN : N ≥ 2) :
    nPlayerDBPayoff T P num D (N + 1) < D * nPlayerDBPayoff T P num D N := by
  have hpowN : num ^ (N - 1) ≤ D ^ (N - 1) := pow_le_pow_base num D (N - 1) (by omega)
  have hpowN1 : num ^ N ≤ D ^ N := pow_le_pow_base num D N (by omega)
  have hDB1 : nPlayerDBPayoff T P num D (N + 1) = D ^ N * P + num ^ N * (T - P) := by
    unfold nPlayerDBPayoff
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    have h1 : num ^ N * T = num ^ N * P + num ^ N * (T - P) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have h2 : num ^ N * P + (D ^ N - num ^ N) * P = D ^ N * P := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hpowN1]
    omega
  have hDB0 : nPlayerDBPayoff T P num D N = D ^ (N - 1) * P + num ^ (N - 1) * (T - P) := by
    unfold nPlayerDBPayoff
    have h1 : num ^ (N - 1) * T = num ^ (N - 1) * P + num ^ (N - 1) * (T - P) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have h2 : num ^ (N - 1) * P + (D ^ (N - 1) - num ^ (N - 1)) * P = D ^ (N - 1) * P := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hpowN]
    omega
  rw [hDB1, hDB0, Nat.mul_add]
  have hDpow : D ^ N = D * D ^ (N - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp [Nat.pow_succ, Nat.mul_comm]
  have hnumPow : num ^ N = num * num ^ (N - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp [Nat.pow_succ, Nat.mul_comm]
  have hterm1 : D ^ N * P = D * (D ^ (N - 1) * P) := by
    rw [hDpow, Nat.mul_assoc]
  have hnumPosPow : num ^ (N - 1) > 0 := Nat.pow_pos hnumPos
  have hlt1 : num * num ^ (N - 1) < D * num ^ (N - 1) :=
    Nat.mul_lt_mul_of_pos_right hnumLt hnumPosPow
  have hlt2 : num * num ^ (N - 1) * (T - P) < D * num ^ (N - 1) * (T - P) :=
    Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
  rw [hterm1, hnumPow]
  have hassoc : D * (num ^ (N - 1) * (T - P)) = D * num ^ (N - 1) * (T - P) :=
    (Nat.mul_assoc D (num ^ (N - 1)) (T - P)).symm
  omega

/-- **Concrete `N = 3` Witness (`0` Axioms via `decide`):**
    On standard PD `(3, 4, 1, 0)` at `ε = 3/4` (which FAILS for `N = 2` at every depth,
    since `3/4 > 2/3`), for `N = 3` players `ε^2 = 9/16 < 2/3` and `DefectBot`-resistance
    already holds at depth `d = 2` (`15/16 * 3 + 1/16 * 1 = 46/16 > 43/16 = 9/16 * 4 + 7/16 * 1`)! -/
theorem nplayer_concrete_n3_witness :
    (16 * nPlayerDBPayoff 4 1 3 4 3 ≤ 16 * selfPayoffD 3 1 3 4 2) ∧
    (4 * selfPayoffD 3 1 3 4 2 < 16 * nPlayerDBPayoff 4 1 3 4 2) := by
  decide

end OSPE.GasProbe
