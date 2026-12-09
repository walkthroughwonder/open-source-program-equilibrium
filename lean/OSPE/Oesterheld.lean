import OSPE.CoreIR
import OSPE.Soundness

namespace OSPE.Oesterheld

open OSPE.CoreIR

/-- Count how many of the first `n` bit-prefix seeds yield `some .C` for `eval G p q`. -/
def countCoopAux (G : Nat) (p q : Prog) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (match eval G p q (natTape n) with | some .C => 1 | _ => 0) + countCoopAux G p q n

/-- Exact numerator of `P(eval G p q = C)` over the `2^bits` uniform bitstrings. -/
def countCoop (G : Nat) (p q : Prog) (bits : Nat) : Nat :=
  countCoopAux G p q (2 ^ bits)

/-- Exact 2-player outcome tally `(cc, cd, dc, dd)` over the first `n` correlated seeds
    evaluating BOTH players `(eval G p q t, eval G q p t)`. -/
def countOutcomesAux (G : Nat) (p q : Prog) : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | n + 1 =>
    let (cc, cd, dc, dd) := countOutcomesAux G p q n
    let t := natTape n
    match playAction G p q t, playAction G q p t with
    | .C, .C => (cc + 1, cd, dc, dd)
    | .C, .D => (cc, cd + 1, dc, dd)
    | .D, .C => (cc, cd, dc + 1, dd)
    | .D, .D => (cc, cd, dc, dd + 1)

def countOutcomes (G : Nat) (p q : Prog) (totalBits : Nat) : Nat × Nat × Nat × Nat :=
  countOutcomesAux G p q (2 ^ totalBits)

/-- Exact binary-expansion identity: `tapeVal (natTape s) bits = s % 2^bits`. -/
theorem tapeVal_natTape (s bits : Nat) :
    tapeVal (natTape s) bits = s % (2 ^ bits) := by
  induction bits with
  | zero => simp [tapeVal]; omega
  | succ n ih =>
    simp only [tapeVal, ih, natTape, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
    have hdiv : s % (2 ^ n * 2) = s % 2 ^ n + 2 ^ n * ((s / 2 ^ n) % 2) := by
      have h1 : s = 2 ^ n * (s / 2 ^ n) + s % 2 ^ n := (Nat.div_add_mod s (2 ^ n)).symm
      have h2 : s / 2 ^ n = 2 * ((s / 2 ^ n) / 2) + (s / 2 ^ n) % 2 := (Nat.div_add_mod _ 2).symm
      have hpos : 2 ^ n > 0 := Nat.pow_pos (by omega)
      have hmodlt : s % 2 ^ n < 2 ^ n := Nat.mod_lt s hpos
      have hbitlt : (s / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hsumlt : s % 2 ^ n + 2 ^ n * ((s / 2 ^ n) % 2) < 2 ^ n * 2 := by
        cases hbit : (s / 2 ^ n) % 2 with
        | zero => omega
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; omega
      have hdecomp : s = (2 ^ n * 2) * ((s / 2 ^ n) / 2) + (s % 2 ^ n + 2 ^ n * ((s / 2 ^ n) % 2)) := by
        have hstep : 2 ^ n * (s / 2 ^ n) = 2 ^ n * (2 * ((s / 2 ^ n) / 2) + (s / 2 ^ n) % 2) :=
          congrArg (2 ^ n * ·) h2
        rw [Nat.mul_add, ← Nat.mul_assoc] at hstep
        omega
      have hm := congrArg (· % (2 ^ n * 2)) hdecomp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsumlt] at hm
      exact hm
    rw [hpow, hdiv]
    have hbit : (s / 2 ^ n) % 2 = 0 ∨ (s / 2 ^ n) % 2 = 1 := by omega
    cases hbit with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]

/-- Exact characterization of `epsilonGFB num bits subFuel` against `defectBot` on any tape. -/
theorem egfb_vs_defectbot_eval (num bits subFuel G : Nat)
    (hsf : subFuel ≥ 1) (hG : G ≥ subFuel + 4) (tape : Nat → Bool) :
    eval G (epsilonGFB num bits subFuel) defectBot tape =
      if tapeVal tape bits < num then some .C else some .D := by
  cases G with | zero => omega | succ r =>
  cases r with | zero => omega | succ r' =>
  cases r' with | zero => omega | succ r'' =>
  cases subFuel with | zero => omega | succ sf' =>
  have hmin : min (sf' + 1) r'' = sf' + 1 := Nat.min_eq_left (by omega)
  unfold eval epsilonGFB
  simp only [evalBody]
  split
  · simp [evalBody]
  · simp only [evalBody, hmin, defectBot]
    cases hdiff : r'' + 1 - (sf' + 1) with
    | zero => omega
    | succ m => simp [evalBody]

theorem countCoopAux_lt (num bits subFuel G m : Nat)
    (hsf : subFuel ≥ 1) (hG : G ≥ subFuel + 4) (hm : m ≤ 2 ^ bits) :
    countCoopAux G (epsilonGFB num bits subFuel) defectBot m = min m num := by
  induction m with
  | zero => simp [countCoopAux]
  | succ n ih =>
    simp only [countCoopAux, egfb_vs_defectbot_eval num bits subFuel G hsf hG,
               tapeVal_natTape, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm),
               ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm))]
    by_cases h : n < num
    · simp [h]; omega
    · simp [h]; omega

/-- **Exact Rational Probability Theorem for `ε-GFB` vs `DefectBot`:**
    Over all `2^bits` finite bit-prefix tapes, `epsilonGFB num bits subFuel` cooperates
    against `defectBot` on **exactly `num`** tapes (probability `ε = num / 2^bits`). -/
theorem egfb_vs_defectbot_exact_count (num bits subFuel G : Nat)
    (hnum : num ≤ 2 ^ bits) (hsf : subFuel ≥ 1) (hG : G ≥ subFuel + 4) :
    countCoop G (epsilonGFB num bits subFuel) defectBot bits = num := by
  unfold countCoop
  rw [countCoopAux_lt num bits subFuel G (2 ^ bits) hsf hG (Nat.le_refl _)]
  omega

/-! ### EXACT SYMMETRIC MULTI-DEPTH CORE IR EXECUTION & TIMEOUT-FALLBACK ATTACKS -/

/-- Whether at least one of the first `d` fresh `bits`-wide chunks of `tape` falls below `num`. -/
def groundsWithin (num bits : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | d + 1, tape =>
      decide (tapeVal tape bits < num) || groundsWithin num bits d (shiftTape tape bits)

/-- **Exact Symmetric Depth-`d` Execution Theorem:**
    With remaining-gas-capped `ifSim`, a SINGLE symmetric `E = epsilonGFB num bits sf`
    playing against ITSELF at match gas `G = 3 * d` (for any `d ≥ 1`, `sf ≥ 3 * (d - 1)`)
    terminates cleanly with ZERO timeouts and cooperates iff `groundsWithin num bits d tape`. -/
theorem egfb_symmetric_self_exact_depth_body (num bits sf matchGas d : Nat)
    (hd : d ≥ 1) (hsf : sf ≥ 3 * (d - 1)) (tape : Nat → Bool) :
    evalBody matchGas (epsilonGFB num bits sf) (epsilonGFB num bits sf)
      (epsilonGFB num bits sf) (3 * d) tape =
      if groundsWithin num bits d tape then some .C else some .D := by
  induction d generalizing tape with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case d = 1, rem = 3
      change evalBody matchGas (epsilonGFB num bits sf) (epsilonGFB num bits sf)
        (.ifCoin num bits (.ret .C) (.ifSim sf (.ret .C) (.ret .D) (.ret .D))) 3 tape = _
      simp only [evalBody, groundsWithin, Bool.or_false, decide_eq_true_eq]
      split
      · simp [evalBody]
      · simp [evalBody]
    | succ m =>
      -- Inductive step d = m + 2 ≥ 2, rem = 3*(m+2) = (3*(m+1) + 2) + 1
      have h3 : 3 * (m + 2) = 3 * (m + 1) + 3 := by omega
      have hmin : min sf (3 * (m + 1)) = 3 * (m + 1) := Nat.min_eq_right (by omega)
      change evalBody matchGas (epsilonGFB num bits sf) (epsilonGFB num bits sf)
        (.ifCoin num bits (.ret .C) (.ifSim sf (.ret .C) (.ret .D) (.ret .D))) (3 * (m + 2)) tape = _
      rw [h3]
      change evalBody matchGas (epsilonGFB num bits sf) (epsilonGFB num bits sf)
        (.ifCoin num bits (.ret .C) (.ifSim sf (.ret .C) (.ret .D) (.ret .D))) (3 * (m + 1) + 3) tape =
        if (decide (tapeVal tape bits < num) || groundsWithin num bits (m + 1) (shiftTape tape bits)) then some .C else some .D
      simp only [evalBody]
      split
      · rename_i hlt
        simp [evalBody, hlt]
      · rename_i hge
        have hsub : 3 * (m + 1) + 1 - 3 * (m + 1) = 1 := by omega
        simp only [evalBody, hmin, hsub]
        have hih := ih (by omega) (by omega) (shiftTape tape bits)
        rw [hih]
        cases hgr : groundsWithin num bits (m + 1) (shiftTape tape bits) with
        | true => simp [hge]
        | false => simp [hge]

theorem egfb_symmetric_self_exact_depth (num bits sf d : Nat)
    (hd : d ≥ 1) (hsf : sf ≥ 3 * (d - 1)) (tape : Nat → Bool) :
    eval (3 * d) (epsilonGFB num bits sf) (epsilonGFB num bits sf) tape =
      if groundsWithin num bits d tape then some .C else some .D :=
  egfb_symmetric_self_exact_depth_body num bits sf (3 * d) d hd hsf tape

/-- **`CoopBot` vs `ε-GFB` Always Yields `(C, C)` (1-Ply Halt):**
    For any finite depth `d ≥ 2` (`G = 3 * d`, `sf ≥ 1`), `CoopBot` halts in 1 ply inside
    simulation and elicits `(C, C)` on EVERY tape—strictly earning payoff `R > U_self(d)`! -/
theorem egfb_vs_coopbot_always_coop (num bits sf d : Nat)
    (hd : d ≥ 2) (hsf : sf ≥ 1) (tape : Nat → Bool) :
    eval (3 * d) (epsilonGFB num bits sf) coopBot tape = some .C ∧
    eval (3 * d) coopBot (epsilonGFB num bits sf) tape = some .C := by
  have hG : 3 * d ≥ 6 := by omega
  cases h3d : 3 * d with | zero => omega | succ r =>
  cases r with | zero => omega | succ r' =>
  cases r' with | zero => omega | succ r'' =>
  have hminPos : min sf r'' ≥ 1 := by
    cases Nat.le_total sf r'' with
    | inl h => rw [Nat.min_eq_left h]; omega
    | inr h => rw [Nat.min_eq_right h]; omega
  constructor
  · change evalBody (r'' + 3) (epsilonGFB num bits sf) coopBot
      (.ifCoin num bits (.ret .C) (.ifSim sf (.ret .C) (.ret .D) (.ret .D))) (r'' + 3) tape = some .C
    simp only [evalBody]
    split
    · simp [evalBody]
    · simp only [evalBody]
      cases hm : min sf r'' with
      | zero => omega
      | succ k =>
        simp only [coopBot, evalBody]
        cases hrem : r'' + 1 - (k + 1) with
        | zero => omega
        | succ m => simp [evalBody]
  · simp [eval, coopBot, evalBody]

/-- **Timeout-Fallback-`C` Exploitation Theorem:**
    Switching `ε-GFB`'s timeout fallback from `D` to `C` (`epsilonGFB_toC`) is exploited
    with probability **1** on EVERY tape to `(C, D)` (earning `T > R`) by `delayDefect sf = burn (sf + 1) (ret .D)`. -/
theorem egfb_toC_exploited_by_delayDefect (num bits sf G : Nat)
    (hG : G ≥ sf + 4) (tape : Nat → Bool) :
    eval G (epsilonGFB_toC num bits sf) (delayDefect sf) tape = some .C ∧
    eval G (delayDefect sf) (epsilonGFB_toC num bits sf) tape = some .D := by
  cases G with | zero => omega | succ r =>
  cases r with | zero => omega | succ r' =>
  cases r' with | zero => omega | succ r'' =>
  have hmin : min sf r'' = sf := Nat.min_eq_left (by omega)
  have hinnerNone : evalBody (r'' + 3) (delayDefect sf) (epsilonGFB_toC num bits sf)
      (delayDefect sf) sf (shiftTape tape bits) = none := by
    cases sf with
    | zero => simp [evalBody]
    | succ k =>
      have hnot : ¬ (k + 2 ≤ k) := by omega
      simp [delayDefect, evalBody, hnot]
  constructor
  · change evalBody (r'' + 3) (epsilonGFB_toC num bits sf) (delayDefect sf)
      (.ifCoin num bits (.ret .C) (.ifSim sf (.ret .C) (.ret .D) (.ret .C))) (r'' + 3) tape = some .C
    simp only [evalBody]
    split
    · simp [evalBody]
    · simp only [evalBody, hmin, hinnerNone]
      cases hrem : r'' + 1 - sf with
      | zero => omega
      | succ m => simp [evalBody]
  · change evalBody (r'' + 3) (delayDefect sf) (epsilonGFB_toC num bits sf)
      (.burn (sf + 1) (.ret .D)) (r'' + 3) tape = some .D
    have hle : sf + 1 ≤ r'' + 2 := by omega
    simp only [evalBody, hle, ↓reduceIte]
    cases hrem : r'' + 2 - (sf + 1) with
    | zero => omega
    | succ m => simp [evalBody]

/-! ### EXACT PAYOFF FORMULAS: CORRELATED/ADDITIVE VS. GENERAL INDEPENDENT TAPES -/

/-- Correlated-tape (and exact additive-PD `S + T = R + P`) expected self-play payoff
    of `(ε-GFB_d, ε-GFB_d)` at finite depth `d`, scaled by `D^d`:
    `U_self(d) = (D^d - (D - num)^d) * R + (D - num)^d * P`. -/
def selfPayoffD (R P num D d : Nat) : Nat :=
  (D ^ d - (D - num) ^ d) * R + (D - num) ^ d * P

/-- General independent-tape expected self-play payoff of `(ε-GFB_d, ε-GFB_d)` at depth `d`,
    scaled by `D^(2*d)`:
    `U_indep(d) = q_d^2 * R + q_d * (1 - q_d) * (S + T) + (1 - q_d)^2 * P`. -/
def selfPayoffIndepD (R T P S num D d : Nat) : Nat :=
  let q := D ^ d - (D - num) ^ d
  let r := (D - num) ^ d
  q * q * R + q * r * (S + T) + r * r * P

/-- Exact `DefectBot` payoff against `ε-GFB` at depth `d`, scaled by `D^d`:
    `U_DB(d) = D^(d - 1) * (num * T + (D - num) * P)`. -/
def dbPayoffD (T P num D d : Nat) : Nat :=
  D ^ (d - 1) * (num * T + (D - num) * P)

/-- Expected payoff of a 1-ply mixed strategy cooperating with probability `p = a / B`
    against `ε-GFB` (`ε = num / D`), scaled by `D * B^2`. -/
def mixedPayoffAgainstEGFB (R T P S num D a B : Nat) : Nat :=
  num * B * (a * R + (B - a) * T) +
  (D - num) * (a * a * R + a * (B - a) * (S + T) + (B - a) * (B - a) * P)

theorem pow_sub_le_pow (num D d : Nat) : (D - num) ^ d ≤ D ^ d :=
  Nat.pow_le_pow_left (Nat.sub_le D num) d

/-- **Exact Independent-Tape vs. Correlated/Additive Payoff Gap Identity:**
    For any PD with `S + T ≥ R + P`,
    `U_indep(d) = D^d * U_corr(d) + q_d * (D - num)^d * ((S + T) - (R + P))`,
    and symmetrically when `S + T ≤ R + P`. In particular, whenever `S + T = R + P`
    (additive PD, e.g., standard `(3, 4, 1, 0)`), independent and correlated tapes yield
    the **exact same** expected self-play payoff! -/
theorem oesterheld_indep_vs_additive_gap (R T P S num D d : Nat) (_hnum : num ≤ D) :
    (S + T ≥ R + P →
      selfPayoffIndepD R T P S num D d =
        D ^ d * selfPayoffD R P num D d +
          (D ^ d - (D - num) ^ d) * (D - num) ^ d * ((S + T) - (R + P))) ∧
    (S + T ≤ R + P →
      selfPayoffIndepD R T P S num D d +
          (D ^ d - (D - num) ^ d) * (D - num) ^ d * ((R + P) - (S + T)) =
        D ^ d * selfPayoffD R P num D d) := by
  have hqd : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  let q := D ^ d - (D - num) ^ d
  let r := (D - num) ^ d
  have hsum : q + r = D ^ d := Nat.sub_add_cancel hqd
  have hcorr : D ^ d * selfPayoffD R P num D d = q * q * R + q * r * (R + P) + r * r * P := by
    change D ^ d * (q * R + r * P) = _
    rw [← hsum, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add (q * r)]
    have h1 : q * (q * R) = q * q * R := (Nat.mul_assoc q q R).symm
    have h2 : q * (r * P) = q * r * P := (Nat.mul_assoc q r P).symm
    have h3 : r * (q * R) = q * r * R := by rw [← Nat.mul_assoc, Nat.mul_comm r q]
    have h4 : r * (r * P) = r * r * P := (Nat.mul_assoc r r P).symm
    omega
  constructor
  · intro hge
    change q * q * R + q * r * (S + T) + r * r * P =
      D ^ d * selfPayoffD R P num D d + q * r * ((S + T) - (R + P))
    rw [hcorr]
    have hst : q * r * (S + T) = q * r * (R + P) + q * r * ((S + T) - (R + P)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hge]
    omega
  · intro hle
    change q * q * R + q * r * (S + T) + r * r * P + q * r * ((R + P) - (S + T)) =
      D ^ d * selfPayoffD R P num D d
    rw [hcorr]
    have hrp : q * r * (R + P) = q * r * (S + T) + q * r * ((R + P) - (S + T)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    omega

theorem oesterheld_indep_eq_corr_of_additive (R T P S num D d : Nat)
    (hnum : num ≤ D) (hadd : S + T = R + P) :
    selfPayoffIndepD R T P S num D d = D ^ d * selfPayoffD R P num D d := by
  have h := (oesterheld_indep_vs_additive_gap R T P S num D d hnum).1 (by omega)
  simp [hadd] at h
  exact h

/-! ### FINITE-DEPTH TIMEOUT-FALLBACK IMPOSSIBILITY DICHOTOMY -/

/-- **THEOREM C0 (Finite-Depth Timeout-Fallback Impossibility Dichotomy):**
    For EVERY standard PD (`R > P`, `T > R`, `2 * R ≥ T + S`), EVERY `ε = num / D ∈ (0, 1)`,
    and EVERY finite simulation depth `d ≥ 1`:
    1. With timeout fallback `D`, `(ε-GFB_d, ε-GFB_d)` is **NEVER** an exact Nash equilibrium:
       - At `d = 1`, `DefectBot` strictly earns more (`selfPayoffD < dbPayoffD`).
       - At every `d ≥ 1`, `CoopBot` (which halts in 1 ply and earns `R` on every tape for `d ≥ 2`
         by `egfb_vs_coopbot_always_coop`) strictly earns more than `ε-GFB_d` under BOTH
         correlated/additive payoffs (`selfPayoffD < D^d * R`) AND general independent-tape
         payoffs (`selfPayoffIndepD < D^(2*d) * R`).
    2. With timeout fallback `C` (`epsilonGFB_toC`), `delayDefect sf = burn (sf + 1) (ret .D)`
       exploits it to `(C, D)` with probability 1 on every tape (earning `T > R`). -/
theorem oesterheld_finite_depth_impossibility_dichotomy (R T P S num D d : Nat)
    (_hd : d ≥ 1) (hPR : P < R) (hRT : R < T) (h2R : S + T ≤ 2 * R)
    (hnumPos : num > 0) (hnumLt : num < D) :
    (selfPayoffD R P num D 1 < dbPayoffD T P num D 1) ∧
    (selfPayoffD R P num D d < D ^ d * R) ∧
    (selfPayoffIndepD R T P S num D d < D ^ (2 * d) * R) := by
  have hqd : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  have hrPos : (D - num) ^ d > 0 := Nat.pow_pos (by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- d = 1: DefectBot strictly beats E_1
    unfold selfPayoffD dbPayoffD
    simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    have hsub : D - (D - num) = num := by omega
    rw [hsub]
    have : num * R < num * T := Nat.mul_lt_mul_of_pos_left hRT hnumPos
    omega
  · -- Correlated / additive PD: U_self(d) < R strictly
    unfold selfPayoffD
    have h1 : (D - num) ^ d * P < (D - num) ^ d * R := Nat.mul_lt_mul_of_pos_left hPR hrPos
    have h2 : (D ^ d - (D - num) ^ d) * R + (D - num) ^ d * R = D ^ d * R := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqd]
    omega
  · -- General independent tapes: U_indep(d) < R strictly (for any PD with 2R ≥ T + S, R > P)
    let q := D ^ d - (D - num) ^ d
    let r := (D - num) ^ d
    change q * q * R + q * r * (S + T) + r * r * P < D ^ (2 * d) * R
    have hD2 : D ^ (2 * d) = D ^ d * D ^ d := by
      rw [Nat.two_mul, Nat.pow_add]
    have hsum : q + r = D ^ d := Nat.sub_add_cancel hqd
    have hsq : D ^ (2 * d) = q * q + 2 * (q * r) + r * r := by
      rw [hD2, ← hsum, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : r * q = q * r := Nat.mul_comm r q
      omega
    have hst : q * r * (S + T) ≤ q * r * (2 * R) := Nat.mul_le_mul_left (q * r) h2R
    have hqr2 : q * r * (2 * R) = 2 * (q * r) * R := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q * r) 2]
    have hrrPos : r * r > 0 := Nat.mul_pos hrPos hrPos
    have hrr : r * r * P < r * r * R := Nat.mul_lt_mul_of_pos_left hPR hrrPos
    rw [hsq, Nat.add_mul, Nat.add_mul]
    omega

/-! ### FULL INFINITE-DEPTH OESTERHELD (2019) RANDOMIZED-DEVIATION BOUND & AXELROD COUNTEREXAMPLE -/

/-- Exact DefectBot infinite-depth boundary (`p = 0`): `ε ≤ (R - P) / (T - P)`. -/
theorem oesterheld_nash_exact_boundary (T R P num D : Nat)
    (hP : P ≤ R) (hT : P ≤ T) (hnum : num ≤ D) :
    num * T + (D - num) * P ≤ D * R ↔ num * (T - P) ≤ D * (R - P) := by
  have h1 : num * (T - P) = num * T - num * P := Nat.mul_sub num T P
  have h2 : D * (R - P) = D * R - D * P := Nat.mul_sub D R P
  have h3 : (D - num) * P = D * P - num * P := Nat.sub_mul D num P
  have h4 : num * P ≤ num * T := Nat.mul_le_mul_left num hT
  have h5 : num * P ≤ D * P := Nat.mul_le_mul_right P hnum
  have h6 : D * P ≤ D * R := Nat.mul_le_mul_left D hP
  omega

/-- Exact identity relating Oesterheld's two thresholds `(R-P)/(T-P)` and `(2R-T-S)/(R-S)`
    via the non-additivity factor `(T - R) * ((S + T) - (R + P))`. -/
theorem oesterheld_threshold_gap_identity (R T P S : Nat)
    (hSP : S ≤ P) (hPR : P ≤ R) (hRT : R ≤ T) (h2R : S + T ≤ 2 * R) :
    (S + T ≥ R + P →
      (R - P) * (R - S) = (2 * R - T - S) * (T - P) + (T - R) * ((S + T) - (R + P))) ∧
    (S + T ≤ R + P →
      (R - P) * (R - S) + (T - R) * ((R + P) - (S + T)) = (2 * R - T - S) * (T - P)) := by
  -- Use Int arithmetic via omega-friendly natural expansion
  have h_core : (R - P) * (R - S) + (T - R) * (R + P) = (2 * R - T - S) * (T - P) + (T - R) * (S + T) := by
    have h1 : (R - P) * (R - S) + R * S + P * R = R * R + P * S := by
      have ha : (R - P) * (R - S) = (R - P) * R - (R - P) * S := Nat.mul_sub _ R S
      have hb : (R - P) * R = R * R - P * R := Nat.sub_mul R P R
      have hc : (R - P) * S = R * S - P * S := Nat.sub_mul R P S
      have hd : P * R ≤ R * R := Nat.mul_le_mul_right R hPR
      have he : P * S ≤ R * S := Nat.mul_le_mul_right S hPR
      have hf : (R - P) * S ≤ (R - P) * R := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : (2 * R - T - S) * (T - P) + (2 * R - T - S) * P + (T + S) * T = 2 * R * T := by
      have ha : (2 * R - T - S) * (T - P) = (2 * R - T - S) * T - (2 * R - T - S) * P := Nat.mul_sub _ T P
      have hb : (2 * R - T - S) * P ≤ (2 * R - T - S) * T := Nat.mul_le_mul_left _ (by omega)
      have hc : (2 * R - T - S) + (T + S) = 2 * R := by omega
      have hd : (2 * R - T - S) * T + (T + S) * T = 2 * R * T := by rw [← Nat.add_mul, hc]
      omega
    have h2' : (2 * R - T - S) * P + (T + S) * P = 2 * R * P := by
      have hc : (2 * R - T - S) + (T + S) = 2 * R := by omega
      rw [← Nat.add_mul, hc]
    have h3 : (T - R) * (R + P) + R * (R + P) = T * (R + P) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hRT]
    have h4 : (T - R) * (S + T) + R * (S + T) = T * (S + T) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hRT]
    have h5 : (T + S) * T = T * T + S * T := Nat.add_mul T S T
    have h6 : (T + S) * P = T * P + S * P := Nat.add_mul T S P
    have h7 : T * (R + P) = T * R + T * P := Nat.mul_add T R P
    have h8 : R * (R + P) = R * R + R * P := Nat.mul_add R R P
    have h9 : T * (S + T) = T * S + T * T := Nat.mul_add T S T
    have h10 : R * (S + T) = R * S + R * T := Nat.mul_add R S T
    have h11 : 2 * R * T = R * T + R * T := by rw [Nat.two_mul, Nat.add_mul]
    have h12 : 2 * R * P = R * P + R * P := by rw [Nat.two_mul, Nat.add_mul]
    have hc1 : P * R = R * P := Nat.mul_comm P R
    have hc2 : T * R = R * T := Nat.mul_comm T R
    have hc3 : S * T = T * S := Nat.mul_comm S T
    have hc4 : S * P = P * S := Nat.mul_comm S P
    omega
  constructor
  · intro hge
    have hsub : (T - R) * ((S + T) - (R + P)) = (T - R) * (S + T) - (T - R) * (R + P) := Nat.mul_sub _ _ _
    have hle : (T - R) * (R + P) ≤ (T - R) * (S + T) := Nat.mul_le_mul_left _ hge
    omega
  · intro hle
    have hsub : (T - R) * ((R + P) - (S + T)) = (T - R) * (R + P) - (T - R) * (S + T) := Nat.mul_sub _ _ _
    have hle' : (T - R) * (S + T) ≤ (T - R) * (R + P) := Nat.mul_le_mul_left _ hle
    omega

/-- Key algebraic factorization of `D * B^2 * R - mixedPayoffAgainstEGFB R T P S num D a B`:
    `mixedPayoffAgainstEGFB + (B - a) * (D - num) * (a*(2R - T - S) + (B - a)*(R - P))
       = D * B^2 * R + (B - a) * num * B * (T - R)`. -/
theorem mixedPayoff_factor_identity (R T P S num D a B : Nat)
    (hPR : P ≤ R) (hRT : R ≤ T) (h2R : S + T ≤ 2 * R) (hnum : num ≤ D) (ha : a ≤ B) :
    mixedPayoffAgainstEGFB R T P S num D a B +
      (B - a) * ((D - num) * (a * (2 * R - T - S) + (B - a) * (R - P))) =
    D * B * B * R + (B - a) * (num * B * (T - R)) := by
  unfold mixedPayoffAgainstEGFB
  have hB : a + (B - a) = B := Nat.add_sub_cancel' ha
  have hD : num + (D - num) = D := Nat.add_sub_cancel' hnum
  -- Split D * B * B * R into num * B * (B * R) + (D - num) * (B * B * R)
  have hDBR : D * B * B * R = num * B * (B * R) + (D - num) * (B * B * R) := by
    calc D * B * B * R
        = D * (B * B * R) := by rw [Nat.mul_assoc D B B, Nat.mul_assoc D (B * B) R]
      _ = (num + (D - num)) * (B * B * R) := by rw [hD]
      _ = num * (B * B * R) + (D - num) * (B * B * R) := Nat.add_mul _ _ _
      _ = num * B * (B * R) + (D - num) * (B * B * R) := by
            rw [Nat.mul_assoc B B R, ← Nat.mul_assoc num B (B * R)]
  -- Part 1 (ε coefficient): num * B * (a*R + (B-a)*T) = num * B * (B*R) + (B-a) * (num * B * (T - R))
  have hPart1 : num * B * (a * R + (B - a) * T) =
      num * B * (B * R) + (B - a) * (num * B * (T - R)) := by
    have hinner : a * R + (B - a) * T = B * R + (B - a) * (T - R) := by
      have h1 : (B - a) * T = (B - a) * R + (B - a) * (T - R) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hRT]
      have h2 : a * R + (B - a) * R = B * R := by rw [← Nat.add_mul, hB]
      omega
    rw [hinner, Nat.mul_add]
    congr 1
    rw [Nat.mul_left_comm (num * B) (B - a) (T - R)]
  -- Part 2 (1-ε coefficient):
  -- (a^2 R + a(B-a)(S+T) + (B-a)^2 P) + (B-a)*(a*(2R-T-S) + (B-a)*(R-P)) = B^2 * R
  have hPart2_inner : (a * a * R + a * (B - a) * (S + T) + (B - a) * (B - a) * P) +
      (B - a) * (a * (2 * R - T - S) + (B - a) * (R - P)) = B * B * R := by
    have h2r : a * (B - a) * (S + T) + a * (B - a) * (2 * R - T - S) = a * (B - a) * (2 * R) := by
      rw [← Nat.mul_add]
      have : S + T + (2 * R - T - S) = 2 * R := by omega
      rw [this]
    have hrp : (B - a) * (B - a) * P + (B - a) * (B - a) * (R - P) = (B - a) * (B - a) * R := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hPR]
    have hmul : (B - a) * (a * (2 * R - T - S) + (B - a) * (R - P)) =
        a * (B - a) * (2 * R - T - S) + (B - a) * (B - a) * (R - P) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (B - a) a]
    have hBsq : B * B = a * a + 2 * (a * (B - a)) + (B - a) * (B - a) := by
      calc B * B = (a + (B - a)) * (a + (B - a)) := by rw [hB]
        _ = a * a + a * (B - a) + ((B - a) * a + (B - a) * (B - a)) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = a * a + 2 * (a * (B - a)) + (B - a) * (B - a) := by
            have : (B - a) * a = a * (B - a) := Nat.mul_comm _ _
            omega
    have h2eq : a * (B - a) * (2 * R) = 2 * (a * (B - a)) * R := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a * (B - a)) 2]
    rw [hmul, hBsq, Nat.add_mul, Nat.add_mul]
    omega
  have hPart2 : (D - num) * (a * a * R + a * (B - a) * (S + T) + (B - a) * (B - a) * P) +
      (B - a) * ((D - num) * (a * (2 * R - T - S) + (B - a) * (R - P))) =
      (D - num) * (B * B * R) := by
    have hcomm : (B - a) * ((D - num) * (a * (2 * R - T - S) + (B - a) * (R - P))) =
        (D - num) * ((B - a) * (a * (2 * R - T - S) + (B - a) * (R - P))) :=
      Nat.mul_left_comm _ _ _
    rw [hcomm, ← Nat.mul_add, hPart2_inner]
  rw [hDBR, hPart1]
  omega

/-- **THEOREM C2 (Full Infinite-Depth Oesterheld 2019 Randomized-Deviation Equilibrium Bound):**
    For ALL PD payoffs (`S ≤ P < R < T`, `S + T ≤ 2 * R`) and ALL `ε = num / D ∈ (0, 1)`,
    every 1-ply mixed strategy `p = a / B ∈ [0, 1]` earns at most `R` against `ε-GFB` IF AND ONLY IF
    `ε ≤ min((R - P)/(T - P), (2R - T - S)/(R - S))`. -/
theorem oesterheld_randomized_deviation_iff (R T P S num D : Nat)
    (hSP : S ≤ P) (hPR : P < R) (hRT : R < T) (h2R : S + T ≤ 2 * R)
    (hnumPos : num > 0) (hnumLt : num < D) :
    (∀ B a, B > 0 → a ≤ B → mixedPayoffAgainstEGFB R T P S num D a B ≤ D * B * B * R) ↔
      (num * (T - P) ≤ D * (R - P) ∧ num * (R - S) ≤ D * (2 * R - T - S)) := by
  constructor
  · intro hAll
    constructor
    · -- Plug in p = 0 (B = 1, a = 0, DefectBot)
      have h0 := hAll 1 0 (by omega) (by omega)
      unfold mixedPayoffAgainstEGFB at h0
      simp only [Nat.mul_one, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero] at h0
      exact (oesterheld_nash_exact_boundary T R P num D (by omega) (by omega) (by omega)).mp h0
    · -- Plug in p = (B - 1)/B for large B to isolate the p → 1⁻ endpoint
      by_cases hle : num * (R - S) ≤ D * (2 * R - T - S)
      · exact hle
      · exfalso
        have hgt : num * (R - S) ≥ D * (2 * R - T - S) + 1 := by omega
        let B := D * (2 * R + S + T) + 2
        have hBpos : B > 0 := by omega
        have h1 := hAll B (B - 1) hBpos (by omega)
        have hfac := mixedPayoff_factor_identity R T P S num D (B - 1) B (by omega) (by omega) h2R (by omega) (by omega)
        have hBa : B - (B - 1) = 1 := by omega
        rw [hBa, Nat.one_mul, Nat.one_mul, Nat.one_mul] at hfac
        have hineq : (D - num) * ((B - 1) * (2 * R - T - S) + (R - P)) ≥ num * B * (T - R) := by omega
        have hlin : num * (T - R) + num * (2 * R - T - S) = num * (R - S) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmulB : num * B * (T - R) + num * B * (2 * R - T - S) = B * (num * (R - S)) := by
          calc num * B * (T - R) + num * B * (2 * R - T - S)
              = B * (num * (T - R)) + B * (num * (2 * R - T - S)) := by
                  rw [Nat.mul_comm num B, Nat.mul_assoc, Nat.mul_assoc]
            _ = B * (num * (T - R) + num * (2 * R - T - S)) := (Nat.mul_add _ _ _).symm
            _ = B * (num * (R - S)) := by rw [hlin]
        have hDexp : (D - num) * (B * (2 * R - T - S)) + num * B * (2 * R - T - S) = B * (D * (2 * R - T - S)) := by
          calc (D - num) * (B * (2 * R - T - S)) + num * B * (2 * R - T - S)
              = (D - num) * (B * (2 * R - T - S)) + num * (B * (2 * R - T - S)) := by
                  rw [Nat.mul_assoc num B (2 * R - T - S)]
            _ = ((D - num) + num) * (B * (2 * R - T - S)) := (Nat.add_mul (D - num) num _).symm
            _ = D * (B * (2 * R - T - S)) := by rw [Nat.sub_add_cancel (by omega)]
            _ = B * (D * (2 * R - T - S)) := Nat.mul_left_comm D B (2 * R - T - S)
        have hB1 : (B - 1) * (2 * R - T - S) ≤ B * (2 * R - T - S) := Nat.mul_le_mul_right _ (by omega)
        have hDge : (D - num) * (B * (2 * R - T - S)) + (D - num) * (R - P) ≥ num * B * (T - R) := by
          have := Nat.mul_le_mul_left (D - num) hB1
          rw [Nat.mul_add] at hineq
          omega
        have hgapB : B * (num * (R - S)) ≥ B * (D * (2 * R - T - S)) + B := by
          have := Nat.mul_le_mul_left B hgt
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        have hRPsmall : (D - num) * (R - P) < B := by
          have h1' : (D - num) * (R - P) ≤ D * (2 * R + S + T) := Nat.mul_le_mul (by omega) (by omega)
          omega
        omega
  · rintro ⟨h0, h1⟩ B a hBpos ha
    have hfac := mixedPayoff_factor_identity R T P S num D a B (by omega) (by omega) h2R (by omega) ha
    -- Need (D - num) * (a*(2R - T - S) + (B - a)*(R - P)) ≥ num * B * (T - R)
    -- Rewrite via endpoint inequalities:
    --   (D - num) * (R - P) ≥ num * (T - R)   [from h0]
    --   (D - num) * (2R - T - S) ≥ num * (T - R) [from h1]
    have he0 : (D - num) * (R - P) ≥ num * (T - R) := by
      have hsub1 : (D - num) * (R - P) + num * (R - P) = D * (R - P) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hsub2 : num * (T - R) + num * (R - P) = num * (T - P) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have he1 : (D - num) * (2 * R - T - S) ≥ num * (T - R) := by
      have hsub1 : (D - num) * (2 * R - T - S) + num * (2 * R - T - S) = D * (2 * R - T - S) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hsub2 : num * (T - R) + num * (2 * R - T - S) = num * (R - S) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hcomb : (D - num) * (a * (2 * R - T - S) + (B - a) * (R - P)) ≥ num * B * (T - R) := by
      have hm1 := Nat.mul_le_mul_left a he1
      have hm0 := Nat.mul_le_mul_left (B - a) he0
      have hL : (D - num) * (a * (2 * R - T - S) + (B - a) * (R - P)) =
          a * ((D - num) * (2 * R - T - S)) + (B - a) * ((D - num) * (R - P)) := by
        rw [Nat.mul_add, Nat.mul_left_comm (D - num) a, Nat.mul_left_comm (D - num) (B - a)]
      have hR : a * (num * (T - R)) + (B - a) * (num * (T - R)) = num * B * (T - R) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' ha, ← Nat.mul_assoc, Nat.mul_comm B num]
      omega
    have hcombBa := Nat.mul_le_mul_left (B - a) hcomb
    omega

/-- **Concrete Axelrod PD `(R=3, T=5, P=1, S=0)` Counterexample (0 Axioms via `decide`):**
    At `ε = 1/2 = (R-P)/(T-P)`, pure `DefectBot` ties (`3 = 3`), yet a `50/50` randomizer (`p = 1/2`)
    strictly earns `25/8 = 3.125 > 3 = 24/8`, demonstrating necessity of the second bound
    `ε ≤ (2R - T - S)/(R - S) = 1/3` on non-additive PD! -/
theorem oesterheld_axelrod_counterexample :
    (dbPayoffD 5 1 1 2 1 = 2 * 3) ∧
    (mixedPayoffAgainstEGFB 3 5 1 0 1 2 1 2 = 25) ∧
    (mixedPayoffAgainstEGFB 3 5 1 0 1 2 1 2 > 2 * 2 * 2 * 3) := by
  decide

/-! ### GENERAL-`d` DEFECTBOT-RESISTANCE & EXACT `η(d, ε)`-NASH THEOREMS -/

/-- **THEOREM D1 (General-`d` Exact Finite-Depth DefectBot-Resistance Characterization):**
    For ALL finite depths `d ≥ 1`, ALL PD payoffs `T ≥ P`, `R ≥ P`, and ALL `0 ≤ num ≤ D`,
    under correlated tapes (or additive PD `S + T = R + P`), `(ε-GFB_d, ε-GFB_d)` resists
    pure `DefectBot` IF AND ONLY IF
    `(D^d - (D - num)^d) * (R - P) ≥ D^(d - 1) * num * (T - P)`,
    i.e., `(1 - (1 - ε)^d) * (R - P) ≥ ε * (T - P)`. -/
theorem oesterheld_general_d_db_resist_iff (T R P num D d : Nat)
    (hd : d ≥ 1) (hP : P ≤ R) (hT : P ≤ T) (hnum : num ≤ D) :
    selfPayoffD R P num D d ≥ dbPayoffD T P num D d ↔
      (D ^ d - (D - num) ^ d) * (R - P) ≥ D ^ (d - 1) * num * (T - P) := by
  unfold selfPayoffD dbPayoffD
  have hqd : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  have hDd : D ^ d = D ^ (d - 1) * D := by
    cases d with | zero => omega | succ k => simp [Nat.pow_succ]
  have hlhs : (D ^ d - (D - num) ^ d) * R + (D - num) ^ d * P =
      (D ^ d - (D - num) ^ d) * (R - P) + D ^ d * P := by
    have h1 : (D ^ d - (D - num) ^ d) * (R - P) =
        (D ^ d - (D - num) ^ d) * R - (D ^ d - (D - num) ^ d) * P := Nat.mul_sub _ R P
    have h2 : (D ^ d - (D - num) ^ d) * P = D ^ d * P - (D - num) ^ d * P := Nat.sub_mul _ _ P
    have h3 : (D ^ d - (D - num) ^ d) * P ≤ (D ^ d - (D - num) ^ d) * R := Nat.mul_le_mul_left _ hP
    have h4 : (D - num) ^ d * P ≤ D ^ d * P := Nat.mul_le_mul_right P hqd
    omega
  have hrhs : D ^ (d - 1) * (num * T + (D - num) * P) =
      D ^ (d - 1) * num * (T - P) + D ^ d * P := by
    have hinner : num * T + (D - num) * P = num * (T - P) + D * P := by
      have h1 : num * (T - P) = num * T - num * P := Nat.mul_sub num T P
      have h2 : (D - num) * P = D * P - num * P := Nat.sub_mul D num P
      have h3 : num * P ≤ num * T := Nat.mul_le_mul_left num hT
      have h4 : num * P ≤ D * P := Nat.mul_le_mul_right P hnum
      omega
    rw [hinner, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← hDd]
  rw [hlhs, hrhs]
  omega

/-- **THEOREM D2 (Strict Monotonicity of Finite-Depth DefectBot-Resistance in `d`):** -/
theorem oesterheld_general_d_db_resist_monotone (T R P num D d : Nat)
    (hd : d ≥ 1) (hPR : P < R) (hPT : P ≤ T) (hnumPos : num > 0) (hnumLt : num < D) :
    selfPayoffD R P num D d ≥ dbPayoffD T P num D d →
    selfPayoffD R P num D (d + 1) > dbPayoffD T P num D (d + 1) := by
  intro h
  have h1 := (oesterheld_general_d_db_resist_iff T R P num D d hd (by omega) hPT (by omega)).mp h
  have hqPos : D - num > 0 := by omega
  have hqdPos : (D - num) ^ d > 0 := Nat.pow_pos hqPos
  have hqdLt : (D - num) ^ (d + 1) < D * (D - num) ^ d := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hqdPos
  have hDsucc : D ^ (d + 1) = D * D ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have hqdLe : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  have hdiffGt : D ^ (d + 1) - (D - num) ^ (d + 1) > D * (D ^ d - (D - num) ^ d) := by
    rw [hDsucc, Nat.mul_sub]
    have hmulLe : D * (D - num) ^ d ≤ D * D ^ d := Nat.mul_le_mul_left D hqdLe
    omega
  have hRPpos : R - P > 0 := by omega
  have hlhsGt : (D ^ (d + 1) - (D - num) ^ (d + 1)) * (R - P) >
      D * ((D ^ d - (D - num) ^ d) * (R - P)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hdiffGt hRPpos
  have hrhsEq : D ^ d * num * (T - P) = D * (D ^ (d - 1) * num * (T - P)) := by
    have hDd : D ^ d = D * D ^ (d - 1) := by
      cases d with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    rw [hDd, Nat.mul_assoc D (D ^ (d - 1)) num, Nat.mul_assoc D]
  have hmulIneq : D * ((D ^ d - (D - num) ^ d) * (R - P)) ≥ D * (D ^ (d - 1) * num * (T - P)) :=
    Nat.mul_le_mul_left D h1
  have hstrict : (D ^ (d + 1) - (D - num) ^ (d + 1)) * (R - P) > D ^ d * num * (T - P) := by
    rw [hrhsEq]; omega
  have hqd1 : (D - num) ^ (d + 1) ≤ D ^ (d + 1) := pow_sub_le_pow num D (d + 1)
  have hlhs : selfPayoffD R P num D (d + 1) =
      (D ^ (d + 1) - (D - num) ^ (d + 1)) * (R - P) + D ^ (d + 1) * P := by
    unfold selfPayoffD
    have ha : (D ^ (d + 1) - (D - num) ^ (d + 1)) * (R - P) =
        (D ^ (d + 1) - (D - num) ^ (d + 1)) * R - (D ^ (d + 1) - (D - num) ^ (d + 1)) * P := Nat.mul_sub _ R P
    have hb : (D ^ (d + 1) - (D - num) ^ (d + 1)) * P = D ^ (d + 1) * P - (D - num) ^ (d + 1) * P := Nat.sub_mul _ _ P
    have hc : (D ^ (d + 1) - (D - num) ^ (d + 1)) * P ≤ (D ^ (d + 1) - (D - num) ^ (d + 1)) * R :=
      Nat.mul_le_mul_left _ (by omega)
    have hdd : (D - num) ^ (d + 1) * P ≤ D ^ (d + 1) * P := Nat.mul_le_mul_right P hqd1
    omega
  have hrhs : dbPayoffD T P num D (d + 1) = D ^ d * num * (T - P) + D ^ (d + 1) * P := by
    unfold dbPayoffD
    simp only [Nat.add_sub_cancel]
    have hinner : num * T + (D - num) * P = num * (T - P) + D * P := by
      have ha : num * (T - P) = num * T - num * P := Nat.mul_sub num T P
      have hb : (D - num) * P = D * P - num * P := Nat.sub_mul D num P
      have hc : num * P ≤ num * T := Nat.mul_le_mul_left num hPT
      have hdd : num * P ≤ D * P := Nat.mul_le_mul_right P (by omega)
      omega
    rw [hinner, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_succ]
  rw [hlhs, hrhs]; omega

/-- **THEOREM D3 (Universal Strict Ceiling for Finite-Depth DefectBot-Resistance):**
    At ANY finite simulation depth `d ≥ 1` with `0 < num < D` and `P < R`,
    DefectBot-resistance strictly requires `num * (T - P) < D * (R - P)`. -/
theorem oesterheld_general_d_db_resist_strict_ceiling (T R P num D d : Nat)
    (hd : d ≥ 1) (hPR : P < R) (hPT : P ≤ T) (hnumLt : num < D) :
    selfPayoffD R P num D d ≥ dbPayoffD T P num D d →
    num * (T - P) < D * (R - P) := by
  intro h
  have h1 := (oesterheld_general_d_db_resist_iff T R P num D d hd (by omega) hPT (by omega)).mp h
  have hqPos : D - num > 0 := by omega
  have hqdPos : (D - num) ^ d > 0 := Nat.pow_pos hqPos
  have hqdLt : D ^ d - (D - num) ^ d < D ^ d := by
    have hle : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
    omega
  have hRPpos : R - P > 0 := by omega
  have hstrict : (D ^ d - (D - num) ^ d) * (R - P) < D ^ d * (R - P) :=
    Nat.mul_lt_mul_of_pos_right hqdLt hRPpos
  have hDd : D ^ d = D ^ (d - 1) * D := by
    cases d with | zero => omega | succ k => simp [Nat.pow_succ]
  have hlt : D ^ (d - 1) * (num * (T - P)) < D ^ (d - 1) * (D * (R - P)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← hDd]; omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Corollary:** On standard PD `(R=3, T=4, P=1)`, the infinite-depth boundary `ε = 2/3`
    NEVER resists `DefectBot` at ANY finite depth `d ≥ 1`. -/
theorem oesterheld_two_thirds_impossible_finite_d (d : Nat) (hd : d ≥ 1) :
    ¬ (selfPayoffD 3 1 2 3 d ≥ dbPayoffD 4 1 2 3 d) := by
  intro h
  have hlt := oesterheld_general_d_db_resist_strict_ceiling 4 3 1 2 3 d hd (by omega) (by omega) (by omega) h
  omega

/-- Strict Bernoulli upper bound for `d ≥ 2` and `0 < num < D`:
    `D^d - (D - num)^d < d * D^(d - 1) * num`. -/
theorem pow_sub_strict_bernoulli (num D d : Nat)
    (hd : d ≥ 2) (hnumPos : num > 0) (hnumLt : num < D) :
    D ^ d - (D - num) ^ d < d * D ^ (d - 1) * num := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- Base case d = 2: D^2 - (D - num)^2 = 2*D*num - num^2 < 2*D*num
        change D ^ 2 - (D - num) ^ 2 < 2 * D ^ 1 * num
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hqLe : (D - num) * (D - num) ≤ D * D := Nat.mul_le_mul (by omega) (by omega)
        have hnn : num * num ≤ D * num := Nat.mul_le_mul_right num (by omega)
        have hDn : D * num ≤ D * D := Nat.mul_le_mul_left D (by omega)
        have ha : (D - num) * D = D * D - D * num := by rw [Nat.sub_mul, Nat.mul_comm num D]
        have hb : (D - num) * num = D * num - num * num := Nat.sub_mul D num num
        have hc : (D - num) * (D - num) = (D - num) * D - (D - num) * num := Nat.mul_sub (D - num) D num
        have hge : D * num - num * num ≤ D * D - D * num := by
          have : (D - num) * num ≤ (D - num) * D := Nat.mul_le_mul_left (D - num) (by omega)
          omega
        have h2 : 2 * D * num = 2 * (D * num) := Nat.mul_assoc 2 D num
        have hnnPos : num * num > 0 := Nat.mul_pos hnumPos hnumPos
        omega
      | succ m' =>
        -- Step from k = m'+2 ≥ 2 to k+1 = m'+3
        have hih : D ^ (m' + 2) - (D - num) ^ (m' + 2) < (m' + 2) * D ^ (m' + 1) * num := by
          simpa [Nat.add_sub_cancel] using ih (by omega)
        have hDpos : D > 0 := by omega
        have hqLe : (D - num) ^ (m' + 2) ≤ D ^ (m' + 2) := pow_sub_le_pow num D (m' + 2)
        have hDsucc : D ^ (m' + 3) = D * D ^ (m' + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hqsucc : (D - num) ^ (m' + 3) = (D - num) * (D - num) ^ (m' + 2) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hdecomp : D ^ (m' + 3) - (D - num) ^ (m' + 3) =
            D * (D ^ (m' + 2) - (D - num) ^ (m' + 2)) + (D - num) ^ (m' + 2) * num := by
          have h1 : D * (D ^ (m' + 2) - (D - num) ^ (m' + 2)) =
              D * D ^ (m' + 2) - D * (D - num) ^ (m' + 2) := Nat.mul_sub D _ _
          have h2 : (D - num) * (D - num) ^ (m' + 2) + num * (D - num) ^ (m' + 2) =
              D * (D - num) ^ (m' + 2) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : D * (D - num) ^ (m' + 2) ≤ D * D ^ (m' + 2) := Nat.mul_le_mul_left D hqLe
          have h4 : (D - num) ^ (m' + 2) * num = num * (D - num) ^ (m' + 2) := Nat.mul_comm _ _
          rw [hDsucc, hqsucc]; omega
        have hmul1 : D * (D ^ (m' + 2) - (D - num) ^ (m' + 2)) <
            D * ((m' + 2) * D ^ (m' + 1) * num) := Nat.mul_lt_mul_of_pos_left hih hDpos
        have hmul2 : (D - num) ^ (m' + 2) * num ≤ D ^ (m' + 2) * num :=
          Nat.mul_le_mul_right num hqLe
        have hterm1 : D * ((m' + 2) * D ^ (m' + 1) * num) = (m' + 2) * D ^ (m' + 2) * num := by
          have hpow : D * D ^ (m' + 1) = D ^ (m' + 2) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
          calc D * ((m' + 2) * D ^ (m' + 1) * num)
              = (m' + 2) * (D * D ^ (m' + 1)) * num := by
                  rw [← Nat.mul_assoc D, Nat.mul_left_comm D (m' + 2)]
            _ = (m' + 2) * D ^ (m' + 2) * num := by rw [hpow]
        have hrhs : (m' + 2) * D ^ (m' + 2) * num + D ^ (m' + 2) * num =
            (m' + 3) * D ^ (m' + 2) * num := by
          rw [← Nat.add_mul, ← Nat.succ_mul]
        change D ^ (m' + 3) - (D - num) ^ (m' + 3) < (m' + 3) * D ^ (m' + 2) * num
        omega

/-- **THEOREM D3b (Small-`d` Zero-Plateau Impossibility Theorem):**
    For EVERY finite simulation depth `d ≥ 1` in the small-`d` plateau `d * (R - P) ≤ T - P`
    (i.e. `d ≤ (T - P)/(R - P)`, e.g. `d = 1` on standard `(3,4,1,0)` and `d ∈ {1, 2}` on
    Axelrod's `(3,5,1,0)`), NO `ε = num / D ∈ (0, 1)` achieves `DefectBot`-resistance! -/
theorem oesterheld_small_d_zero_plateau (T R P num D d : Nat)
    (hd : d ≥ 1) (hPR : P < R) (hRT : R < T) (hnumPos : num > 0) (hnumLt : num < D)
    (hPlateau : d * (R - P) ≤ T - P) :
    ¬ (selfPayoffD R P num D d ≥ dbPayoffD T P num D d) := by
  intro h
  have h1 := (oesterheld_general_d_db_resist_iff T R P num D d hd (by omega) (by omega) (by omega)).mp h
  cases d with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul] at h1
      have hsub : D - (D - num) = num := by omega
      rw [hsub] at h1
      have hlt : num * (R - P) < num * (T - P) := Nat.mul_lt_mul_of_pos_left (by omega) hnumPos
      omega
    | succ m =>
      have hbern : D ^ (m + 2) - (D - num) ^ (m + 2) < (m + 2) * D ^ (m + 1) * num := by
        simpa [Nat.add_sub_cancel] using pow_sub_strict_bernoulli num D (m + 2) (by omega) hnumPos hnumLt
      have hRPpos : R - P > 0 := by omega
      have hlt1 : (D ^ (m + 2) - (D - num) ^ (m + 2)) * (R - P) <
          (m + 2) * D ^ (m + 1) * num * (R - P) := Nat.mul_lt_mul_of_pos_right hbern hRPpos
      have hle2 : (m + 2) * D ^ (m + 1) * num * (R - P) ≤
          D ^ (m + 1) * num * (T - P) := by
        have hcomm : (m + 2) * D ^ (m + 1) * num * (R - P) =
            (D ^ (m + 1) * num) * ((m + 2) * (R - P)) := by
          calc (m + 2) * D ^ (m + 1) * num * (R - P)
              = (m + 2) * (D ^ (m + 1) * num) * (R - P) := by rw [Nat.mul_assoc (m + 2)]
            _ = (D ^ (m + 1) * num) * (m + 2) * (R - P) := by rw [Nat.mul_comm (m + 2)]
            _ = (D ^ (m + 1) * num) * ((m + 2) * (R - P)) := Nat.mul_assoc _ _ _
        rw [hcomm]
        exact Nat.mul_le_mul_left (D ^ (m + 1) * num) hPlateau
      have h1' : (D ^ (m + 2) - (D - num) ^ (m + 2)) * (R - P) ≥ D ^ (m + 1) * num * (T - P) := by
        simpa [Nat.add_sub_cancel] using h1
      omega

/-- Pure-`Nat` Bernoulli lower bound: for `q = D - num`, `D^k * q ≥ q^k * (q + k * num)`. -/
theorem nat_bernoulli_ratio (num D k : Nat) (hnum : num ≤ D) :
    D ^ k * (D - num) ≥ (D - num) ^ k * ((D - num) + k * num) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hD : D = (D - num) + num := by omega
    have h1 : D ^ (m + 1) * (D - num) = D * (D ^ m * (D - num)) := by
      rw [Nat.pow_succ, Nat.mul_comm (D ^ m) D, Nat.mul_assoc]
    have h2 : D * (D ^ m * (D - num)) ≥ D * ((D - num) ^ m * ((D - num) + m * num)) :=
      Nat.mul_le_mul_left D ih
    have h3 : D * ((D - num) ^ m * ((D - num) + m * num)) =
        ((D - num) + num) * ((D - num) ^ m * ((D - num) + m * num)) := by
      rw [← hD]
    have h4 : ((D - num) + num) * ((D - num) ^ m * ((D - num) + m * num)) ≥
        (D - num) ^ (m + 1) * ((D - num) + (m + 1) * num) := by
      let q := D - num
      have hexp : (q + num) * (q ^ m * (q + m * num)) =
          q ^ m * q * (q + (m + 1) * num) + num * (q ^ m * (m * num)) := by
        calc (q + num) * (q ^ m * (q + m * num))
            = q * (q ^ m * (q + m * num)) + num * (q ^ m * (q + m * num)) := Nat.add_mul _ _ _
          _ = q ^ m * q * q + q ^ m * q * (m * num) + (num * (q ^ m * q) + num * (q ^ m * (m * num))) := by
              rw [Nat.mul_add (q ^ m), Nat.mul_add q, Nat.mul_add num,
                  ← Nat.mul_assoc q (q ^ m), Nat.mul_comm q (q ^ m),
                  ← Nat.mul_assoc q (q ^ m), Nat.mul_comm q (q ^ m)]
          _ = q ^ m * q * (q + m * num + num) + num * (q ^ m * (m * num)) := by
              have hc : num * (q ^ m * q) = q ^ m * q * num := Nat.mul_comm _ _
              rw [hc, Nat.mul_add (q ^ m * q), Nat.mul_add (q ^ m * q)]; omega
          _ = q ^ m * q * (q + (m + 1) * num) + num * (q ^ m * (m * num)) := by
              have hmn : m * num + num = (m + 1) * num := by rw [Nat.add_mul, Nat.one_mul]
              rw [Nat.add_assoc q (m * num) num, hmn]
      rw [Nat.pow_succ, hexp]
      exact Nat.le_add_right _ _
    omega

/-- **THEOREM D4 (Constructive Existence of Finite Critical Depth `d*` for DefectBot-Resistance):**
    For EVERY strictly interior `ε = num / D < (R - P) / (T - P)` (`0 < num < D`),
    there exists a finite depth `d ≥ 1` (constructively bounded by `d = (D - num)^2 * (R - P) + 1`)
    such that `(ε-GFB_d, ε-GFB_d)` resists `DefectBot` for ALL depths `d' ≥ d`. -/
theorem oesterheld_critical_depth_exists (T R P num D : Nat)
    (hPR : P < R) (hPT : P ≤ T) (hnumPos : num > 0) (hnumLt : num < D)
    (hInterior : num * (T - P) < D * (R - P)) :
    ∃ d, d ≥ 1 ∧ selfPayoffD R P num D d ≥ dbPayoffD T P num D d := by
  let q := D - num
  have hqPos : q > 0 := by omega
  let k := q * q * (R - P)
  refine ⟨k + 1, by omega, ?_⟩
  rw [oesterheld_general_d_db_resist_iff T R P num D (k + 1) (by omega) (by omega) hPT (by omega)]
  simp only [Nat.add_sub_cancel]
  have hbern := nat_bernoulli_ratio num D k (by omega)
  have hgap : D * (R - P) ≥ num * (T - P) + 1 := by omega
  have hstep1 : q + k * num ≥ q * q * (R - P) := by
    have hk : k * num ≥ k * 1 := Nat.mul_le_mul_left k hnumPos
    simp only [Nat.mul_one] at hk
    omega
  have hstep2 : D ^ k * q ≥ q ^ k * (q * q * (R - P)) :=
    Nat.le_trans (Nat.mul_le_mul_left (q ^ k) hstep1) hbern
  have hstep3 : q ^ k * (q * q * (R - P)) = q ^ (k + 1) * (R - P) * q := by
    rw [Nat.pow_succ, Nat.mul_right_comm q q (R - P), ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hDk_ge : D ^ k ≥ q ^ (k + 1) * (R - P) := by
    rw [hstep3] at hstep2
    exact Nat.le_of_mul_le_mul_right hstep2 hqPos
  have hDd : D ^ (k + 1) = D ^ k * D := Nat.pow_succ D k
  have hsub : (D ^ (k + 1) - q ^ (k + 1)) * (R - P) = D ^ (k + 1) * (R - P) - q ^ (k + 1) * (R - P) :=
    Nat.sub_mul _ _ _
  have hmul : D ^ (k + 1) * (R - P) ≥ D ^ k * num * (T - P) + D ^ k := by
    rw [hDd, Nat.mul_assoc, Nat.mul_assoc (D ^ k) num (T - P)]
    have h' := Nat.mul_le_mul_left (D ^ k) hgap
    rw [Nat.mul_add, Nat.mul_one] at h'
    exact h'
  have hqle : q ^ (k + 1) ≤ D ^ (k + 1) := pow_sub_le_pow num D (k + 1)
  have hqRle : q ^ (k + 1) * (R - P) ≤ D ^ (k + 1) * (R - P) := Nat.mul_le_mul_right (R - P) hqle
  change (D ^ (k + 1) - q ^ (k + 1)) * (R - P) ≥ D ^ k * num * (T - P)
  rw [hsub]
  omega

/-- **THEOREM D5 (Exact `η(d, ε)`-Nash Equilibrium Bound Over All 1-Ply Mixed Deviations):**
    Whenever `ε = num / D` lies inside Oesterheld's full randomized-deviation region
    `ε ≤ min((R - P)/(T - P), (2R - T - S)/(R - S))`, every 1-ply mixed strategy `p = a / B`
    gains at most `η(d, ε) = R - U_self(d)` over `(ε-GFB_d, ε-GFB_d)`, achieved tightly by
    `CoopBot` (`p = 1`) and decaying exponentially as `(1 - ε)^d`:
    - Correlated / additive PD: `η_corr(d, ε) = (1 - ε)^d * (R - P)`.
    - General independent tapes: `η_indep(d, ε) = (1 - ε)^d * [(1 - (1 - ε)^d)*(2R - T - S) + (1 - ε)^d*(R - P)]`. -/
theorem oesterheld_eta_nash_bound (R T P S num D d B a : Nat)
    (hSP : S ≤ P) (hPR : P < R) (hRT : R < T) (h2R : S + T ≤ 2 * R)
    (hnumPos : num > 0) (hnumLt : num < D)
    (hBpos : B > 0) (ha : a ≤ B)
    (hDB : num * (T - P) ≤ D * (R - P))
    (hMix : num * (R - S) ≤ D * (2 * R - T - S)) :
    (D ^ d * mixedPayoffAgainstEGFB R T P S num D a B ≤
        D * B * B * selfPayoffD R P num D d + D * B * B * ((D - num) ^ d * (R - P))) ∧
    (D ^ (2 * d) * mixedPayoffAgainstEGFB R T P S num D a B ≤
        D * B * B * selfPayoffIndepD R T P S num D d +
        D * B * B * ((D - num) ^ d * ((D ^ d - (D - num) ^ d) * (2 * R - T - S) + (D - num) ^ d * (R - P)))) := by
  have hMixLe : mixedPayoffAgainstEGFB R T P S num D a B ≤ D * B * B * R :=
    (oesterheld_randomized_deviation_iff R T P S num D hSP hPR hRT h2R hnumPos hnumLt).mpr
      ⟨hDB, hMix⟩ B a hBpos ha
  have hqd : (D - num) ^ d ≤ D ^ d := pow_sub_le_pow num D d
  constructor
  · -- Correlated / additive: selfPayoffD + (D - num)^d * (R - P) = D^d * R
    have hgap : selfPayoffD R P num D d + (D - num) ^ d * (R - P) = D ^ d * R := by
      unfold selfPayoffD
      have h1 : (D - num) ^ d * P + (D - num) ^ d * (R - P) = (D - num) ^ d * R := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      have h2 : (D ^ d - (D - num) ^ d) * R + (D - num) ^ d * R = D ^ d * R := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqd]
      omega
    have hmul := Nat.mul_le_mul_left (D ^ d) hMixLe
    have hrhs : D * B * B * selfPayoffD R P num D d + D * B * B * ((D - num) ^ d * (R - P)) =
        D ^ d * (D * B * B * R) := by
      rw [← Nat.mul_add, hgap, ← Nat.mul_assoc (D * B * B) (D ^ d) R, Nat.mul_comm (D * B * B) (D ^ d),
          Nat.mul_assoc (D ^ d) (D * B * B) R]
    rw [hrhs]
    exact hmul
  · -- General independent tapes: exact factored gap η_indep(d, ε)
    let q := D ^ d - (D - num) ^ d
    let r := (D - num) ^ d
    have hgapIndep : selfPayoffIndepD R T P S num D d +
        r * (q * (2 * R - T - S) + r * (R - P)) = D ^ (2 * d) * R := by
      change (q * q * R + q * r * (S + T) + r * r * P) + r * (q * (2 * R - T - S) + r * (R - P)) = _
      have hD2 : D ^ (2 * d) = D ^ d * D ^ d := by rw [Nat.two_mul, Nat.pow_add]
      have hsum : q + r = D ^ d := Nat.sub_add_cancel hqd
      have hsq : D ^ (2 * d) = q * q + 2 * (q * r) + r * r := by
        rw [hD2, ← hsum, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : r * q = q * r := Nat.mul_comm r q
        omega
      have hmul : r * (q * (2 * R - T - S) + r * (R - P)) =
          q * r * (2 * R - T - S) + r * r * (R - P) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm r q]
      have h1 : q * r * (S + T) + q * r * (2 * R - T - S) = 2 * (q * r) * R := by
        rw [← Nat.mul_add]
        have : S + T + (2 * R - T - S) = 2 * R := by omega
        rw [this, ← Nat.mul_assoc, Nat.mul_comm (q * r) 2]
      have h2 : r * r * P + r * r * (R - P) = r * r * R := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      rw [hmul, hsq, Nat.add_mul, Nat.add_mul]
      omega
    have hmul := Nat.mul_le_mul_left (D ^ (2 * d)) hMixLe
    have hrhs : D * B * B * selfPayoffIndepD R T P S num D d +
        D * B * B * (r * (q * (2 * R - T - S) + r * (R - P))) =
        D ^ (2 * d) * (D * B * B * R) := by
      rw [← Nat.mul_add, hgapIndep, ← Nat.mul_assoc (D * B * B) (D ^ (2 * d)) R,
          Nat.mul_comm (D * B * B) (D ^ (2 * d)), Nat.mul_assoc (D ^ (2 * d)) (D * B * B) R]
    change D ^ (2 * d) * mixedPayoffAgainstEGFB R T P S num D a B ≤
      D * B * B * selfPayoffIndepD R T P S num D d +
      D * B * B * (r * (q * (2 * R - T - S) + r * (R - P)))
    rw [hrhs]
    exact hmul

/-- Exact depth-1 DefectBot-resistance impossibility and depth-2 boundary (special cases of D1–D4). -/
theorem oesterheld_finite_depth_impossibility_d1 (T R P num D : Nat)
    (hTR : R < T) (hnumPos : num > 0) :
    num * R + (D - num) * P < num * T + (D - num) * P := by
  have : num * R < num * T := Nat.mul_lt_mul_of_pos_left hTR hnumPos
  omega

theorem oesterheld_finite_depth_boundary_d2 (num D : Nat)
    (hnumPos : num > 0) (hnumLe : num ≤ D) :
    (selfPayoffD 3 1 num D 2 ≥ dbPayoffD 4 1 num D 2) ↔ 2 * num ≤ D := by
  rw [oesterheld_general_d_db_resist_iff 4 3 1 num D 2 (by omega) (by omega) (by omega) hnumLe]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.reduceSub]
  have hsq : (D - num) * (D - num) ≤ D * D := Nat.mul_le_mul (by omega) (by omega)
  have hnn : num * num ≤ D * num := Nat.mul_le_mul_right num hnumLe
  have hDn : D * num ≤ D * D := Nat.mul_le_mul_left D hnumLe
  have ha : (D - num) * D = D * D - D * num := by rw [Nat.sub_mul, Nat.mul_comm num D]
  have hb : (D - num) * num = D * num - num * num := Nat.sub_mul D num num
  have hc : (D - num) * (D - num) = (D - num) * D - (D - num) * num := Nat.mul_sub (D - num) D num
  have hge : D * num - num * num ≤ D * D - D * num := by
    have : (D - num) * num ≤ (D - num) * D := Nat.mul_le_mul_left (D - num) hnumLe
    omega
  have hident : D * D - (D - num) * (D - num) = 2 * (D * num) - num * num := by omega
  rw [hident]
  constructor
  · intro h
    have hle : (2 * num) * num ≤ D * num := by rw [Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_right hle hnumPos
  · intro h
    have hle : (2 * num) * num ≤ D * num := Nat.mul_le_mul_right num h
    rw [Nat.mul_assoc] at hle; omega

/-- Exact concrete critical-depth certificates for DefectBot-resistance on standard PD `(R=3, T=4, P=1)`:
    `ε=1/4 -> d*=2`, `ε=1/2 -> d*=2`, `ε=5/8 -> d*=3`, `ε=21/32 -> d*=4` (0 axioms via `decide`). -/
theorem oesterheld_concrete_critical_depths :
    (¬ (selfPayoffD 3 1 1 4 1 ≥ dbPayoffD 4 1 1 4 1) ∧ (selfPayoffD 3 1 1 4 2 ≥ dbPayoffD 4 1 1 4 2)) ∧
    (¬ (selfPayoffD 3 1 1 2 1 ≥ dbPayoffD 4 1 1 2 1) ∧ (selfPayoffD 3 1 1 2 2 ≥ dbPayoffD 4 1 1 2 2)) ∧
    (¬ (selfPayoffD 3 1 5 8 2 ≥ dbPayoffD 4 1 5 8 2) ∧ (selfPayoffD 3 1 5 8 3 ≥ dbPayoffD 4 1 5 8 3)) ∧
    (¬ (selfPayoffD 3 1 21 32 3 ≥ dbPayoffD 4 1 21 32 3) ∧ (selfPayoffD 3 1 21 32 4 ≥ dbPayoffD 4 1 21 32 4)) := by
  decide

/-- **PHASE BOUNDARY THEOREM C3 (Oesterheld 2022 Proposition 8 — `PrudentBot_θ` vs `ε-GFB`):** -/
theorem oesterheld_prudentbot_compat_boundary (T P S eNum D : Nat)
    (hTP : P < T) (hPS : S < P) (hePos : eNum > 0) (heLe : eNum ≤ D) :
    (eNum * T + (D - eNum) * P > D * P) ∧
    (eNum * S + (D - eNum) * P < D * P) := by
  have hsub : (D - eNum) * P = D * P - eNum * P := Nat.sub_mul D eNum P
  have hle : eNum * P ≤ D * P := Nat.mul_le_mul_right P heLe
  have h1 : eNum * P < eNum * T := Nat.mul_lt_mul_of_pos_left hTP hePos
  have h2 : eNum * S < eNum * P := Nat.mul_lt_mul_of_pos_left hPS hePos
  omega

/-- Computable finder for the exact minimal simulation depth `d*` for DefectBot-resistance up to `maxD`. -/
def findCritDepth (T R P num D : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, d =>
      if selfPayoffD R P num D d ≥ dbPayoffD T P num D d then some d
      else findCritDepth T R P num D fuel (d + 1)

end OSPE.Oesterheld
