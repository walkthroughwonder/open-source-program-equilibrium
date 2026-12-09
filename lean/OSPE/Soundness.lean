import OSPE.CoreIR

namespace OSPE.Soundness

open OSPE.CoreIR

@[simp] theorem action_beq_self (a : Action) : (a == a) = true := by
  cases a <;> rfl

/-! ### LAYER 0A: `checkDirect` SOUNDNESS, COMPLETENESS & UNIQUENESS -/

theorem checkDirect_steps_le (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} :
    checkDirect G self0 opp cur rem a dp = some st → st ≤ rem := by
  induction rem using Nat.strongRecOn generalizing self0 opp cur a dp st with
  | ind rem ih =>
    intro h
    cases rem with
    | zero => simp [checkDirect] at h
    | succ r =>
      cases dp with
      | ret a' =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> simp at h; omega
      | seqNoop sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih r (Nat.lt_succ_self r) self0 opp _ h'; omega
      | burn sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih (r - _) (by omega) self0 opp _ h'; omega
      | eqSelfT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih r (Nat.lt_succ_self r) self0 opp _ h'; omega
      | eqSelfF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih r (Nat.lt_succ_self r) self0 opp _ h'; omega
      | eqProgT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih r (Nat.lt_succ_self r) self0 opp _ h'; omega
      | eqProgF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        split at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        have := ih r (Nat.lt_succ_self r) self0 opp _ h'; omega
      | ifCoinBoth sT sF =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i num bits t f
        cases h1 : checkDirect G self0 opp t r a sT with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp f r a sF with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have hs1 := ih r (Nat.lt_succ_self r) self0 opp t h1
            have hs2 := ih r (Nat.lt_succ_self r) self0 opp f h2
            omega
      | ifSimC sOpp sOnC =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .C sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onC (r - sf) a sOnC with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have hs2 := ih (r - sf) (by omega) self0 opp onC h2
            omega
      | ifSimD sOpp sOnD =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .D sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onD (r - sf) a sOnD with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have hs2 := ih (r - sf) (by omega) self0 opp onD h2
            omega

/-- **Independent `checkDirect` Soundness:**
    ANY untrusted `dp : DirectProof` accepted by `checkDirect` guarantees `evalBody = some a`
    for ALL `rem' ≥ st` and ALL random tapes `tape`. -/
theorem checkDirect_steps_pos (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} :
    checkDirect G self0 opp cur rem a dp = some st → st ≥ 1 := by
  intro h
  cases rem with
  | zero => simp [checkDirect] at h
  | succ r =>
    cases dp with
    | ret a' =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      split at h
      · simp only [Option.some.injEq] at h; omega
      · cases h
    | seqNoop sub =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; omega
    | burn sub =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      split at h <;> try cases h
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; omega
    | eqSelfT sub | eqSelfF sub | eqProgT sub | eqProgF sub =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      split at h <;> try cases h
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; omega
    | ifCoinBoth sT sF =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      rename_i n b t f
      cases h1 : checkDirect G self0 opp t r a sT with
      | none => simp [h1] at h
      | some st1 =>
        cases h2 : checkDirect G self0 opp f r a sF with
        | none => simp [h1, h2] at h
        | some st2 => simp only [h1, h2, Option.some.injEq] at h; omega
    | ifSimC sOpp sOnC =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      rename_i sf onC onD onTO
      split at h <;> try cases h
      cases h1 : checkDirect G opp self0 opp sf .C sOpp with
      | none => simp [h1] at h
      | some st1 =>
        cases h2 : checkDirect G self0 opp onC (r - sf) a sOnC with
        | none => simp [h1, h2] at h
        | some st2 => simp only [h1, h2, Option.some.injEq] at h; omega
    | ifSimD sOpp sOnD =>
      cases cur <;> simp only [checkDirect] at h <;> try cases h
      rename_i sf onC onD onTO
      split at h <;> try cases h
      cases h1 : checkDirect G opp self0 opp sf .D sOpp with
      | none => simp [h1] at h
      | some st1 =>
        cases h2 : checkDirect G self0 opp onD (r - sf) a sOnD with
        | none => simp [h1, h2] at h
        | some st2 => simp only [h1, h2, Option.some.injEq] at h; omega

theorem checkDirect_sound (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} :
    checkDirect G self0 opp cur rem a dp = some st →
    ∀ rem', rem' ≥ st → ∀ tape, evalBody G self0 opp cur rem' tape = some a := by
  induction rem using Nat.strongRecOn generalizing self0 opp cur a dp st with
  | ind rem ih =>
    intro h rem' hrem' tape
    cases rem with
    | zero => simp [checkDirect] at h
    | succ r =>
      cases dp with
      | ret a' =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i act
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hcond
          have haeq : act = a := by cases act <;> cases a <;> first | rfl | cases hcond.1
          subst haeq
          cases rem' with | zero => omega | succ r' => simp [evalBody]
        · cases h
      | seqNoop sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        simp only [evalBody]
        exact ih r (Nat.lt_succ_self r) self0 opp _ h' r' (by omega) tape
      | burn sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i k body
        split at h <;> try cases h
        rename_i hk
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        have hk' : k ≤ r' := by omega
        simp only [evalBody, hk', ↓reduceIte]
        exact ih (r - k) (by omega) self0 opp body h' (r' - k) (by omega) tape
      | eqSelfT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i heq
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        simp only [evalBody, heq, ↓reduceIte]
        exact ih r (Nat.lt_succ_self r) self0 opp t h' r' (by omega) tape
      | eqSelfF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == self0) = false := by cases hb : (opp == self0) <;> simp [hb] at hne ⊢
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        simp only [evalBody, hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih r (Nat.lt_succ_self r) self0 opp f h' r' (by omega) tape
      | eqProgT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i heq
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        simp only [evalBody, heq, ↓reduceIte]
        exact ih r (Nat.lt_succ_self r) self0 opp t h' r' (by omega) tape
      | eqProgF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == tgt) = false := by cases hb : (opp == tgt) <;> simp [hb] at hne ⊢
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        cases rem' with | zero => omega | succ r' =>
        simp only [evalBody, hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih r (Nat.lt_succ_self r) self0 opp f h' r' (by omega) tape
      | ifCoinBoth sT sF =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i num bits t f
        cases h1 : checkDirect G self0 opp t r a sT with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp f r a sF with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            cases rem' with | zero => omega | succ r' =>
            simp only [evalBody]
            split
            · exact ih r (Nat.lt_succ_self r) self0 opp t h1 r' (by omega) _
            · exact ih r (Nat.lt_succ_self r) self0 opp f h2 r' (by omega) _
      | ifSimC sOpp sOnC =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .C sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onC (r - sf) a sOnC with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have hst1 := checkDirect_steps_le G opp self0 opp sf h1
            have hst2pos := checkDirect_steps_pos G self0 opp onC (r - sf) h2
            have hsim := ih sf (by omega) opp self0 opp h1 sf hst1 tape
            cases rem' with | zero => omega | succ r' =>
            cases r' with | zero => omega | succ r'' =>
            have hmin : min sf r'' = sf := Nat.min_eq_left (by omega)
            simp only [evalBody, hmin, hsim]
            exact ih (r - sf) (by omega) self0 opp onC h2 (r'' + 1 - sf) (by omega) tape
      | ifSimD sOpp sOnD =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .D sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onD (r - sf) a sOnD with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have hst1 := checkDirect_steps_le G opp self0 opp sf h1
            have hst2pos := checkDirect_steps_pos G self0 opp onD (r - sf) h2
            have hsim := ih sf (by omega) opp self0 opp h1 sf hst1 tape
            cases rem' with | zero => omega | succ r' =>
            cases r' with | zero => omega | succ r'' =>
            have hmin : min sf r'' = sf := Nat.min_eq_left (by omega)
            simp only [evalBody, hmin, hsim]
            exact ih (r - sf) (by omega) self0 opp onD h2 (r'' + 1 - sf) (by omega) tape

/-- `findDirect` always emits a proof accepted by `checkDirect` with identical steps. -/
theorem findDirect_emits_valid (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} :
    findDirect G self0 opp cur rem = some (a, dp, st) →
    checkDirect G self0 opp cur rem a dp = some st := by
  induction rem using Nat.strongRecOn generalizing self0 opp cur a dp st with
  | ind rem ih =>
    intro h
    cases rem with
    | zero => simp [findDirect] at h
    | succ r =>
      cases cur with
      | ret act =>
        simp [findDirect] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        cases act <;> simp [checkDirect]
      | seqNoop tag body =>
        simp only [findDirect] at h
        cases hb : findDirect G self0 opp body r with
        | none => simp [hb] at h
        | some v =>
          rcases v with ⟨a', dp', st'⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp [checkDirect, ih r (Nat.lt_succ_self r) self0 opp body hb]
      | burn k body =>
        simp only [findDirect] at h
        by_cases hk : k ≤ r
        · simp only [hk, ↓reduceIte] at h
          cases hb : findDirect G self0 opp body (r - k) with
          | none => simp [hb] at h
          | some v =>
            rcases v with ⟨a', dp', st'⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp [checkDirect, hk, ih (r - k) (by omega) self0 opp body hb]
        · simp [hk] at h
      | eqSelf t f =>
        simp only [findDirect] at h
        by_cases heq : opp == self0
        · simp only [heq, ↓reduceIte] at h
          cases hb : findDirect G self0 opp t r with
          | none => simp [hb] at h
          | some v =>
            rcases v with ⟨a', dp', st'⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp [checkDirect, heq, ih r (Nat.lt_succ_self r) self0 opp t hb]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : findDirect G self0 opp f r with
          | none => simp [hb] at h
          | some v =>
            rcases v with ⟨a', dp', st'⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hne : (!(opp == self0)) = true := by simp [heq]
            simp [checkDirect, hne, ih r (Nat.lt_succ_self r) self0 opp f hb]
      | eqProg tgt t f =>
        simp only [findDirect] at h
        by_cases heq : opp == tgt
        · simp only [heq, ↓reduceIte] at h
          cases hb : findDirect G self0 opp t r with
          | none => simp [hb] at h
          | some v =>
            rcases v with ⟨a', dp', st'⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp [checkDirect, heq, ih r (Nat.lt_succ_self r) self0 opp t hb]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : findDirect G self0 opp f r with
          | none => simp [hb] at h
          | some v =>
            rcases v with ⟨a', dp', st'⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hne : (!(opp == tgt)) = true := by simp [heq]
            simp [checkDirect, hne, ih r (Nat.lt_succ_self r) self0 opp f hb]
      | ifCoin num bits t f =>
        simp only [findDirect] at h
        cases h1 : findDirect G self0 opp t r with
        | none => simp [h1] at h
        | some v1 =>
          rcases v1 with ⟨a1, dp1, st1⟩
          cases h2 : findDirect G self0 opp f r with
          | none => simp [h1, h2] at h
          | some v2 =>
            rcases v2 with ⟨a2, dp2, st2⟩
            simp only [h1, h2] at h
            by_cases ha : a1 == a2
            · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have haeq : a1 = a2 := by cases a1 <;> cases a2 <;> first | rfl | cases ha
              subst haeq
              simp [checkDirect, ih r (Nat.lt_succ_self r) self0 opp t h1,
                    ih r (Nat.lt_succ_self r) self0 opp f h2]
            · simp [ha] at h
      | ifSim sf onC onD onTO =>
        simp only [findDirect] at h
        by_cases hsf : sf ≤ r
        · simp only [hsf, ↓reduceDIte] at h
          cases h1 : findDirect G opp self0 opp sf with
          | none => simp [h1] at h
          | some v1 =>
            rcases v1 with ⟨a1, dp1, st1⟩
            cases a1 with
            | C =>
              cases h2 : findDirect G self0 opp onC (r - sf) with
              | none => simp [h1, h2] at h
              | some v2 =>
                rcases v2 with ⟨a2, dp2, st2⟩
                simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                simp [checkDirect, hsf, ih sf (by omega) opp self0 opp h1,
                      ih (r - sf) (by omega) self0 opp onC h2]
            | D =>
              cases h2 : findDirect G self0 opp onD (r - sf) with
              | none => simp [h1, h2] at h
              | some v2 =>
                rcases v2 with ⟨a2, dp2, st2⟩
                simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                simp [checkDirect, hsf, ih sf (by omega) opp self0 opp h1,
                      ih (r - sf) (by omega) self0 opp onD h2]
        · simp [hsf] at h
      | ifProve _ _ _ | ifProveParam _ _ _ _ | ifProveAndDef _ _ _ _ | ifProveTarget _ _ _ _ =>
        simp [findDirect] at h

/-- **Completeness & Uniqueness of `findDirect` vs `checkDirect`:** -/
theorem findDirect_complete (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} :
    checkDirect G self0 opp cur rem a dp = some st →
    findDirect G self0 opp cur rem = some (a, dp, st) := by
  induction rem using Nat.strongRecOn generalizing self0 opp cur a dp st with
  | ind rem ih =>
    intro h
    cases rem with
    | zero => simp [checkDirect] at h
    | succ r =>
      cases dp with
      | ret a' =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i act
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hcond
          have h1 : act = a := by cases act <;> cases a <;> first | rfl | cases hcond.1
          have h2 : a' = a := by cases a' <;> cases a <;> first | rfl | cases hcond.2
          subst h1; subst h2; simp [findDirect]
        · cases h
      | seqNoop sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, ih r (Nat.lt_succ_self r) self0 opp _ h']
      | burn sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i k body
        split at h <;> try cases h
        rename_i hk
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, hk, ih (r - k) (by omega) self0 opp body h']
      | eqSelfT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i heq
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, heq, ih r (Nat.lt_succ_self r) self0 opp t h']
      | eqSelfF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == self0) = false := by cases hb : (opp == self0) <;> simp [hb] at hne ⊢
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, hfalse, ih r (Nat.lt_succ_self r) self0 opp f h']
      | eqProgT sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i heq
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, heq, ih r (Nat.lt_succ_self r) self0 opp t h']
      | eqProgF sub =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == tgt) = false := by cases hb : (opp == tgt) <;> simp [hb] at hne ⊢
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨st', h', rfl⟩
        simp [findDirect, hfalse, ih r (Nat.lt_succ_self r) self0 opp f h']
      | ifCoinBoth sT sF =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i num bits t f
        cases h1 : checkDirect G self0 opp t r a sT with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp f r a sF with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            have haa : (a == a) = true := by cases a <;> rfl
            simp [findDirect, ih r (Nat.lt_succ_self r) self0 opp t h1,
                  ih r (Nat.lt_succ_self r) self0 opp f h2, haa]
      | ifSimC sOpp sOnC =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .C sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onC (r - sf) a sOnC with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            simp [findDirect, hsf, ih sf (by omega) opp self0 opp h1,
                  ih (r - sf) (by omega) self0 opp onC h2]
      | ifSimD sOpp sOnD =>
        cases cur <;> simp only [checkDirect] at h <;> try cases h
        rename_i sf onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases h1 : checkDirect G opp self0 opp sf .D sOpp with
        | none => simp [h1] at h
        | some st1 =>
          cases h2 : checkDirect G self0 opp onD (r - sf) a sOnD with
          | none => simp [h1, h2] at h
          | some st2 =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            simp [findDirect, hsf, ih sf (by omega) opp self0 opp h1,
                  ih (r - sf) (by omega) self0 opp onD h2]

/-! ### LAYER 0B: `findDefBody` & `searchDef` COMPLETENESS vs `verifyDef` -/

theorem direct_size_le_defProof (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    (dp : DefProof) {d0 : DirectProof} {st0 : Nat} :
    checkDef G self0 opp cur rem dp = true →
    findDirect G self0 opp cur rem = some (.D, d0, st0) →
    d0.size ≤ dp.size := by
  induction rem using Nat.strongRecOn generalizing cur dp d0 st0 with
  | ind rem ih =>
    intro h hdir
    cases dp with
    | direct d' =>
      simp only [checkDef, Option.isSome_iff_exists] at h
      rcases h with ⟨st', hd'⟩
      have heq := findDirect_complete G self0 opp cur rem hd'
      rw [hdir] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, _⟩
      exact Nat.le_refl _
    | seqNoop sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i tag body
      simp only [findDirect] at hdir
      cases hb : findDirect G self0 opp body r with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih r (Nat.lt_succ_self r) body sub h hb
        simp only [DefProof.size, DirectProof.size]; omega
    | burn sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i k body
      split at h <;> try cases h
      rename_i hk
      simp only [findDirect, hk, ↓reduceIte] at hdir
      cases hb : findDirect G self0 opp body (r - k) with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih (r - k) (by omega) body sub h hb
        simp only [DefProof.size, DirectProof.size]; omega
    | eqSelfT sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i t f
      simp only [Bool.and_eq_true] at h
      simp only [findDirect, h.1, ↓reduceIte] at hdir
      cases hb : findDirect G self0 opp t r with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih r (Nat.lt_succ_self r) t sub h.2 hb
        simp only [DefProof.size, DirectProof.size]; omega
    | eqSelfF sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i t f
      simp only [Bool.and_eq_true] at h
      have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at h ⊢
      simp only [findDirect, hf, Bool.false_eq_true, ↓reduceIte] at hdir
      cases hb : findDirect G self0 opp f r with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih r (Nat.lt_succ_self r) f sub h.2 hb
        simp only [DefProof.size, DirectProof.size]; omega
    | eqProgT sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i tgt t f
      simp only [Bool.and_eq_true] at h
      simp only [findDirect, h.1, ↓reduceIte] at hdir
      cases hb : findDirect G self0 opp t r with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih r (Nat.lt_succ_self r) t sub h.2 hb
        simp only [DefProof.size, DirectProof.size]; omega
    | eqProgF sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i tgt t f
      simp only [Bool.and_eq_true] at h
      have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at h ⊢
      simp only [findDirect, hf, Bool.false_eq_true, ↓reduceIte] at hdir
      cases hb : findDirect G self0 opp f r with
      | none => simp [hb] at hdir
      | some v =>
        rcases v with ⟨a', d', st'⟩
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hdir
        rcases hdir with ⟨rfl, rfl, rfl⟩
        have hle := ih r (Nat.lt_succ_self r) f sub h.2 hb
        simp only [DefProof.size, DirectProof.size]; omega
    | refuteSound _ _ =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      all_goals simp [findDirect] at hdir

theorem findDefBody_complete (G : Nat) (self0 opp cur : Prog) (rem : Nat) (dp : DefProof) :
    checkDef G self0 opp cur rem dp = true →
    ∃ dp', findDefBody G self0 opp cur rem = some dp' ∧
      dp'.size ≤ dp.size ∧ checkDef G self0 opp cur rem dp' = true := by
  induction rem using Nat.strongRecOn generalizing cur dp with
  | ind rem ih =>
    intro h
    unfold findDefBody
    cases hdir : findDirect G self0 opp cur rem with
    | some v =>
      rcases v with ⟨a0, d0, st0⟩
      cases a0 with
      | D =>
        have hvalid := findDirect_emits_valid G self0 opp cur rem hdir
        have hle := direct_size_le_defProof G self0 opp cur rem dp h hdir
        exact ⟨.direct d0, rfl, hle, by simp [checkDef, hvalid]⟩
      | C =>
        cases dp with
        | direct d' =>
          simp only [checkDef, Option.isSome_iff_exists] at h
          rcases h with ⟨st', hd'⟩
          have heq := findDirect_complete G self0 opp cur rem hd'
          rw [hdir] at heq; cases heq
        | seqNoop sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          rcases ih r (Nat.lt_succ_self r) _ sub h with ⟨dp', h1, h2, h3⟩
          exact ⟨.seqNoop dp', by simp [h1], by simp [DefProof.size]; omega, by simp [checkDef, h3]⟩
        | burn sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          rename_i k body
          split at h <;> try cases h
          rename_i hk
          rcases ih (r - k) (by omega) body sub h with ⟨dp', h1, h2, h3⟩
          exact ⟨.burn dp', by simp [hk, h1], by simp [DefProof.size]; omega, by simp [checkDef, hk, h3]⟩
        | eqSelfT sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          simp only [Bool.and_eq_true] at h
          rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
          exact ⟨.eqSelfT dp', by simp [h.1, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
        | eqSelfF sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          simp only [Bool.and_eq_true] at h
          have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at h ⊢
          rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
          exact ⟨.eqSelfF dp', by simp [hf, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
        | eqProgT sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          simp only [Bool.and_eq_true] at h
          rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
          exact ⟨.eqProgT dp', by simp [h.1, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
        | eqProgF sub =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          rename_i tgt t f
          simp only [Bool.and_eq_true] at h
          have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at h ⊢
          rcases ih r (Nat.lt_succ_self r) f sub h.2 with ⟨dp', h1, h2, h3⟩
          exact ⟨.eqProgF dp', by simp [hf, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
        | refuteSound _ _ =>
          cases rem with | zero => simp [checkDef] at h | succ r =>
          cases cur <;> simp only [checkDef] at h <;> try cases h
          all_goals simp [findDirect] at hdir
    | none =>
      cases dp with
      | direct d' =>
        simp only [checkDef, Option.isSome_iff_exists] at h
        rcases h with ⟨st', hd'⟩
        have heq := findDirect_complete G self0 opp cur rem hd'
        rw [hdir] at heq; cases heq
      | seqNoop sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        rcases ih r (Nat.lt_succ_self r) _ sub h with ⟨dp', h1, h2, h3⟩
        exact ⟨.seqNoop dp', by simp [h1], by simp [DefProof.size]; omega, by simp [checkDef, h3]⟩
      | burn sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        rename_i k body
        split at h <;> try cases h
        rename_i hk
        rcases ih (r - k) (by omega) body sub h with ⟨dp', h1, h2, h3⟩
        exact ⟨.burn dp', by simp [hk, h1], by simp [DefProof.size]; omega, by simp [checkDef, hk, h3]⟩
      | eqSelfT sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        simp only [Bool.and_eq_true] at h
        rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
        exact ⟨.eqSelfT dp', by simp [h.1, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
      | eqSelfF sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        simp only [Bool.and_eq_true] at h
        have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at h ⊢
        rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
        exact ⟨.eqSelfF dp', by simp [hf, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
      | eqProgT sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        simp only [Bool.and_eq_true] at h
        rcases ih r (Nat.lt_succ_self r) _ sub h.2 with ⟨dp', h1, h2, h3⟩
        exact ⟨.eqProgT dp', by simp [h.1, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
      | eqProgF sub =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        rename_i tgt t f
        simp only [Bool.and_eq_true] at h
        have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at h ⊢
        rcases ih r (Nat.lt_succ_self r) f sub h.2 with ⟨dp', h1, h2, h3⟩
        exact ⟨.eqProgF dp', by simp [hf, h1], by simp [DefProof.size]; omega, by simp [checkDef, h.1, h3]⟩
      | refuteSound dpO dpE =>
        cases rem with | zero => simp [checkDef] at h | succ r =>
        cases cur <;> simp only [checkDef] at h <;> try cases h
        all_goals
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
          rcases h with ⟨⟨stO, hO⟩, ⟨stE, hE⟩⟩
          have h1 := findDirect_complete G opp self0 opp G hO
          have h2 := findDirect_complete G self0 opp _ r hE
          exact ⟨.refuteSound dpO dpE, by simp [h1, h2], Nat.le_refl _,
                 by simp [checkDef, hO, hE]⟩

theorem searchDef_complete (bound G : Nat) (p q : Prog) (dp : DefProof) :
    verifyDef bound G p q dp = true →
    ∃ dp', searchDef bound p q G = some dp' ∧ verifyDef bound G p q dp' = true := by
  intro hv
  simp only [verifyDef, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases findDefBody_complete G p q p G dp hv.2 with ⟨dp', hfind, hle, hchk⟩
  have hv' : verifyDef bound G p q dp' = true := by
    simp only [verifyDef, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_trans hle hv.1, hchk⟩
  exact ⟨dp', by simp [searchDef, hfind, hv'], hv'⟩

theorem searchDef_emits_verified (bound G : Nat) (p q : Prog) (dp : DefProof) :
    searchDef bound p q G = some dp → verifyDef bound G p q dp = true := by
  intro h
  unfold searchDef at h
  cases hf : findDefBody G p q p G with
  | none => simp [hf] at h
  | some d =>
    simp only [hf] at h
    split at h
    · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
    · cases h

/-! ### LAYER 0C & 0D: `checkCond` / `checkSimCond` COMPLETENESS, DISJOINTNESS & SOUNDNESS -/

theorem findCondCoopBody_complete (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    (cp : CondProof) {rb st : Nat} :
    checkCond G self0 opp cur rem cp = some (rb, st) →
    ∃ cp', findCondCoopBody G self0 opp cur rem = some (rb, st, cp') ∧
      cp'.size = cp.size ∧ checkCond G self0 opp cur rem cp' = some (rb, st) := by
  induction rem using Nat.strongRecOn generalizing cur cp rb st with
  | ind rem ih =>
    intro h
    cases rem with
    | zero => simp [checkCond] at h
    | succ r =>
      cases cp with
      | seqNoop sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i tag body
        cases hc : checkCond G self0 opp body r sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih r (Nat.lt_succ_self r) body sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.seqNoop cp', by simp [findCondCoopBody, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, hchk]⟩
      | burn sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i k body
        split at h <;> try cases h
        rename_i hk
        cases hc : checkCond G self0 opp body (r - k) sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih (r - k) (by omega) body sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.burn cp', by simp [findCondCoopBody, hk, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, hk, hchk]⟩
      | eqSelfT sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i heq
        cases hc : checkCond G self0 opp t r sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih r (Nat.lt_succ_self r) t sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.eqSelfT cp', by simp [findCondCoopBody, heq, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, heq, hchk]⟩
      | eqSelfF sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at hne ⊢
        cases hc : checkCond G self0 opp f r sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih r (Nat.lt_succ_self r) f sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.eqSelfF cp', by simp [findCondCoopBody, hfalse, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, hne, hchk]⟩
      | eqProgT sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i heq
        cases hc : checkCond G self0 opp t r sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih r (Nat.lt_succ_self r) t sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.eqProgT cp', by simp [findCondCoopBody, heq, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, heq, hchk]⟩
      | eqProgF sub =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i tgt t f
        split at h <;> try cases h
        rename_i hne
        have hfalse : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at hne ⊢
        cases hc : checkCond G self0 opp f r sub with
        | none => simp [hc] at h
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih r (Nat.lt_succ_self r) f sub hc with ⟨cp', hf, hsz, hchk⟩
          exact ⟨.eqProgF cp', by simp [findCondCoopBody, hfalse, hf], by simp [CondProof.size, hsz],
                 by simp [checkCond, hne, hchk]⟩
      | ifProve dpT =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i b t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at h
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hf := findDirect_complete G self0 opp t r hd
          exact ⟨.ifProve dpT, by simp [findCondCoopBody, hf], rfl, by simp [checkCond, hd]⟩
      | ifProveParam dpT =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i k alpha t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at h
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hf := findDirect_complete G self0 opp t r hd
          exact ⟨.ifProveParam dpT, by simp [findCondCoopBody, hf], rfl, by simp [checkCond, hd]⟩
      | ifProveAndDef defP dpT =>
        cases cur <;> simp only [checkCond] at h <;> try cases h
        rename_i bC bD t f
        split at h <;> try cases h
        rename_i hdef
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at h
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases searchDef_complete bD G opp defectBot defP hdef with ⟨defP', hsd, hvd'⟩
          have hf := findDirect_complete G self0 opp t r hd
          exact ⟨.ifProveAndDef defP' dpT, by simp [findCondCoopBody, hsd, hf],
                 by simp [CondProof.size], by simp [checkCond, hvd', hd]⟩

theorem findSimCondBody_complete (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    (sp : SimCondProof) {sf : Nat} :
    checkSimCond G self0 opp cur rem sp = some sf →
    findSimCondBody G self0 opp cur rem = some (sf, sp) := by
  induction rem using Nat.strongRecOn generalizing cur sp sf with
  | ind rem ih =>
    intro h
    cases rem with
    | zero => simp [checkSimCond] at h
    | succ r =>
      cases sp with
      | seqNoop sub =>
        cases cur <;> simp only [checkSimCond] at h <;> try cases h
        simp [findSimCondBody, ih r (Nat.lt_succ_self r) _ sub h]
      | burn sub =>
        cases cur <;> simp only [checkSimCond] at h <;> try cases h
        rename_i k body
        split at h <;> try cases h
        rename_i hk
        simp [findSimCondBody, hk, ih (r - k) (by omega) body sub h]
      | ifCoin dpT sE =>
        cases cur <;> simp only [checkSimCond] at h <;> try cases h
        rename_i num bits t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at h
        | some stT =>
          cases hs : checkSimCond G self0 opp f r sE with
          | none => simp [hd, hs] at h
          | some sf' =>
            simp only [hd, hs, Option.some.injEq] at h; subst h
            simp [findSimCondBody, findDirect_complete G self0 opp t r hd,
                  ih r (Nat.lt_succ_self r) f sE hs]
      | ifSim dpC =>
        cases cur <;> simp only [checkSimCond] at h <;> try cases h
        rename_i subFuel onC onD onTO
        split at h <;> try cases h
        rename_i hsf
        cases hd : checkDirect G self0 opp onC (r - subFuel) .C dpC with
        | none => simp [hd] at h
        | some stC =>
          simp only [hd, Option.some.injEq] at h; subst h
          simp [findSimCondBody, hsf, findDirect_complete G self0 opp onC (r - subFuel) hd]

theorem findDirect_disjoint_checkCond_any (G : Nat) (self0 opp cur : Prog) (rem1 rem2 : Nat)
    {a : Action} {dp : DirectProof} {st : Nat} {cp : CondProof} {rb stC : Nat} :
    findDirect G self0 opp cur rem1 = some (a, dp, st) →
    checkCond G self0 opp cur rem2 cp = some (rb, stC) →
    False := by
  induction cur generalizing rem1 rem2 a dp st cp rb stC with
  | ret _ | ifSim _ _ _ _ | ifCoin _ _ _ _ | ifProveTarget _ _ _ _ =>
    intro _ hc; cases rem2 <;> cases cp <;> simp [checkCond] at hc
  | ifProve _ _ _ | ifProveParam _ _ _ _ | ifProveAndDef _ _ _ _ =>
    intro hd _; cases rem1 <;> simp [findDirect] at hd
  | seqNoop tag body ih =>
    intro hd hc
    cases rem1 with | zero => simp [findDirect] at hd | succ r1 =>
    cases rem2 with | zero => simp [checkCond] at hc | succ r2 =>
    cases cp <;> simp only [checkCond] at hc <;> try cases hc
    rename_i sub
    simp only [findDirect] at hd
    cases hd' : findDirect G self0 opp body r1 with
    | none => simp [hd'] at hd
    | some v1 =>
      rcases v1 with ⟨a1, dp1, st1⟩
      cases hc' : checkCond G self0 opp body r2 sub with
      | none => simp [hc'] at hc
      | some v2 => rcases v2 with ⟨rb2, st2⟩; exact ih r1 r2 hd' hc'
  | burn k body ih =>
    intro hd hc
    cases rem1 with | zero => simp [findDirect] at hd | succ r1 =>
    cases rem2 with | zero => simp [checkCond] at hc | succ r2 =>
    cases cp <;> simp only [checkCond] at hc <;> try cases hc
    rename_i sub
    simp only [findDirect] at hd
    split at hd <;> try cases hd
    split at hc <;> try cases hc
    cases hd' : findDirect G self0 opp body (r1 - k) with
    | none => simp [hd'] at hd
    | some v1 =>
      rcases v1 with ⟨a1, dp1, st1⟩
      cases hc' : checkCond G self0 opp body (r2 - k) sub with
      | none => simp [hc'] at hc
      | some v2 => rcases v2 with ⟨rb2, st2⟩; exact ih (r1 - k) (r2 - k) hd' hc'
  | eqSelf t f iht ihf =>
    intro hd hc
    cases rem1 with | zero => simp [findDirect] at hd | succ r1 =>
    cases rem2 with | zero => simp [checkCond] at hc | succ r2 =>
    cases cp <;> simp only [checkCond] at hc <;> try cases hc
    · rename_i sub
      split at hc <;> try cases hc
      rename_i heq
      simp only [findDirect, heq, ↓reduceIte] at hd
      cases hd' : findDirect G self0 opp t r1 with
      | none => simp [hd'] at hd
      | some v1 =>
        rcases v1 with ⟨a1, dp1, st1⟩
        cases hc' : checkCond G self0 opp t r2 sub with
        | none => simp [hc'] at hc
        | some v2 => rcases v2 with ⟨rb2, st2⟩; exact iht r1 r2 hd' hc'
    · rename_i sub
      split at hc <;> try cases hc
      rename_i hne
      have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at hne ⊢
      simp only [findDirect, hf, Bool.false_eq_true, ↓reduceIte] at hd
      cases hd' : findDirect G self0 opp f r1 with
      | none => simp [hd'] at hd
      | some v1 =>
        rcases v1 with ⟨a1, dp1, st1⟩
        cases hc' : checkCond G self0 opp f r2 sub with
        | none => simp [hc'] at hc
        | some v2 => rcases v2 with ⟨rb2, st2⟩; exact ihf r1 r2 hd' hc'
  | eqProg tgt t f _ iht ihf =>
    intro hd hc
    cases rem1 with | zero => simp [findDirect] at hd | succ r1 =>
    cases rem2 with | zero => simp [checkCond] at hc | succ r2 =>
    cases cp <;> simp only [checkCond] at hc <;> try cases hc
    · rename_i sub
      split at hc <;> try cases hc
      rename_i heq
      simp only [findDirect, heq, ↓reduceIte] at hd
      cases hd' : findDirect G self0 opp t r1 with
      | none => simp [hd'] at hd
      | some v1 =>
        rcases v1 with ⟨a1, dp1, st1⟩
        cases hc' : checkCond G self0 opp t r2 sub with
        | none => simp [hc'] at hc
        | some v2 => rcases v2 with ⟨rb2, st2⟩; exact iht r1 r2 hd' hc'
    · rename_i sub
      split at hc <;> try cases hc
      rename_i hne
      have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at hne ⊢
      simp only [findDirect, hf, Bool.false_eq_true, ↓reduceIte] at hd
      cases hd' : findDirect G self0 opp f r1 with
      | none => simp [hd'] at hd
      | some v1 =>
        rcases v1 with ⟨a1, dp1, st1⟩
        cases hc' : checkCond G self0 opp f r2 sub with
        | none => simp [hc'] at hc
        | some v2 => rcases v2 with ⟨rb2, st2⟩; exact ihf r1 r2 hd' hc'

theorem checkSimCond_disjoint_findCondCoop (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {sp : SimCondProof} {sf rb stC : Nat} {cp : CondProof} :
    checkSimCond G self0 opp cur rem sp = some sf →
    findCondCoopBody G self0 opp cur rem = some (rb, stC, cp) →
    False := by
  induction cur generalizing rem sp sf rb stC cp with
  | ret _ | eqSelf _ _ | eqProg _ _ _ | ifProve _ _ _ | ifProveParam _ _ _ _
    | ifProveAndDef _ _ _ _ | ifProveTarget _ _ _ _ =>
    intro hs _; cases rem <;> cases sp <;> simp [checkSimCond] at hs
  | ifSim _ _ _ _ | ifCoin _ _ _ _ =>
    intro _ hc; cases rem <;> simp [findCondCoopBody] at hc
  | seqNoop tag body ih =>
    intro hs hc
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    simp only [findCondCoopBody] at hc
    cases hc' : findCondCoopBody G self0 opp body r with
    | none => simp [hc'] at hc
    | some v => rcases v with ⟨rb', st', cp'⟩; exact ih r hs hc'
  | burn k body ih =>
    intro hs hc
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    simp only [findCondCoopBody] at hc
    split at hs <;> try cases hs
    rename_i hk
    simp only [hk, ↓reduceIte] at hc
    cases hc' : findCondCoopBody G self0 opp body (r - k) with
    | none => simp [hc'] at hc
    | some v => rcases v with ⟨rb', st', cp'⟩; exact ih (r - k) hs hc'

theorem findDirect_none_of_simCond_and_opp_cond (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {sp : SimCondProof} {sf : Nat} {cpQ : CondProof} {bQ stQ : Nat} :
    checkSimCond G self0 opp cur rem sp = some sf →
    checkCond G opp self0 opp G cpQ = some (bQ, stQ) →
    findDirect G self0 opp cur rem = none := by
  induction cur generalizing rem sp sf with
  | ret _ | eqSelf _ _ | eqProg _ _ _ | ifProve _ _ _ | ifProveParam _ _ _ _
    | ifProveAndDef _ _ _ _ | ifProveTarget _ _ _ _ =>
    intro hs _; cases rem <;> cases sp <;> simp [checkSimCond] at hs
  | seqNoop tag body ih =>
    intro hs hcQ
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    simp [findDirect, ih r hs hcQ]
  | burn k body ih =>
    intro hs hcQ
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    split at hs <;> try cases hs
    rename_i hk
    simp [findDirect, hk, ih (r - k) hs hcQ]
  | ifCoin num bits t f _ ihf =>
    intro hs hcQ
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    rename_i dpT sE
    cases hdT : checkDirect G self0 opp t r .C dpT with
    | none => simp [hdT] at hs
    | some _ =>
      cases hsE : checkSimCond G self0 opp f r sE with
      | none => simp [hdT, hsE] at hs
      | some sf' =>
        have hnone := ihf r hsE hcQ
        simp [findDirect, hnone]
  | ifSim subFuel onC onD onTO _ _ _ =>
    intro hs hcQ
    cases rem with | zero => simp [checkSimCond] at hs | succ r =>
    cases sp <;> simp only [checkSimCond] at hs <;> try cases hs
    split at hs <;> try cases hs
    rename_i hsf
    have hnoneOpp : findDirect G opp self0 opp subFuel = none := by
      cases h : findDirect G opp self0 opp subFuel with
      | none => rfl
      | some v =>
        rcases v with ⟨a', dp', st'⟩
        exact absurd hcQ (fun hc => findDirect_disjoint_checkCond_any G opp self0 opp subFuel G h hc)
    simp [findDirect, hsf, hnoneOpp]

/-- **MAIN KERNEL THEOREM 1A (Prover Emits Verified Proofs):** -/
theorem searchCoop_emits_verified (bound G : Nat) (p q : Prog) (π : ProofTerm) :
    searchCoop bound p q G = some π → verifyProof bound G p q π = true := by
  intro h
  unfold searchCoop at h
  cases hd : findDirect G p q p G with
  | some v =>
    rcases v with ⟨a, dp, st⟩
    cases a with
    | C =>
      simp only [hd] at h
      split at h
      · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
      · cases h
    | D =>
      simp only [hd] at h
      cases hP : findCondCoop p q G with
      | some vP =>
        cases hQ : findCondCoop q p G with
        | some vQ =>
          simp only [hP, hQ] at h; split at h
          · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
          · cases h
        | none =>
          simp only [hP, hQ] at h
          cases hS : findSimCond p q G <;> simp [hS] at h
      | none =>
        simp only [hP] at h
        cases hS : findSimCond p q G with
        | none => simp [hS] at h
        | some vS =>
          cases hQ : findCondCoop q p G with
          | none => simp [hS, hQ] at h
          | some vQ =>
            simp only [hS, hQ] at h; split at h
            · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
            · cases h
  | none =>
    simp only [hd] at h
    cases hP : findCondCoop p q G with
    | some vP =>
      cases hQ : findCondCoop q p G with
      | some vQ =>
        simp only [hP, hQ] at h; split at h
        · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
        · cases h
      | none =>
        simp only [hP, hQ] at h
        cases hS : findSimCond p q G <;> simp [hS] at h
    | none =>
      simp only [hP] at h
      cases hS : findSimCond p q G with
      | none => simp [hS] at h
      | some vS =>
        cases hQ : findCondCoop q p G with
        | none => simp [hS, hQ] at h
        | some vQ =>
          simp only [hS, hQ] at h; split at h
          · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
          · cases h

/-- **MAIN KERNEL THEOREM 1B (Completeness of `searchCoop` w.r.t. Independent `verifyProof`):** -/
theorem searchCoop_complete (bound G : Nat) (p q : Prog) (π : ProofTerm) :
    verifyProof bound G p q π = true →
    ∃ π', searchCoop bound p q G = some π' ∧ verifyProof bound G p q π' = true := by
  intro hv
  unfold verifyProof at hv
  split at hv <;> try cases hv
  rename_i hsz
  cases π with
  | direct dp =>
    simp only [Option.isSome_iff_exists] at hv
    rcases hv with ⟨st, hd⟩
    have hfd := findDirect_complete G p q p G hd
    have hv' : verifyProof bound G p q (.direct dp) = true := by
      simp [verifyProof, hsz, hd]
    exact ⟨.direct dp, by simp [searchCoop, hfd, hv'], hv'⟩
  | lobMutual cpP cpQ =>
    cases hP : checkCond G p q p G cpP with
    | none => simp [hP] at hv
    | some vP =>
      rcases vP with ⟨bP, stP⟩
      cases hQ : checkCond G q p q G cpQ with
      | none => simp [hP, hQ] at hv
      | some vQ =>
        rcases vQ with ⟨bQ, stQ⟩
        simp only [hP, hQ, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hfdNone : findDirect G p q p G = none := by
          cases h : findDirect G p q p G with
          | none => rfl
          | some v => rcases v with ⟨a', dp', st'⟩; exact absurd hP (fun hc => findDirect_disjoint_checkCond_any G p q p G G h hc)
        rcases findCondCoopBody_complete G p q p G cpP hP with ⟨cpP', hfP, hszP, hchkP⟩
        rcases findCondCoopBody_complete G q p q G cpQ hQ with ⟨cpQ', hfQ, hszQ, hchkQ⟩
        have hsameSz : (ProofTerm.lobMutual cpP' cpQ').size = (ProofTerm.lobMutual cpP cpQ).size := by
          simp [ProofTerm.size, hszP, hszQ]
        have hv' : verifyProof bound G p q (.lobMutual cpP' cpQ') = true := by
          unfold verifyProof
          simp only [hsameSz, hsz, ↓reduceIte, hchkP, hchkQ, Bool.and_eq_true, decide_eq_true_eq]
          exact hv
        exact ⟨.lobMutual cpP' cpQ', by simp [searchCoop, hfdNone, findCondCoop, hfP, hfQ, hv'], hv'⟩
  | lobSim spP cpQ =>
    cases hS : checkSimCond G p q p G spP with
    | none => simp [hS] at hv
    | some sf =>
      cases hQ : checkCond G q p q G cpQ with
      | none => simp [hS, hQ] at hv
      | some vQ =>
        rcases vQ with ⟨bQ, stQ⟩
        simp only [hS, hQ, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hfdNone := findDirect_none_of_simCond_and_opp_cond G p q p G hS hQ
        have hfcNone : findCondCoop p q G = none := by
          cases h : findCondCoop p q G with
          | none => rfl
          | some v => rcases v with ⟨rb', st', cp'⟩; exact absurd h (fun hc => checkSimCond_disjoint_findCondCoop G p q p G hS hc)
        have hfs := findSimCondBody_complete G p q p G spP hS
        rcases findCondCoopBody_complete G q p q G cpQ hQ with ⟨cpQ', hfQ, hszQ, hchkQ⟩
        have hsameSz : (ProofTerm.lobSim spP cpQ').size = (ProofTerm.lobSim spP cpQ).size := by
          simp [ProofTerm.size, hszQ]
        have hv' : verifyProof bound G p q (.lobSim spP cpQ') = true := by
          unfold verifyProof
          simp only [hsameSz, hsz, ↓reduceIte, hS, hchkQ, Bool.and_eq_true, decide_eq_true_eq]
          exact hv
        exact ⟨.lobSim spP cpQ',
               by simp only [searchCoop, hfdNone, hfcNone]; simp [findSimCond, hfs, findCondCoop, hfQ, hv'], hv'⟩

/-- Soundness of `checkCond` given any verified proof for `opp(self0)`. -/
theorem checkCond_sound (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {cp : CondProof} {rb st : Nat} :
    checkCond G self0 opp cur rem cp = some (rb, st) →
    (∃ π, verifyProof rb G opp self0 π = true) →
    ∀ rem', rem' ≥ st → ∀ tape, evalBody G self0 opp cur rem' tape = some .C := by
  induction rem using Nat.strongRecOn generalizing cur cp rb st with
  | ind rem ih =>
    intro hc hπ rem' hrem' tape
    cases rem with
    | zero => simp [checkCond] at hc
    | succ r =>
      cases cp with
      | seqNoop sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i tag body
        cases h : checkCond G self0 opp body r sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody]; exact ih r (Nat.lt_succ_self r) body h hπ r' (by omega) tape
      | burn sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i k body
        split at hc <;> try cases hc
        rename_i hk
        cases h : checkCond G self0 opp body (r - k) sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          have hk' : k ≤ r' := by omega
          simp only [evalBody, hk', ↓reduceIte]
          exact ih (r - k) (by omega) body h hπ (r' - k) (by omega) tape
      | eqSelfT sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i t f
        split at hc <;> try cases hc
        rename_i heq
        cases h : checkCond G self0 opp t r sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, heq, ↓reduceIte]
          exact ih r (Nat.lt_succ_self r) t h hπ r' (by omega) tape
      | eqSelfF sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i t f
        split at hc <;> try cases hc
        rename_i hne
        have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at hne ⊢
        cases h : checkCond G self0 opp f r sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, hf, Bool.false_eq_true, ↓reduceIte]
          exact ih r (Nat.lt_succ_self r) f h hπ r' (by omega) tape
      | eqProgT sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i tgt t f
        split at hc <;> try cases hc
        rename_i heq
        cases h : checkCond G self0 opp t r sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, heq, ↓reduceIte]
          exact ih r (Nat.lt_succ_self r) t h hπ r' (by omega) tape
      | eqProgF sub =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i tgt t f
        split at hc <;> try cases hc
        rename_i hne
        have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at hne ⊢
        cases h : checkCond G self0 opp f r sub with
        | none => simp [h] at hc
        | some v =>
          rcases v with ⟨rb', st'⟩
          simp only [h, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, hf, Bool.false_eq_true, ↓reduceIte]
          exact ih r (Nat.lt_succ_self r) f h hπ r' (by omega) tape
      | ifProve dpT =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i b t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at hc
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          rcases hπ with ⟨π, hvπ⟩
          rcases searchCoop_complete b G opp self0 π hvπ with ⟨π', hsc, hv'⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, hsc, hv', ↓reduceIte]
          exact checkDirect_sound G self0 opp t r hd r' (by omega) tape
      | ifProveParam dpT =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i k alpha t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at hc
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          rcases hπ with ⟨π, hvπ⟩
          rcases searchCoop_complete _ G opp self0 π hvπ with ⟨π', hsc, hv'⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, hsc, hv', ↓reduceIte]
          exact checkDirect_sound G self0 opp t r hd r' (by omega) tape
      | ifProveAndDef defP dpT =>
        cases cur <;> simp only [checkCond] at hc <;> try cases hc
        rename_i bC bD t f
        split at hc <;> try cases hc
        rename_i hdef
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at hc
        | some stT =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          rcases hπ with ⟨π, hvπ⟩
          rcases searchCoop_complete bC G opp self0 π hvπ with ⟨π', hsc, hv'⟩
          rcases searchDef_complete bD G opp defectBot defP hdef with ⟨dp', hsd, hvd'⟩
          cases rem' with | zero => omega | succ r' =>
          simp only [evalBody, hsc, hsd, hv', hvd', Bool.and_self, ↓reduceIte]
          exact checkDirect_sound G self0 opp t r hd r' (by omega) tape

/-- Soundness of `checkSimCond`. -/
theorem checkSimCond_sound (G : Nat) (self0 opp cur : Prog) (rem : Nat)
    {sp : SimCondProof} {sf : Nat} :
    checkSimCond G self0 opp cur rem sp = some sf →
    (∀ tape, evalBody G opp self0 opp sf tape = some .C) →
    ∀ tape, evalBody G self0 opp cur rem tape = some .C := by
  induction rem using Nat.strongRecOn generalizing cur sp sf with
  | ind rem ih =>
    intro hs hopp tape
    cases rem with
    | zero => simp [checkSimCond] at hs
    | succ r =>
      cases sp with
      | seqNoop sub =>
        cases cur <;> simp only [checkSimCond] at hs <;> try cases hs
        simp only [evalBody]; exact ih r (Nat.lt_succ_self r) _ hs hopp tape
      | burn sub =>
        cases cur <;> simp only [checkSimCond] at hs <;> try cases hs
        rename_i k body
        split at hs <;> try cases hs
        rename_i hk
        simp only [evalBody, hk, ↓reduceIte]
        exact ih (r - k) (by omega) body hs hopp tape
      | ifCoin dpT sE =>
        cases cur <;> simp only [checkSimCond] at hs <;> try cases hs
        rename_i num bits t f
        cases hd : checkDirect G self0 opp t r .C dpT with
        | none => simp [hd] at hs
        | some stT =>
          cases hs' : checkSimCond G self0 opp f r sE with
          | none => simp [hd, hs'] at hs
          | some sf' =>
            simp only [hd, hs', Option.some.injEq] at hs; subst hs
            have hstT := checkDirect_steps_le G self0 opp t r hd
            simp only [evalBody]
            split
            · exact checkDirect_sound G self0 opp t r hd r hstT _
            · exact ih r (Nat.lt_succ_self r) f hs' hopp _
      | ifSim dpC =>
        cases cur <;> simp only [checkSimCond] at hs <;> try cases hs
        rename_i subFuel onC onD onTO
        split at hs <;> try cases hs
        rename_i hsf
        cases hd : checkDirect G self0 opp onC (r - subFuel) .C dpC with
        | none => simp [hd] at hs
        | some stC =>
          simp only [hd, Option.some.injEq] at hs; subst hs
          have hstC := checkDirect_steps_le G self0 opp onC (r - subFuel) hd
          have hstCpos := checkDirect_steps_pos G self0 opp onC (r - subFuel) hd
          cases r with | zero => omega | succ r' =>
          have hmin : min subFuel r' = subFuel := Nat.min_eq_left (by omega)
          simp only [evalBody, hmin, hopp tape]
          exact checkDirect_sound G self0 opp onC (r' + 1 - subFuel) hd (r' + 1 - subFuel) hstC tape

/-- **MAIN KERNEL THEOREM 2 (Proof-Carrying Checker Soundness — `PA` Level):**
    For EVERY arbitrary untrusted `π : ProofTerm` accepted by `verifyProof bound G p q π`,
    `eval G p q tape = some .C` holds unconditionally for ALL random tapes `tape`. -/
theorem verifyProof_sound (bound G : Nat) (p q : Prog) (π : ProofTerm) :
    verifyProof bound G p q π = true →
    ∀ tape, eval G p q tape = some .C := by
  intro hv tape
  unfold verifyProof at hv
  split at hv <;> try cases hv
  cases π with
  | direct dp =>
    simp only [Option.isSome_iff_exists] at hv
    rcases hv with ⟨st, hd⟩
    exact checkDirect_sound G p q p G hd G (checkDirect_steps_le G p q p G hd) tape
  | lobMutual cpP cpQ =>
    cases hP : checkCond G p q p G cpP with
    | none => simp [hP] at hv
    | some vP =>
      rcases vP with ⟨bP, stP⟩
      cases hQ : checkCond G q p q G cpQ with
      | none => simp [hP, hQ] at hv
      | some vQ =>
        rcases vQ with ⟨bQ, stQ⟩
        simp only [hP, hQ, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hsymSz : (ProofTerm.lobMutual cpQ cpP).size = (ProofTerm.lobMutual cpP cpQ).size := by
          simp [ProofTerm.size]; omega
        have hsym : verifyProof bP G q p (.lobMutual cpQ cpP) = true := by
          unfold verifyProof
          simp only [hsymSz, hv.1.1.1, ↓reduceIte, hQ, hP, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hv.1.1.2, trivial⟩, hv.2⟩, hv.1.2⟩
        exact checkCond_sound G p q p G hP ⟨.lobMutual cpQ cpP, hsym⟩ G hv.1.2 tape
  | lobSim spP cpQ =>
    cases hS : checkSimCond G p q p G spP with
    | none => simp [hS] at hv
    | some sf =>
      cases hQ : checkCond G q p q G cpQ with
      | none => simp [hS, hQ] at hv
      | some vQ =>
        rcases vQ with ⟨bQ, stQ⟩
        simp only [hS, hQ, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hself : verifyProof bQ G p q (.lobSim spP cpQ) = true := by
          unfold verifyProof
          simp only [hv.1.1, ↓reduceIte, hS, hQ, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨trivial, hv.1.2⟩, hv.2⟩
        have hopp : ∀ t, evalBody G q p q sf t = some .C :=
          checkCond_sound G q p q G hQ ⟨.lobSim spP cpQ, hself⟩ sf hv.1.2
        exact checkSimCond_sound G p q p G hS hopp tape

/-- Corollary: `searchCoop_sound` follows directly from `searchCoop_emits_verified` + `verifyProof_sound`. -/
theorem searchCoop_sound (bound G : Nat) (p q : Prog) (π : ProofTerm) :
    searchCoop bound p q G = some π → ∀ tape, eval G p q tape = some .C :=
  fun h => verifyProof_sound bound G p q π (searchCoop_emits_verified bound G p q π h)

/-- **MAIN KERNEL THEOREM 3 (Proof-Carrying `PA+1` Checker Soundness `verifyDef_sound`):** -/
theorem checkDef_sound (G : Nat) (self0 opp cur : Prog) (rem : Nat) (dp : DefProof) :
    checkDef G self0 opp cur rem dp = true →
    ∀ tape, evalBody G self0 opp cur rem tape = some .D := by
  induction rem using Nat.strongRecOn generalizing cur dp with
  | ind rem ih =>
    intro h tape
    cases dp with
    | direct d =>
      simp only [checkDef, Option.isSome_iff_exists] at h
      rcases h with ⟨st, hd⟩
      exact checkDirect_sound G self0 opp cur rem hd rem (checkDirect_steps_le G self0 opp cur rem hd) tape
    | seqNoop sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      simp only [evalBody]; exact ih r (Nat.lt_succ_self r) _ sub h tape
    | burn sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i k body
      split at h <;> try cases h
      rename_i hk
      simp only [evalBody, hk, ↓reduceIte]; exact ih (r - k) (by omega) body sub h tape
    | eqSelfT sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      simp only [Bool.and_eq_true] at h
      simp only [evalBody, h.1, ↓reduceIte]; exact ih r (Nat.lt_succ_self r) _ sub h.2 tape
    | eqSelfF sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      simp only [Bool.and_eq_true] at h
      have hf : (opp == self0) = false := by cases hx : (opp == self0) <;> simp [hx] at h ⊢
      simp only [evalBody, hf, Bool.false_eq_true, ↓reduceIte]; exact ih r (Nat.lt_succ_self r) _ sub h.2 tape
    | eqProgT sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      simp only [Bool.and_eq_true] at h
      simp only [evalBody, h.1, ↓reduceIte]; exact ih r (Nat.lt_succ_self r) _ sub h.2 tape
    | eqProgF sub =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      rename_i tgt t f
      simp only [Bool.and_eq_true] at h
      have hf : (opp == tgt) = false := by cases hx : (opp == tgt) <;> simp [hx] at h ⊢
      simp only [evalBody, hf, Bool.false_eq_true, ↓reduceIte]; exact ih r (Nat.lt_succ_self r) f sub h.2 tape
    | refuteSound dpO dpE =>
      cases rem with | zero => simp [checkDef] at h | succ r =>
      cases cur <;> simp only [checkDef] at h <;> try cases h
      · rename_i b t f
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
        rcases h with ⟨⟨stO, hO⟩, ⟨stE, hE⟩⟩
        have hoppD : eval G opp self0 tape = some .D :=
          checkDirect_sound G opp self0 opp G hO G (checkDirect_steps_le G opp self0 opp G hO) tape
        have hnone : ∀ π, verifyProof b G opp self0 π = false := fun π => by
          cases hv : verifyProof b G opp self0 π with
          | false => rfl
          | true => have hc := verifyProof_sound b G opp self0 π hv tape; rw [hc] at hoppD; cases hoppD
        simp only [evalBody]
        cases hsc : searchCoop b opp self0 G with
        | none => exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
        | some π =>
          simp only [hnone π, Bool.false_eq_true, ↓reduceIte]
          exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
      · rename_i k alpha t f
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
        rcases h with ⟨⟨stO, hO⟩, ⟨stE, hE⟩⟩
        have hoppD : eval G opp self0 tape = some .D :=
          checkDirect_sound G opp self0 opp G hO G (checkDirect_steps_le G opp self0 opp G hO) tape
        have hnone : ∀ π, verifyProof (k + alpha * (astSize self0 + astSize opp)) G opp self0 π = false := fun π => by
          cases hv : verifyProof _ G opp self0 π with
          | false => rfl
          | true => have hc := verifyProof_sound _ G opp self0 π hv tape; rw [hc] at hoppD; cases hoppD
        simp only [evalBody]
        cases hsc : searchCoop (k + alpha * (astSize self0 + astSize opp)) opp self0 G with
        | none => exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
        | some π =>
          simp only [hnone π, Bool.false_eq_true, ↓reduceIte]
          exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
      · rename_i bC bD t f
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
        rcases h with ⟨⟨stO, hO⟩, ⟨stE, hE⟩⟩
        have hoppD : eval G opp self0 tape = some .D :=
          checkDirect_sound G opp self0 opp G hO G (checkDirect_steps_le G opp self0 opp G hO) tape
        have hnone : ∀ π, verifyProof bC G opp self0 π = false := fun π => by
          cases hv : verifyProof bC G opp self0 π with
          | false => rfl
          | true => have hc := verifyProof_sound bC G opp self0 π hv tape; rw [hc] at hoppD; cases hoppD
        simp only [evalBody]
        cases hsc : searchCoop bC opp self0 G with
        | none => exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
        | some π =>
          cases hsd : searchDef bD opp defectBot G with
          | none => exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape
          | some dp' =>
            simp only [hnone π, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact checkDirect_sound G self0 opp f r hE r (checkDirect_steps_le G self0 opp f r hE) tape

theorem verifyDef_sound (bound G : Nat) (p q : Prog) (dp : DefProof) :
    verifyDef bound G p q dp = true → ∀ tape, eval G p q tape = some .D := by
  intro hv tape
  simp only [verifyDef, Bool.and_eq_true] at hv
  exact checkDef_sound G p q p G dp hv.2 tape

theorem searchDef_sound (bound G : Nat) (p q : Prog) (dp : DefProof) :
    searchDef bound p q G = some dp → ∀ tape, eval G p q tape = some .D :=
  fun h => verifyDef_sound bound G p q dp (searchDef_emits_verified bound G p q dp h)

/-! ### UNIVERSAL UNEXPLOITABILITY & FORGED-PROOF REJECTION THEOREMS -/

/-- No forged `ProofTerm` of any shape can ever fool `verifyProof` into certifying `defectBot`. -/
theorem verifyProof_rejects_forged_defectbot (b G : Nat) (hG : G ≥ 1) (Q : Prog) (π : ProofTerm) :
    verifyProof b G defectBot Q π = false := by
  cases hv : verifyProof b G defectBot Q π with
  | false => rfl
  | true =>
    have hC := verifyProof_sound b G defectBot Q π hv zeroTape
    cases G with | zero => omega | succ r => simp [eval, defectBot, evalBody] at hC

/-- No forged `ProofTerm` of any shape can fool `verifyProof` into certifying `simBot sf`
    against `burn 3 (fairBot 12)` for ANY `sf < 6` and ANY match gas `G ≥ sf + 2`. -/
theorem verifyProof_rejects_forged_gasbomb (b G sf : Nat) (hsf : sf < 6) (hG : G ≥ sf + 2)
    (π : ProofTerm) :
    verifyProof b G (simBot sf) (Prog.burn 3 (fairBot 12)) π = false := by
  cases hv : verifyProof b G (simBot sf) (Prog.burn 3 (fairBot 12)) π with
  | false => rfl
  | true =>
    have hC := verifyProof_sound b G (simBot sf) (Prog.burn 3 (fairBot 12)) π hv zeroTape
    have hinner : evalBody G (Prog.burn 3 (fairBot 12)) (simBot sf) (Prog.burn 3 (fairBot 12)) sf zeroTape = none := by
      match sf, hsf with
      | 0, _ => simp [evalBody]
      | 1, _ => simp [evalBody]
      | 2, _ => simp [evalBody]
      | 3, _ => simp [evalBody]
      | 4, _ => simp [evalBody]
      | 5, _ =>
        simp only [evalBody, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, fairBot]
        cases searchCoop 12 (simBot 5) (Prog.burn 3 (Prog.ifProve 12 (Prog.ret Action.C) (Prog.ret Action.D))) G with
        | none => rfl
        | some π' => simp
    have hD : eval G (simBot sf) (Prog.burn 3 (fairBot 12)) zeroTape = some .D := by
      cases G with | zero => omega | succ r =>
      cases r with | zero => omega | succ r' =>
      have hmin : min sf r' = sf := Nat.min_eq_left (by omega)
      change evalBody (r' + 2) (simBot sf) (Prog.burn 3 (fairBot 12))
        (.ifSim sf (.ret .C) (.ret .D) (.ret .D)) (r' + 2) zeroTape = some .D
      simp only [evalBody, hmin, hinner]
      cases hrem : r' + 1 - sf with
      | zero => omega
      | succ m => simp [evalBody]
    rw [hC] at hD; cases hD

/-- **Theorem 3A (Universal Unexploitability of `FairBot`):** -/
theorem fairbot_unexploitable (b G : Nat) (Q : Prog) (tape : Nat → Bool) :
    eval G (fairBot b) Q tape = some .C → eval G Q (fairBot b) tape = some .C := by
  intro hC
  cases G with | zero => simp [eval, evalBody] at hC | succ r =>
  unfold eval at hC
  change evalBody (r + 1) (fairBot b) Q (.ifProve b (.ret .C) (.ret .D)) (r + 1) tape = some .C at hC
  simp only [evalBody] at hC
  cases hsc : searchCoop b Q (fairBot b) (r + 1) with
  | none => simp only [hsc] at hC; cases r <;> simp [evalBody] at hC
  | some π => exact searchCoop_sound b (r + 1) Q (fairBot b) π hsc tape

/-- **Theorem 3B (Universal Unexploitability of Critch's `ParametricBoundedLobBot`):** -/
theorem param_lob_unexploitable (k alpha G : Nat) (Q : Prog) (tape : Nat → Bool) :
    eval G (paramLobBot k alpha) Q tape = some .C →
    eval G Q (paramLobBot k alpha) tape = some .C := by
  intro hC
  cases G with | zero => simp [eval, evalBody] at hC | succ r =>
  unfold eval at hC
  change evalBody (r + 1) (paramLobBot k alpha) Q (.ifProveParam k alpha (.ret .C) (.ret .D)) (r + 1) tape = some .C at hC
  simp only [evalBody] at hC
  cases hsc : searchCoop (k + alpha * (astSize (paramLobBot k alpha) + astSize Q)) Q (paramLobBot k alpha) (r + 1) with
  | none => simp only [hsc] at hC; cases r <;> simp [evalBody] at hC
  | some π => exact searchCoop_sound _ (r + 1) Q (paramLobBot k alpha) π hsc tape

/-- **Theorem 3C (Universal Unexploitability of `PrudentBot`):** -/
theorem prudentbot_unexploitable (bC bD G : Nat) (Q : Prog) (tape : Nat → Bool) :
    eval G (prudentBot bC bD) Q tape = some .C →
    eval G Q (prudentBot bC bD) tape = some .C := by
  intro hC
  cases G with | zero => simp [eval, evalBody] at hC | succ r =>
  unfold eval at hC
  change evalBody (r + 1) (prudentBot bC bD) Q (.ifProveAndDef bC bD (.ret .C) (.ret .D)) (r + 1) tape = some .C at hC
  simp only [evalBody] at hC
  cases hsc : searchCoop bC Q (prudentBot bC bD) (r + 1) with
  | none => simp only [hsc] at hC; cases r <;> simp [evalBody] at hC
  | some π => exact searchCoop_sound bC (r + 1) Q (prudentBot bC bD) π hsc tape

theorem prudentbot_defects_against_coopbot (bC bD G : Nat) (hG : G ≥ 2) (tape : Nat → Bool) :
    eval G (prudentBot bC bD) coopBot tape = some .D := by
  cases G with | zero => omega | succ r =>
  cases r with | zero => omega | succ r' =>
  have hsdNone : searchDef bD coopBot defectBot (r' + 2) = none := by
    cases h : searchDef bD coopBot defectBot (r' + 2) with
    | none => rfl
    | some dp =>
      have hD := searchDef_sound bD (r' + 2) coopBot defectBot dp h tape
      simp [eval, coopBot, evalBody] at hD
  simp [eval, prudentBot, evalBody, hsdNone]

/-! ### TIGHT TWO-SIDED PHASE-BOUNDARY & IMPOSSIBILITY THEOREMS -/

def padCondProof : Nat → CondProof → CondProof
  | 0, cp => cp
  | n + 1, cp => .seqNoop (padCondProof n cp)

theorem padCondProof_size (L : Nat) (cp : CondProof) :
    (padCondProof L cp).size = L + cp.size := by
  induction L with
  | zero => simp [padCondProof]
  | succ n ih => simp [padCondProof, CondProof.size, ih]; omega

theorem checkCond_pad_fairBot (L b G : Nat) (self0 opp : Prog) (rem : Nat)
    (hrem : rem ≥ L + 2) :
    checkCond G self0 opp (padProg L (fairBot b)) rem (padCondProof L (.ifProve (.ret .C))) =
      some (b, L + 2) := by
  induction L generalizing rem with
  | zero =>
    cases rem with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    simp [padProg, padCondProof, fairBot, checkCond, checkDirect]
  | succ n ih =>
    cases rem with | zero => omega | succ r =>
    simp only [padProg, padCondProof, checkCond]
    rw [ih r (by omega)]

theorem checkCond_pad_paramLobBot (L k alpha G : Nat) (self0 opp : Prog) (rem : Nat)
    (hrem : rem ≥ L + 2) :
    checkCond G self0 opp (padProg L (paramLobBot k alpha)) rem (padCondProof L (.ifProveParam (.ret .C))) =
      some (k + alpha * (astSize self0 + astSize opp), L + 2) := by
  induction L generalizing rem with
  | zero =>
    cases rem with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    simp [padProg, padCondProof, paramLobBot, checkCond, checkDirect]
  | succ n ih =>
    cases rem with | zero => omega | succ r =>
    simp only [padProg, padCondProof, checkCond]
    rw [ih r (by omega)]

theorem findCondCoop_pad_fairBot (L b G : Nat) (self0 opp : Prog) (rem : Nat)
    (hrem : rem ≥ L + 2) :
    findCondCoopBody G self0 opp (padProg L (fairBot b)) rem =
      some (b, L + 2, padCondProof L (.ifProve (.ret .C))) := by
  induction L generalizing rem with
  | zero =>
    cases rem with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    simp [padProg, padCondProof, fairBot, findCondCoopBody, findDirect]
  | succ n ih =>
    cases rem with | zero => omega | succ r =>
    simp only [padProg, padCondProof, findCondCoopBody]
    rw [ih r (by omega)]

theorem findDirect_pad_fairBot (L b G : Nat) (self0 opp : Prog) (rem : Nat) :
    findDirect G self0 opp (padProg L (fairBot b)) rem = none := by
  induction L generalizing rem with
  | zero => cases rem <;> simp [padProg, fairBot, findDirect]
  | succ n ih => cases rem with | zero => simp [padProg, findDirect] | succ r => simp [padProg, findDirect, ih r]

/-- **PHASE BOUNDARY THEOREM A1 (Exact Proof-Length Threshold for Fixed `FairBot_k`):** -/
theorem fairbot_exact_threshold (k G : Nat) (hG : G ≥ 2) (tape : Nat → Bool) :
    eval G (fairBot k) (fairBot k) tape = some .C ↔ k ≥ 8 := by
  let cp0 : CondProof := .ifProve (.ret .C)
  let π0 : ProofTerm := .lobMutual cp0 cp0
  have hchk0 : checkCond G (fairBot k) (fairBot k) (fairBot k) G cp0 = some (k, 2) := by
    simpa [padProg, padCondProof] using checkCond_pad_fairBot 0 k G (fairBot k) (fairBot k) G hG
  have hsz0 : π0.size = 8 := rfl
  have hd : findDirect G (fairBot k) (fairBot k) (fairBot k) G = none := by
    simpa [padProg] using findDirect_pad_fairBot 0 k G (fairBot k) (fairBot k) G
  have hc : findCondCoop (fairBot k) (fairBot k) G = some (k, 2, cp0) := by
    unfold findCondCoop
    simpa [padProg, padCondProof] using findCondCoop_pad_fairBot 0 k G (fairBot k) (fairBot k) G hG
  constructor
  · intro hC
    cases G with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    unfold eval at hC
    change evalBody (r' + 2) (fairBot k) (fairBot k) (.ifProve k (.ret .C) (.ret .D)) (r' + 2) tape = some .C at hC
    simp only [evalBody] at hC
    cases hsc : searchCoop k (fairBot k) (fairBot k) (r' + 2) with
    | none => simp [hsc] at hC
    | some π =>
      unfold searchCoop at hsc
      simp only [hd, hc] at hsc
      split at hsc <;> try cases hsc
      rename_i hv0
      unfold verifyProof at hv0
      split at hv0 <;> try cases hv0
      rename_i hle
      have : π0.size ≤ k := hle
      omega
  · intro hk
    have hle : π0.size ≤ k := by omega
    have hv0 : verifyProof k G (fairBot k) (fairBot k) π0 = true := by
      unfold verifyProof
      simp only [hle, ↓reduceIte]
      change (match checkCond G (fairBot k) (fairBot k) (fairBot k) G cp0,
                    checkCond G (fairBot k) (fairBot k) (fairBot k) G cp0 with
        | some (bP, stP), some (bQ, stQ) =>
            π0.size ≤ bP && π0.size ≤ bQ && stP ≤ G && stQ ≤ G
        | _, _ => false) = true
      simp only [hchk0, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hle, hle⟩, hG⟩, hG⟩
    exact verifyProof_sound k G (fairBot k) (fairBot k) π0 hv0 tape

/-- **PHASE BOUNDARY THEOREM A2 (Impossibility for Fixed-Budget `FairBot_k`):** -/
theorem fixed_fairbot_impossibility (k G : Nat) (hG : G ≥ k + 3) (tape : Nat → Bool) :
    let Q := padProg (k + 1) (fairBot (k + 20))
    eval G (fairBot k) Q tape = some .D ∧ eval G Q (fairBot k) tape = some .D := by
  intro Q
  have hdQ : findDirect G Q (fairBot k) Q G = none := findDirect_pad_fairBot (k + 1) (k + 20) G Q (fairBot k) G
  have hdF : findDirect G (fairBot k) Q (fairBot k) G = none := by
    simpa [padProg] using findDirect_pad_fairBot 0 k G (fairBot k) Q G
  have hcQ : findCondCoop Q (fairBot k) G = some (k + 20, k + 3, padCondProof (k + 1) (.ifProve (.ret .C))) := by
    unfold findCondCoop
    simpa [Nat.add_assoc] using findCondCoop_pad_fairBot (k + 1) (k + 20) G Q (fairBot k) G (by omega)
  have hcF : findCondCoop (fairBot k) Q G = some (k, 2, .ifProve (.ret .C)) := by
    unfold findCondCoop
    simpa [padProg, padCondProof] using findCondCoop_pad_fairBot 0 k G (fairBot k) Q G (by omega)
  have hszPad : (padCondProof (k + 1) (.ifProve (.ret .C))).size = k + 3 := by
    rw [padCondProof_size]; rfl
  have hscF : searchCoop k Q (fairBot k) G = none := by
    unfold searchCoop
    simp only [hdQ, hcQ, hcF]
    split
    · rename_i hv; exfalso
      unfold verifyProof at hv; split at hv <;> try cases hv
      rename_i hle; simp only [ProofTerm.size, cDiag, hszPad, CondProof.size, DirectProof.size] at hle; omega
    · rfl
  have hscQ : searchCoop (k + 20) (fairBot k) Q G = none := by
    unfold searchCoop
    simp only [hdF, hcF, hcQ]
    split
    · rename_i hv; exfalso
      unfold verifyProof at hv; split at hv <;> try cases hv
      have hchkF : checkCond G (fairBot k) Q (fairBot k) G (.ifProve (.ret .C)) = some (k, 2) := by
        simpa [padProg, padCondProof] using checkCond_pad_fairBot 0 k G (fairBot k) Q G (by omega)
      have hchkQ : checkCond G Q (fairBot k) Q G (padCondProof (k + 1) (.ifProve (.ret .C))) = some (k + 20, k + 3) := by
        simpa [Nat.add_assoc] using checkCond_pad_fairBot (k + 1) (k + 20) G Q (fairBot k) G (by omega)
      simp only [hchkF, hchkQ, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := hv.1.1.1
      simp only [ProofTerm.size, cDiag, hszPad, CondProof.size, DirectProof.size] at h1; omega
    · rfl
  constructor
  · cases G with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    unfold eval
    change evalBody (r' + 2) (fairBot k) Q (.ifProve k (.ret .C) (.ret .D)) (r' + 2) tape = some .D
    simp only [evalBody]
    change (match searchCoop k Q (fairBot k) (r' + 2) with
      | some π => if verifyProof k (r' + 2) Q (fairBot k) π then some Action.C else some Action.D
      | none => some Action.D) = some Action.D
    rw [hscF]
  · have hpad : ∀ L rem, rem ≥ L + 2 →
        evalBody G Q (fairBot k) (padProg L (fairBot (k + 20))) rem tape = some .D := by
      intro L; induction L with
      | zero =>
        intro rem hrem
        cases rem with | zero => omega | succ r =>
        cases r with | zero => omega | succ r' =>
        simp only [padProg, fairBot, evalBody]
        change (match searchCoop (k + 20) (fairBot k) Q G with
          | some π => if verifyProof (k + 20) G (fairBot k) Q π then some Action.C else some Action.D
          | none => some Action.D) = some Action.D
        rw [hscQ]
      | succ n ih =>
        intro rem hrem
        cases rem with | zero => omega | succ r =>
        simp only [padProg, evalBody]; exact ih r (by omega)
    exact hpad (k + 1) G hG

/-- **PHASE BOUNDARY THEOREM A3 (Universal Padding-Invariant Cooperation of Critch's `ParametricBoundedLobBot`):** -/
theorem param_lob_universal_padding (L₁ L₂ G : Nat)
    (hG1 : G ≥ L₁ + 2) (hG2 : G ≥ L₂ + 2) (tape : Nat → Bool) :
    let P := padProg L₁ (paramLobBot 2 1)
    let Q := padProg L₂ (paramLobBot 2 1)
    eval G P Q tape = some .C ∧ eval G Q P tape = some .C := by
  intro P Q
  let cpP := padCondProof L₁ (.ifProveParam (.ret .C))
  let cpQ := padCondProof L₂ (.ifProveParam (.ret .C))
  have hszP : astSize P = L₁ + 3 := by change astSize (padProg L₁ (paramLobBot 2 1)) = L₁ + 3; rw [astSize_padProg]; rfl
  have hszQ : astSize Q = L₂ + 3 := by change astSize (padProg L₂ (paramLobBot 2 1)) = L₂ + 3; rw [astSize_padProg]; rfl
  have hcpP : cpP.size = L₁ + 2 := by rw [padCondProof_size]; rfl
  have hcpQ : cpQ.size = L₂ + 2 := by rw [padCondProof_size]; rfl
  have hchkP : checkCond G P Q P G cpP = some (2 + 1 * (astSize P + astSize Q), L₁ + 2) :=
    checkCond_pad_paramLobBot L₁ 2 1 G P Q G hG1
  have hchkQ : checkCond G Q P Q G cpQ = some (2 + 1 * (astSize Q + astSize P), L₂ + 2) :=
    checkCond_pad_paramLobBot L₂ 2 1 G Q P G hG2
  have hleP : (ProofTerm.lobMutual cpP cpQ).size ≤ 2 + 1 * (astSize P + astSize Q) := by
    simp [ProofTerm.size, cDiag, hcpP, hcpQ, hszP, hszQ]; omega
  have hlePQ : (ProofTerm.lobMutual cpP cpQ).size ≤ 2 + 1 * (astSize Q + astSize P) := by
    simp [ProofTerm.size, cDiag, hcpP, hcpQ, hszP, hszQ]; omega
  have hleQ : (ProofTerm.lobMutual cpQ cpP).size ≤ 2 + 1 * (astSize Q + astSize P) := by
    simp [ProofTerm.size, cDiag, hcpP, hcpQ, hszP, hszQ]; omega
  have hleQP : (ProofTerm.lobMutual cpQ cpP).size ≤ 2 + 1 * (astSize P + astSize Q) := by
    simp [ProofTerm.size, cDiag, hcpP, hcpQ, hszP, hszQ]; omega
  have hvP : verifyProof (2 + 1 * (astSize P + astSize Q)) G P Q (.lobMutual cpP cpQ) = true := by
    unfold verifyProof
    simp only [hleP, ↓reduceIte, hchkP, hchkQ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, hlePQ⟩, hG1⟩, hG2⟩
  have hvQ : verifyProof (2 + 1 * (astSize Q + astSize P)) G Q P (.lobMutual cpQ cpP) = true := by
    unfold verifyProof
    simp only [hleQ, ↓reduceIte, hchkQ, hchkP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨trivial, hleQP⟩, hG2⟩, hG1⟩
  exact ⟨verifyProof_sound _ G P Q _ hvP tape, verifyProof_sound _ G Q P _ hvQ tape⟩

/-- **PHASE BOUNDARY THEOREM B1 (Cross-Paradigm `(FairBot, ε-GFB)` Gas-Cliff Theorem):** -/
theorem fairbot_egfb_gas_cliff (bound num bits subFuel G : Nat)
    (hb : bound ≥ 9) (hG : G ≥ subFuel + 4) (tape : Nat → Bool) :
    let FB := fairBot bound
    let E := epsilonGFB num bits subFuel
    (subFuel ≥ 2 → eval G FB E tape = some .C ∧ eval G E FB tape = some .C) ∧
    (subFuel < 2 → eval G FB E tape = some .D) := by
  intro FB E
  let spE : SimCondProof := .ifCoin (.ret .C) (.ifSim (.ret .C))
  let cpFB : CondProof := .ifProve (.ret .C)
  have hchkS : checkSimCond G E FB E G spE = some subFuel := by
    cases G with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    have hsf : subFuel ≤ r' := by omega
    cases hrem : r' - subFuel with
    | zero => omega
    | succ m => simp [E, epsilonGFB, spE, checkSimCond, checkDirect, hsf, hrem]
  have hchkFB : checkCond G FB E FB G cpFB = some (bound, 2) := by
    simpa [padProg, padCondProof, FB] using checkCond_pad_fairBot 0 bound G FB E G (by omega)
  constructor
  · intro hsf2
    have hle : (ProofTerm.lobSim spE cpFB).size ≤ bound := by
      simp [ProofTerm.size, cSim, spE, cpFB, SimCondProof.size, CondProof.size, DirectProof.size]; omega
    have hvE : verifyProof bound G E FB (.lobSim spE cpFB) = true := by
      unfold verifyProof
      simp only [hle, ↓reduceIte, hchkS, hchkFB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, hsf2⟩, by omega⟩
    exact ⟨checkCond_sound G FB E FB G hchkFB ⟨.lobSim spE cpFB, hvE⟩ G (by omega) tape,
           verifyProof_sound bound G E FB (.lobSim spE cpFB) hvE tape⟩
  · intro hsfLow
    have hnone : ∀ π, verifyProof bound G E FB π = false := fun π => by
      cases hv : verifyProof bound G E FB π with
      | false => rfl
      | true =>
        exfalso
        unfold verifyProof at hv
        split at hv <;> try cases hv
        cases π with
        | direct dp =>
          have hdE : findDirect G E FB E G = none :=
            findDirect_none_of_simCond_and_opp_cond G E FB E G hchkS hchkFB
          simp only [Option.isSome_iff_exists] at hv
          rcases hv with ⟨st, hd⟩
          have heq := findDirect_complete G E FB E G hd
          rw [hdE] at heq; cases heq
        | lobMutual cpP _ =>
          cases hP : checkCond G E FB E G cpP with
          | none => simp [hP] at hv
          | some vP =>
            rcases vP with ⟨_, _⟩
            cases G with | zero => omega | succ r =>
            cases cpP <;> simp [E, epsilonGFB, checkCond] at hP
        | lobSim spP cpQ =>
          cases hS' : checkSimCond G E FB E G spP with
          | none => simp [hS'] at hv
          | some sf' =>
            have hsfEq : sf' = subFuel := by
              have h1 := findSimCondBody_complete G E FB E G spP hS'
              have h2 := findSimCondBody_complete G E FB E G spE hchkS
              rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; exact h2.1
            subst hsfEq
            cases hQ' : checkCond G FB E FB G cpQ with
            | none => simp [hS', hQ'] at hv
            | some vQ =>
              rcases vQ with ⟨bQ', stQ'⟩
              have hstEq : stQ' = 2 := by
                rcases findCondCoopBody_complete G FB E FB G cpQ hQ' with ⟨_, h1, _, _⟩
                rcases findCondCoopBody_complete G FB E FB G cpFB hchkFB with ⟨_, h2, _, _⟩
                rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; exact h2.2.1
              subst hstEq
              simp only [hS', hQ', Bool.and_eq_true, decide_eq_true_eq] at hv
              omega
    cases G with | zero => omega | succ r =>
    cases r with | zero => omega | succ r' =>
    unfold eval
    change evalBody (r' + 2) FB E (.ifProve bound (.ret .C) (.ret .D)) (r' + 2) tape = some .D
    simp only [evalBody]
    cases hsc : searchCoop bound E FB (r' + 2) with
    | none => simp
    | some π => simp [hnone π]

/-- **POSITIVE CONTROL WITNESS 1 (Barasz 2014 `JustBot` Exploitability):** -/
theorem justbot_exploited_witness (tape : Nat → Bool) :
    let FB := fairBot 10
    let JB := justBot FB 10
    let Q  := Prog.eqProg FB (.ret .C) (.ret .D)
    eval 20 JB Q tape = some .C ∧ eval 20 Q JB tape = some .D := by
  have heq : (fairBot 10 == fairBot 10) = true := by decide
  have hne : (justBot (fairBot 10) 10 == fairBot 10) = false := by decide
  let dpQ : DirectProof := .eqProgT (.ret .C)
  have hchk : checkDirect 20 (Prog.eqProg (fairBot 10) (.ret .C) (.ret .D)) (fairBot 10)
      (Prog.eqProg (fairBot 10) (.ret .C) (.ret .D)) 20 .C dpQ = some 2 := by
    simp [dpQ, checkDirect, heq]
  have hv : verifyProof 10 20 (Prog.eqProg (fairBot 10) (.ret .C) (.ret .D)) (fairBot 10) (.direct dpQ) = true := by
    simp [verifyProof, ProofTerm.size, dpQ, DirectProof.size, hchk]
  rcases searchCoop_complete 10 20 _ _ (.direct dpQ) hv with ⟨π', hsc, hv'⟩
  constructor
  · change evalBody 20 (justBot (fairBot 10) 10) (Prog.eqProg (fairBot 10) (.ret .C) (.ret .D))
      (.ifProveTarget 10 (fairBot 10) (.ret .C) (.ret .D)) 20 tape = some .C
    simp [evalBody, hsc, hv']
  · change evalBody 20 (Prog.eqProg (fairBot 10) (.ret .C) (.ret .D)) (justBot (fairBot 10) 10)
      (.eqProg (fairBot 10) (.ret .C) (.ret .D)) 20 tape = some .D
    simp [evalBody, hne]

/-- **POSITIVE CONTROL WITNESS 2 (`AsymmetricGasBot` Exploiting Unchecked Naive Simulator-Verifier):** -/
theorem naive_sim_exploited_by_gasbomb (tape : Nat → Bool) :
    let P := Prog.burn 3 (fairBot 12)
    let Q := simBot 2
    (searchCoopNaiveNoGasCheck 12 Q P 20).isSome = true ∧
    searchCoop 12 Q P 20 = none ∧
    eval 20 Q P tape = some .D := by
  have hsQ : findSimCond (simBot 2) (Prog.burn 3 (fairBot 12)) 20 = some (2, .ifSim (.ret .C)) := by
    simp [simBot, findSimCond, findSimCondBody, findDirect]
  have hcP : findCondCoop (Prog.burn 3 (fairBot 12)) (simBot 2) 20 = some (12, 6, .burn (.ifProve (.ret .C))) := by
    simp [fairBot, findCondCoop, findCondCoopBody, findDirect]
  have h1 : (searchCoopNaiveNoGasCheck 12 (simBot 2) (Prog.burn 3 (fairBot 12)) 20).isSome = true := by
    simp [searchCoopNaiveNoGasCheck, hsQ, hcP, ProofTerm.size, cSim, SimCondProof.size, CondProof.size, DirectProof.size]
  have h2 : searchCoop 12 (simBot 2) (Prog.burn 3 (fairBot 12)) 20 = none := by
    cases h : searchCoop 12 (simBot 2) (Prog.burn 3 (fairBot 12)) 20 with
    | none => rfl
    | some π =>
      have hv := searchCoop_emits_verified 12 20 _ _ π h
      have hf := verifyProof_rejects_forged_gasbomb 12 20 2 (by omega) (by omega) π
      rw [hf] at hv; cases hv
  refine ⟨h1, h2, ?_⟩
  change evalBody 20 (simBot 2) (Prog.burn 3 (fairBot 12))
    (.ifSim 2 (.ret .C) (.ret .D) (.ret .D)) 20 tape = some .D
  simp [evalBody]

end OSPE.Soundness
