namespace OSPE.GLModal

/-- Strong induction on `Nat` using only core Lean 4. -/
theorem natStrongInd {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  suffices ∀ k n, n < k → P n from fun n => this (n + 1) n (Nat.lt_succ_self n)
  intro k
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn
    apply step n
    intro m hm
    exact ih m (Nat.lt_of_lt_of_le hm (Nat.lt_succ_iff.mp hn))

/-- Propositional modal formulas in Gödel-Löb provability logic (GL). -/
inductive GLForm where
  | top
  | bot
  | var (id : Nat)
  | neg (f : GLForm)
  | and (f g : GLForm)
  | or (f g : GLForm)
  | imp (f g : GLForm)
  | iff (f g : GLForm)
  | box (f : GLForm)
deriving DecidableEq, Repr

/-- A formula is modalized in variable `v` iff every occurrence of `var v`
    appears strictly inside at least one `box` modality. -/
def modalizedIn (v : Nat) : GLForm → Bool
  | .top | .bot => true
  | .var id => id != v
  | .neg f => modalizedIn v f
  | .and f g | .or f g | .imp f g | .iff f g => modalizedIn v f && modalizedIn v g
  | .box _ => true

/-! ### GENERAL GL KRIPKE FRAMES (Arbitrary Transitive, Conversely Well-Founded Frames) -/

/-- A general Gödel–Löb (GL) Kripke frame `(W, rel)`:
    `rel w' w` means world `w'` is accessible from `w` (`w ≺⁻¹ w'`, i.e., `w'` lies strictly
    below `w` in the accessibility order). Transitivity plus `WellFounded rel` (converse
    well-foundedness, hence automatic irreflexivity) characterizes exact GL Kripke frames
    (Boolos 1993), strictly generalizing linear GL.3 chains. -/
structure GLFrame (W : Type u) where
  rel : W → W → Prop
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  wf : WellFounded rel

/-- Irreflexivity follows directly from converse well-foundedness (`WellFounded rel`). -/
theorem GLFrame.irrefl {W : Type u} (F : GLFrame W) (w : W) : ¬ F.rel w w := by
  apply F.wf.induction w (C := fun x => ¬ F.rel x x)
  intro x ih hxx
  exact ih x hxx hxx

/-- Exact Kripke satisfaction `w ⊨ φ` over an arbitrary GL frame `(W, F)`. -/
def satGL {W : Type u} (F : GLFrame W) (val : Nat → W → Prop) : GLForm → W → Prop
  | .top, _ => True
  | .bot, _ => False
  | .var id, w => val id w
  | .neg f, w => ¬ satGL F val f w
  | .and f g, w => satGL F val f w ∧ satGL F val g w
  | .or f g, w => satGL F val f w ∨ satGL F val g w
  | .imp f g, w => satGL F val f w → satGL F val g w
  | .iff f g, w => satGL F val f w ↔ satGL F val g w
  | .box f, w => ∀ w', F.rel w' w → satGL F val f w'

/-- **Löb's Theorem over Arbitrary GL Kripke Frames:**
    In ANY transitive conversely well-founded frame `(W, F)`, if `□φ → φ` holds
    at every world `w : W`, then `φ` holds at every world `w : W`. -/
theorem gl_lob_theorem {W : Type u} (F : GLFrame W) (val : Nat → W → Prop) (φ : GLForm)
    (h : ∀ w, satGL F val (.imp (.box φ) φ) w) :
    ∀ w, satGL F val φ w := by
  intro w
  apply F.wf.induction w (C := fun x => satGL F val φ x)
  intro x ih
  exact h x ih

/-- Congruence of `satGL` over the reflexive-transitive cone `{u | u = w ∨ F.rel u w}`. -/
theorem satGL_congr_cone {W : Type u} (F : GLFrame W) (φ : GLForm)
    (val₁ val₂ : Nat → W → Prop) (w : W)
    (h : ∀ id u, (u = w ∨ F.rel u w) → (val₁ id u ↔ val₂ id u)) :
    satGL F val₁ φ w ↔ satGL F val₂ φ w := by
  induction φ generalizing w with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | var id => exact h id w (Or.inl rfl)
  | neg f ih => exact not_congr (ih w h)
  | and f g ihf ihg => exact and_congr (ihf w h) (ihg w h)
  | or f g ihf ihg => exact or_congr (ihf w h) (ihg w h)
  | imp f g ihf ihg => exact imp_congr (ihf w h) (ihg w h)
  | iff f g ihf ihg => exact iff_congr (ihf w h) (ihg w h)
  | box f ih =>
    constructor
    · intro h1 w' hw'
      refine (ih w' ?_).mp (h1 w' hw')
      intro id u hu
      cases hu with
      | inl heq => rw [heq]; exact h id w' (Or.inr hw')
      | inr hrel => exact h id u (Or.inr (F.trans hrel hw'))
    · intro h2 w' hw'
      refine (ih w' ?_).mpr (h2 w' hw')
      intro id u hu
      cases hu with
      | inl heq => rw [heq]; exact h id w' (Or.inr hw')
      | inr hrel => exact h id u (Or.inr (F.trans hrel hw'))

/-- Modalized dependence lemma over arbitrary GL frames: if `φ` is modalized in `v`,
    its truth at `w` depends only on `val v` at worlds strictly accessible from `w`. -/
theorem satGL_modalized_congr {W : Type u} (F : GLFrame W) (v : Nat) (φ : GLForm)
    (hm : modalizedIn v φ = true) (val₁ val₂ : Nat → W → Prop)
    (hother : ∀ id u, id ≠ v → (val₁ id u ↔ val₂ id u))
    (w : W) (hbelow : ∀ w', F.rel w' w → (val₁ v w' ↔ val₂ v w')) :
    satGL F val₁ φ w ↔ satGL F val₂ φ w := by
  induction φ generalizing w with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | var id =>
    simp only [modalizedIn, bne_iff_ne, ne_eq] at hm
    exact hother id w hm
  | neg f ih => exact not_congr (ih hm w hbelow)
  | and f g ihf ihg =>
    simp only [modalizedIn, Bool.and_eq_true] at hm
    exact and_congr (ihf hm.1 w hbelow) (ihg hm.2 w hbelow)
  | or f g ihf ihg =>
    simp only [modalizedIn, Bool.and_eq_true] at hm
    exact or_congr (ihf hm.1 w hbelow) (ihg hm.2 w hbelow)
  | imp f g ihf ihg =>
    simp only [modalizedIn, Bool.and_eq_true] at hm
    exact imp_congr (ihf hm.1 w hbelow) (ihg hm.2 w hbelow)
  | iff f g ihf ihg =>
    simp only [modalizedIn, Bool.and_eq_true] at hm
    exact iff_congr (ihf hm.1 w hbelow) (ihg hm.2 w hbelow)
  | box f _ =>
    constructor
    · intro h1 w' hw'
      refine (satGL_congr_cone F f val₁ val₂ w' ?_).mp (h1 w' hw')
      intro id u hu
      by_cases hid : id = v
      · subst hid
        cases hu with
        | inl heq => rw [heq]; exact hbelow w' hw'
        | inr hrel => exact hbelow u (F.trans hrel hw')
      · exact hother id u hid
    · intro h2 w' hw'
      refine (satGL_congr_cone F f val₁ val₂ w' ?_).mpr (h2 w' hw')
      intro id u hu
      by_cases hid : id = v
      · subst hid
        cases hu with
        | inl heq => rw [heq]; exact hbelow w' hw'
        | inr hrel => exact hbelow u (F.trans hrel hw')
      · exact hother id u hid

/-- **Uniqueness of Modal Fixed Points over Arbitrary GL Kripke Frames**
    (Barasz et al. 2014, Thm 4.3; Bernardi–Sambin):
    In ANY GL frame `(W, F)`, if `φ` is modalized in variable `0`, then any two
    fixed points `p₁, p₂ : W → Prop` agree at all worlds `w : W`. -/
theorem gl_modal_fixed_point_unique {W : Type u} (F : GLFrame W)
    (φ : GLForm) (hm : modalizedIn 0 φ = true)
    (rest : Nat → W → Prop) (p₁ p₂ : W → Prop)
    (h1 : ∀ w, p₁ w ↔ satGL F (fun id u => if id == 0 then p₁ u else rest id u) φ w)
    (h2 : ∀ w, p₂ w ↔ satGL F (fun id u => if id == 0 then p₂ u else rest id u) φ w) :
    ∀ w, p₁ w ↔ p₂ w := by
  intro w
  apply F.wf.induction w (C := fun x => p₁ x ↔ p₂ x)
  intro x ih
  rw [h1 x, h2 x]
  apply satGL_modalized_congr F 0 φ hm
  · intro id u hid
    have : (id == 0) = false := beq_false_of_ne hid
    simp [this]
  · intro w' hw'
    simp [ih w' hw']

/-- **Barasz et al. (2014) Theorem 4.7 (Rank-0 Impossibility Theorem over Arbitrary GL Frames):**
    A rank-0 modal agent `X` is defined by a single-variable modalized formula `φ(p)`
    referencing no third-party bots (only its own opponent's action `Opp(X)`).
    In ANY GL Kripke frame `(W, F)`, if `X` cooperates with `FairBot` at all worlds
    (`∀ w, xFB w`), then `X` MUST also cooperate with `CoopBot` at all worlds (`∀ w, xCB w`).
    Thus no rank-0 modal agent can cooperate with `FairBot` while defecting against `CoopBot`
    (necessitating rank-1 agents such as `PrudentBot`). -/
theorem barasz_thm47_rank0_impossibility {W : Type u} (F : GLFrame W)
    (φ : GLForm) (hm : modalizedIn 0 φ = true)
    (xFB xCB : W → Prop)
    (hFB : ∀ w, xFB w ↔ satGL F (fun _ u => ∀ v, F.rel v u → xFB v) φ w)
    (hCB : ∀ w, xCB w ↔ satGL F (fun _ _ => True) φ w)
    (hCoopFB : ∀ w, xFB w) :
    ∀ w, xCB w := by
  intro w
  have hall : ∀ u, (∀ v, F.rel v u → xFB v) ↔ True := fun _ =>
    ⟨fun _ => trivial, fun _ v _ => hCoopFB v⟩
  have heq : satGL F (fun _ _ => True) φ w ↔ satGL F (fun _ u => ∀ v, F.rel v u → xFB v) φ w := by
    apply satGL_modalized_congr F 0 φ hm
    · intro _ u _; exact (hall u).symm
    · intro u _; exact (hall u).symm
  exact (hCB w).mpr (heq.mpr ((hFB w).mp (hCoopFB w)))

/-! ### FINITE ORDINAL-CHAIN INSTANTIATION `(Nat, <)` FOR LETTERLESS CANONICAL MATRIX

    By Boolos's letterless normal-form theorem for GL (Boolos 1993, Ch. 7), every
    closed (letterless) modal sentence—including all canonical Barasz et al. (2014)
    agents below, which contain zero free propositional atoms—has a truth value at
    world `w` in ANY finite GL Kripke frame depending solely on the world's modal
    height/rank `rank(w) ∈ Nat`. Instantiating `GLFrame` on `(Nat, <)` therefore
    computes the exact GL truth value of every canonical bot across all finite GL frames. -/

/-- The canonical ordinal-chain GL frame `(Nat, <)`. -/
def natChainFrame : GLFrame Nat where
  rel := (· < ·)
  trans := Nat.lt_trans
  wf := Nat.lt_wfRel.wf

/-- Decide whether `∀ w' < w, P w'` holds (finite ordinal-chain accessibility `w' < w`). -/
def allBelow (w : Nat) (P : Nat → Bool) : Bool :=
  match w with
  | 0 => true
  | n + 1 => P n && allBelow n P

theorem allBelow_iff (w : Nat) (P : Nat → Bool) :
    allBelow w P = true ↔ ∀ w', w' < w → P w' = true := by
  induction w with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hn, hlt⟩ w' hw'
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw') with
      | inl h => exact hlt w' h
      | inr h => subst h; exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun w' hw' => h w' (Nat.lt_succ_of_lt hw')⟩

theorem allBelow_congr (w : Nat) (P Q : Nat → Bool) (h : ∀ w', w' < w → P w' = Q w') :
    allBelow w P = allBelow w Q := by
  induction w with
  | zero => rfl
  | succ n ih =>
    simp only [allBelow]
    rw [h n (Nat.lt_succ_self n), ih (fun w' hw' => h w' (Nat.lt_succ_of_lt hw'))]

theorem allBelow_eq_false_of_witness (w w' : Nat) (P : Nat → Bool)
    (hlt : w' < w) (hf : P w' = false) : allBelow w P = false := by
  cases h : allBelow w P
  · rfl
  · exfalso
    have ht := (allBelow_iff w P).mp h w' hlt
    rw [hf] at ht; cases ht

/-- Executable boolean GL evaluator on `natChainFrame`. -/
def evalGL (env : Nat → Nat → Bool) : GLForm → Nat → Bool
  | .top, _ => true
  | .bot, _ => false
  | .var id, w => env id w
  | .neg f, w => !(evalGL env f w)
  | .and f g, w => evalGL env f w && evalGL env g w
  | .or f g, w => evalGL env f w || evalGL env g w
  | .imp f g, w => !(evalGL env f w) || evalGL env g w
  | .iff f g, w => evalGL env f w == evalGL env g w
  | .box f, w => allBelow w (fun w' => evalGL env f w')

/-- Exact bridge theorem: executable `evalGL` agrees with general `satGL` on `natChainFrame`. -/
theorem evalGL_iff_satGL_natChain (env : Nat → Nat → Bool) (φ : GLForm) (w : Nat) :
    evalGL env φ w = true ↔ satGL natChainFrame (fun id u => env id u = true) φ w := by
  induction φ generalizing w with
  | top => simp [evalGL, satGL]
  | bot => simp [evalGL, satGL]
  | var id => simp [evalGL, satGL]
  | neg f ih =>
    simp only [evalGL, satGL, Bool.not_eq_true']
    constructor
    · intro hf ht; have := (ih w).mpr ht; rw [hf] at this; cases this
    · intro hnt; cases hb : evalGL env f w with
      | false => rfl
      | true => exact absurd ((ih w).mp hb) hnt
  | and f g ihf ihg => simp [evalGL, satGL, ihf w, ihg w]
  | or f g ihf ihg => simp [evalGL, satGL, ihf w, ihg w]
  | imp f g ihf ihg =>
    simp only [evalGL, satGL, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h hf
      cases h with
      | inl hnf => have := (ihf w).mpr hf; rw [hnf] at this; cases this
      | inr hg => exact (ihg w).mp hg
    · intro h
      cases hbf : evalGL env f w with
      | false => exact Or.inl rfl
      | true => exact Or.inr ((ihg w).mpr (h ((ihf w).mp hbf)))
  | iff f g ihf ihg =>
    simp only [evalGL, satGL, beq_iff_eq]
    constructor
    · intro heq; rw [← ihf w, ← ihg w, heq]
    · intro hiff
      cases hbf : evalGL env f w <;> cases hbg : evalGL env g w
      · rfl
      · exfalso; have := hiff.mpr ((ihg w).mp hbg); rw [← ihf w, hbf] at this; cases this
      · exfalso; have := hiff.mp ((ihf w).mp hbf); rw [← ihg w, hbg] at this; cases this
      · rfl
  | box f ih =>
    simp only [evalGL, satGL, natChainFrame, allBelow_iff]
    constructor
    · intro h w' hw'; exact (ih w').mp (h w' hw')
    · intro h w' hw'; exact (ih w').mpr (h w' hw')

/-- Canonical modal agents from Barasz et al. (2014, arXiv:1401.5577). -/
inductive ModalBot where
  | CoopBot       -- ⊤
  | DefectBot     -- ⊥
  | FairBot       -- □[X(FB) = C]
  | PrudentBot    -- □[X(PB) = C] ∧ □(¬□⊥ → ¬[X(DB) = C])
  | WaitFairBot2  -- ¬□²⊥ ∧ □(¬□²⊥ → [X(WFB₂) = C])   (Barasz §5, K = 2)
  | TrollBot      -- □[X(DB) = C]                     (Barasz §5, non-dominance)
  | JustBot       -- □[X(FB) = C]                     (Barasz §5, behaviorally equiv to FB)
deriving DecidableEq, Repr, BEq

def ModalBot.name : ModalBot → String
  | .CoopBot => "CoopBot"
  | .DefectBot => "DefectBot"
  | .FairBot => "FairBot"
  | .PrudentBot => "PrudentBot"
  | .WaitFairBot2 => "WaitFairBot2"
  | .TrollBot => "TrollBot"
  | .JustBot => "JustBot"

def canonicalSix : List ModalBot :=
  [.CoopBot, .DefectBot, .FairBot, .PrudentBot, .WaitFairBot2, .TrollBot]

/-- Single-world modal step function using lower-world values `prev`. -/
def glActionStep (prev : Nat → ModalBot → ModalBot → Bool) (w : Nat) (a b : ModalBot) : Bool :=
  match a with
  | .CoopBot => true
  | .DefectBot => false
  | .FairBot => allBelow w (fun w' => prev w' b .FairBot)
  | .PrudentBot =>
      allBelow w (fun w' => prev w' b .PrudentBot) &&
      allBelow w (fun w' => if w' ≥ 1 then !(prev w' b .DefectBot) else true)
  | .WaitFairBot2 =>
      decide (w ≥ 2) &&
      allBelow w (fun w' => if w' ≥ 2 then prev w' b .WaitFairBot2 else true)
  | .TrollBot => allBelow w (fun w' => prev w' b .DefectBot)
  | .JustBot => allBelow w (fun w' => prev w' b .FairBot)

/-- Pure structurally recursive bottom-up Kripke table for GL fixed points. -/
def glTable : Nat → (Nat → ModalBot → ModalBot → Bool)
  | 0 => fun _ _ _ => false
  | n + 1 =>
    let prev := glTable n
    fun w a b => if w < n then prev w a b else glActionStep prev n a b

/-- Exact unique GL fixed-point evaluation `[A(B) = C]` at Kripke world height `w`. -/
def glAction (a b : ModalBot) (w : Nat) : Bool :=
  glTable (w + 1) w a b

theorem glTable_stable (n m w : Nat) (a b : ModalBot) (hw : w < n) (hle : n ≤ m) :
    glTable m w a b = glTable n w a b := by
  induction hle with
  | refl => rfl
  | step hle ih =>
    rename_i k
    have hwk : w < k := Nat.lt_of_lt_of_le hw hle
    simp only [glTable, hwk, ↓reduceIte]
    exact ih

theorem glTable_lt_eq_glAction (n w : Nat) (a b : ModalBot) (hw : w < n) :
    glTable n w a b = glAction a b w := by
  unfold glAction
  exact glTable_stable (w + 1) n w a b (Nat.lt_succ_self w) hw

theorem glAction_eq_step (a b : ModalBot) (w : Nat) :
    glAction a b w = glActionStep (fun w' x y => glAction x y w') w a b := by
  change glTable (w + 1) w a b = _
  simp only [glTable, Nat.lt_irrefl, ↓reduceIte]
  cases a <;> simp only [glActionStep]
  · apply allBelow_congr; intro w' hw'; exact glTable_lt_eq_glAction w w' b .FairBot hw'
  · congr 1
    · apply allBelow_congr; intro w' hw'; exact glTable_lt_eq_glAction w w' b .PrudentBot hw'
    · apply allBelow_congr; intro w' hw'
      by_cases h1 : w' ≥ 1 <;> simp [h1, glTable_lt_eq_glAction w w' b .DefectBot hw']
  · congr 1
    apply allBelow_congr; intro w' hw'
    by_cases h2 : w' ≥ 2 <;> simp [h2, glTable_lt_eq_glAction w w' b .WaitFairBot2 hw']
  · apply allBelow_congr; intro w' hw'; exact glTable_lt_eq_glAction w w' b .DefectBot hw'
  · apply allBelow_congr; intro w' hw'; exact glTable_lt_eq_glAction w w' b .FairBot hw'

theorem gl_CB_always (b : ModalBot) (w : Nat) : glAction .CoopBot b w = true := by
  rw [glAction_eq_step]; rfl

theorem gl_DB_always (b : ModalBot) (w : Nat) : glAction .DefectBot b w = false := by
  rw [glAction_eq_step]; rfl

/-- `FairBot` vs `DefectBot` defects at all standard worlds `w ≥ 1`. -/
theorem gl_FB_vs_DB (w : Nat) (hw : w ≥ 1) : glAction .FairBot .DefectBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  exact allBelow_eq_false_of_witness w 0 _ (by omega) (gl_DB_always .FairBot 0)

/-- `PrudentBot` vs `DefectBot` defects at all standard worlds `w ≥ 1`. -/
theorem gl_PB_vs_DB (w : Nat) (hw : w ≥ 1) : glAction .PrudentBot .DefectBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  have h1 : allBelow w (fun w' => glAction .DefectBot .PrudentBot w') = false :=
    allBelow_eq_false_of_witness w 0 _ (by omega) (gl_DB_always .PrudentBot 0)
  simp [h1]

/-- **Barasz et al. (2014) Theorem 3.1:** `FairBot` mutually cooperates with `FairBot` at all worlds. -/
theorem gl_FB_vs_FB : ∀ w, glAction .FairBot .FairBot w = true := by
  apply natStrongInd
  intro w ih
  rw [glAction_eq_step]; simp only [glActionStep]
  exact (allBelow_iff w _).mpr ih

/-- **Barasz et al. (2014) Theorem 3.2 (part 1):** `PrudentBot` defects against `CoopBot` for all `w ≥ 2`. -/
theorem gl_PB_vs_CB (w : Nat) (hw : w ≥ 2) : glAction .PrudentBot .CoopBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  have h2 : allBelow w (fun w' => if w' ≥ 1 then !(glAction .CoopBot .DefectBot w') else true) = false := by
    apply allBelow_eq_false_of_witness w 1 _ (by omega)
    simp [gl_CB_always]
  rw [h2, Bool.and_false]

/-- **Barasz et al. (2014) Theorem 3.2 (part 2):** `PrudentBot` and `FairBot` mutually cooperate at all worlds. -/
theorem gl_PB_vs_FB : ∀ w, glAction .PrudentBot .FairBot w = true ∧ glAction .FairBot .PrudentBot w = true := by
  apply natStrongInd
  intro w ih
  constructor
  · rw [glAction_eq_step]; simp only [glActionStep, Bool.and_eq_true]
    constructor
    · exact (allBelow_iff w _).mpr (fun w' hw' => (ih w' hw').2)
    · rw [allBelow_iff]
      intro w' hw'
      by_cases h1 : w' ≥ 1
      · simp [h1, gl_FB_vs_DB w' h1]
      · simp [h1]
  · rw [glAction_eq_step]; simp only [glActionStep]
    exact (allBelow_iff w _).mpr (fun w' hw' => (ih w' hw').1)

/-- **Barasz et al. (2014) Theorem 3.2 (part 3):** `PrudentBot` mutually cooperates with `PrudentBot` at all worlds. -/
theorem gl_PB_vs_PB : ∀ w, glAction .PrudentBot .PrudentBot w = true := by
  apply natStrongInd
  intro w ih
  rw [glAction_eq_step]; simp only [glActionStep, Bool.and_eq_true]
  constructor
  · exact (allBelow_iff w _).mpr ih
  · rw [allBelow_iff]
    intro w' hw'
    by_cases h1 : w' ≥ 1
    · simp [h1, gl_PB_vs_DB w' h1]
    · simp [h1]

/-- `WaitFairBot_2` cooperates against `DefectBot` at world height `w = 2` (vacuous `¬□²⊥` below 2). -/
theorem gl_WFB2_vs_DB_at_2 : glAction .WaitFairBot2 .DefectBot 2 = true := by
  decide

/-- **Barasz et al. (2014) §5 Deductive-Power Limit:** `PrudentBot` fails to cooperate with `WaitFairBot_2`
    at all standard worlds `w ≥ 3` (and `WaitFairBot_2` reciprocally defects at all `w ≥ 4`). -/
theorem gl_PB_vs_WFB2_limit (w : Nat) (hw : w ≥ 3) :
    glAction .PrudentBot .WaitFairBot2 w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  have h2 : allBelow w (fun w' => if w' ≥ 1 then !(glAction .WaitFairBot2 .DefectBot w') else true) = false := by
    apply allBelow_eq_false_of_witness w 2 _ (by omega)
    simp [gl_WFB2_vs_DB_at_2]
  rw [h2, Bool.and_false]

theorem gl_WFB2_vs_PB_limit (w : Nat) (hw : w ≥ 4) :
    glAction .WaitFairBot2 .PrudentBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  have h2 : allBelow w (fun w' => if w' ≥ 2 then glAction .PrudentBot .WaitFairBot2 w' else true) = false := by
    apply allBelow_eq_false_of_witness w 3 _ (by omega)
    simp [gl_PB_vs_WFB2_limit 3 (Nat.le_refl 3)]
  rw [h2, Bool.and_false]

/-- `FairBot` vs `WaitFairBot_2` also fails at all standard worlds (`w ≥ 1` for FB, `w ≥ 3` for WFB2). -/
theorem gl_WFB2_vs_FB_at_0 : glAction .WaitFairBot2 .FairBot 0 = false := by decide

theorem gl_FB_vs_WFB2_limit (w : Nat) (hw : w ≥ 1) :
    glAction .FairBot .WaitFairBot2 w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  exact allBelow_eq_false_of_witness w 0 _ (by omega) gl_WFB2_vs_FB_at_0

theorem gl_WFB2_vs_FB_limit (w : Nat) (hw : w ≥ 3) :
    glAction .WaitFairBot2 .FairBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  have h2 : allBelow w (fun w' => if w' ≥ 2 then glAction .FairBot .WaitFairBot2 w' else true) = false := by
    apply allBelow_eq_false_of_witness w 2 _ (by omega)
    simp [gl_FB_vs_WFB2_limit 2 (by omega)]
  rw [h2, Bool.and_false]

/-- `WaitFairBot_2` mutually cooperates with itself for all worlds `w ≥ 2`. -/
theorem gl_WFB2_vs_WFB2 : ∀ w, w ≥ 2 → glAction .WaitFairBot2 .WaitFairBot2 w = true := by
  apply natStrongInd
  intro w ih hw
  rw [glAction_eq_step]; simp only [glActionStep, Bool.and_eq_true, decide_eq_true_iff]
  refine ⟨hw, ?_⟩
  rw [allBelow_iff]
  intro w' hw'
  by_cases h2 : w' ≥ 2
  · simp [h2, ih w' hw' h2]
  · simp [h2]

/-- **Barasz et al. (2014) §5 Non-Dominance (`TrollBot`):** `TrollBot` cooperates with `CoopBot`
    at all worlds, and defects against `PrudentBot` at all `w ≥ 2`. -/
theorem gl_TB_vs_CB : ∀ w, glAction .TrollBot .CoopBot w = true := by
  intro w
  rw [glAction_eq_step]; simp only [glActionStep]
  exact (allBelow_iff w _).mpr (fun w' _ => gl_CB_always .DefectBot w')

theorem gl_TB_vs_PB (w : Nat) (hw : w ≥ 2) : glAction .TrollBot .PrudentBot w = false := by
  rw [glAction_eq_step]; simp only [glActionStep]
  exact allBelow_eq_false_of_witness w 1 _ (by omega) (gl_PB_vs_DB 1 (Nat.le_refl 1))

/-- **Barasz et al. (2014) §5 Behavioral Equivalence (`JustBot` vs `FairBot`):**
    `JustBot` produces the exact same output as `FairBot` against every modal agent at every world. -/
theorem gl_JB_equiv_FB (b : ModalBot) (w : Nat) :
    glAction .JustBot b w = glAction .FairBot b w := by
  rw [glAction_eq_step, glAction_eq_step]
  rfl

/-- Standard-model world height `w = 6` (strictly above all modal ranks ≤ 2). -/
def standardWorld : Nat := 6

/-- PD payoffs from Oesterheld (2019/2022) Table 1: CC=(3,3), CD=(0,4), DC=(4,0), DD=(1,1). -/
def pdPayoff (a b : Bool) : Nat × Nat :=
  match a, b with
  | true, true => (3, 3)
  | true, false => (0, 4)
  | false, true => (4, 0)
  | false, false => (1, 1)

end OSPE.GLModal
