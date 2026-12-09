namespace OSPE.CoreIR

/-- Prisoner's Dilemma actions. -/
inductive Action where
  | C
  | D
deriving DecidableEq, Repr, BEq

def Action.toStr : Action → String
  | .C => "C"
  | .D => "D"

/-- Minimal deterministic Core IR with native source-code quoting (`self`, `opp : Prog`),
    explicit gas-burning, simulation, random-tape coin flip (Oesterheld Appendix A),
    and bounded proof-carrying verification primitives (zero external `peer_cert` flag). -/
inductive Prog where
  | ret (a : Action)
  | eqSelf (t f : Prog)
  | eqProg (target t f : Prog)
  | seqNoop (tag : Nat) (body : Prog)
  | burn (steps : Nat) (body : Prog)
  | ifSim (subFuel : Nat) (onC onD onTO : Prog)
  | ifCoin (num denomBits : Nat) (t f : Prog)
  | ifProve (bound : Nat) (t f : Prog)
  | ifProveParam (k alpha : Nat) (t f : Prog)
  | ifProveAndDef (bC bD : Nat) (t f : Prog)
  | ifProveTarget (b : Nat) (target t f : Prog)
deriving DecidableEq, Repr, BEq

/-- Structural AST size of a Core IR program (used by Critch's G(LengthOf(Opp))). -/
def astSize : Prog → Nat
  | .ret _ => 1
  | .eqSelf t f => 1 + astSize t + astSize f
  | .eqProg tgt t f => 1 + astSize tgt + astSize t + astSize f
  | .seqNoop _ body => 1 + astSize body
  | .burn _ body => 1 + astSize body
  | .ifSim _ c d to => 1 + astSize c + astSize d + astSize to
  | .ifCoin _ _ t f => 1 + astSize t + astSize f
  | .ifProve _ t f => 1 + astSize t + astSize f
  | .ifProveParam _ _ t f => 1 + astSize t + astSize f
  | .ifProveAndDef _ _ t f => 1 + astSize t + astSize f
  | .ifProveTarget _ tgt t f => 1 + astSize tgt + astSize t + astSize f

theorem astSize_pos (p : Prog) : astSize p ≥ 1 := by
  cases p <;> simp [astSize] <;> omega

/-- Canonical Core IR agents (exact literature instantiations). -/
def coopBot : Prog := .ret .C
def defectBot : Prog := .ret .D
def cliqueBot : Prog := .eqSelf (.ret .C) (.ret .D)
def fairBot (bound : Nat) : Prog := .ifProve bound (.ret .C) (.ret .D)
def paramLobBot (k alpha : Nat) : Prog := .ifProveParam k alpha (.ret .C) (.ret .D)
def prudentBot (bC bD : Nat) : Prog := .ifProveAndDef bC bD (.ret .C) (.ret .D)
def justBot (ref : Prog) (b : Nat) : Prog := .ifProveTarget b ref (.ret .C) (.ret .D)
def trollBot (b : Nat) : Prog := .ifProveTarget b defectBot (.ret .C) (.ret .D)
def simBot (subFuel : Nat) : Prog := .ifSim subFuel (.ret .C) (.ret .D) (.ret .D)
def epsilonGFB (num denomBits subFuel : Nat) : Prog :=
  .ifCoin num denomBits (.ret .C) (.ifSim subFuel (.ret .C) (.ret .D) (.ret .D))
/-- Variant of `ε-GFB` whose simulation-timeout fallback cooperates (`onTO = .ret .C`)
    instead of defecting; proved exploitable with probability 1 by `delayDefect`. -/
def epsilonGFB_toC (num denomBits subFuel : Nat) : Prog :=
  .ifCoin num denomBits (.ret .C) (.ifSim subFuel (.ret .C) (.ret .D) (.ret .C))
/-- Adversarial delay-and-defect attacker that burns `subFuel + 1` steps before defecting,
    forcing `epsilonGFB_toC` into timeout cooperation while returning `.D` at top-level gas `G`. -/
def delayDefect (subFuel : Nat) : Prog :=
  .burn (subFuel + 1) (.ret .D)

/-- Semantic no-op AST padding wrapper of depth `L` (preserves semantics, grows AST size & proof length). -/
def padProg : Nat → Prog → Prog
  | 0, p => p
  | n + 1, p => .seqNoop n (padProg n p)

theorem astSize_padProg (L : Nat) (p : Prog) : astSize (padProg L p) = L + astSize p := by
  induction L with
  | zero => simp [padProg]
  | succ n ih => simp [padProg, astSize, ih]; omega

/-- Read the first `bits` bits of an infinite boolean tape (LSB-first) as a natural in `[0, 2^bits - 1]`. -/
def tapeVal (tape : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => tapeVal tape n + (if tape n then 2 ^ n else 0)

/-- Advance the infinite random tape by `k` bits (independent fresh bits for recursive simulation). -/
def shiftTape (tape : Nat → Bool) (k : Nat) : Nat → Bool :=
  fun i => tape (i + k)

/-- Default deterministic tape (all false). -/
def zeroTape : Nat → Bool := fun _ => false

/-- Finite bitstring tape generated from an integer seed `s`. -/
def natTape (s : Nat) : Nat → Bool :=
  fun i => ((s >>> i) &&& 1) == 1

/-! ### EXPLICIT SERIALIZABLE PROOF OBJECTS (Proof-Carrying Open-Source Agents) -/

/-- Checkable direct-evaluation derivation tree (Layer 0A, zero proof reflection). -/
inductive DirectProof where
  | ret (a : Action)
  | seqNoop (sub : DirectProof)
  | burn (sub : DirectProof)
  | eqSelfT (sub : DirectProof)
  | eqSelfF (sub : DirectProof)
  | eqProgT (sub : DirectProof)
  | eqProgF (sub : DirectProof)
  | ifCoinBoth (subT subF : DirectProof)
  | ifSimC (subOpp subOnC : DirectProof)
  | ifSimD (subOpp subOnD : DirectProof)
deriving DecidableEq, Repr, BEq

def DirectProof.size : DirectProof → Nat
  | .ret _ => 1
  | .seqNoop s | .burn s | .eqSelfT s | .eqSelfF s | .eqProgT s | .eqProgF s => s.size + 1
  | .ifCoinBoth s1 s2 => 1 + s1.size + s2.size
  | .ifSimC s1 s2 | .ifSimD s1 s2 => 1 + s1.size + s2.size

/-- Checkable defection derivation tree (Layer 0B / `PA+1` soundness reflection). -/
inductive DefProof where
  | direct (dp : DirectProof)
  | seqNoop (sub : DefProof)
  | burn (sub : DefProof)
  | eqSelfT (sub : DefProof)
  | eqSelfF (sub : DefProof)
  | eqProgT (sub : DefProof)
  | eqProgF (sub : DefProof)
  | refuteSound (dpOpp dpElse : DirectProof)
deriving DecidableEq, Repr, BEq

def DefProof.size : DefProof → Nat
  | .direct dp => dp.size
  | .seqNoop s | .burn s | .eqSelfT s | .eqSelfF s | .eqProgT s | .eqProgF s => s.size + 1
  | .refuteSound dpO dpE => 2 + dpO.size + dpE.size

/-- Checkable conditional-cooperation derivation tree (for Parametric Bounded Löb). -/
inductive CondProof where
  | seqNoop (sub : CondProof)
  | burn (sub : CondProof)
  | eqSelfT (sub : CondProof)
  | eqSelfF (sub : CondProof)
  | eqProgT (sub : CondProof)
  | eqProgF (sub : CondProof)
  | ifProve (dpThen : DirectProof)
  | ifProveParam (dpThen : DirectProof)
  | ifProveAndDef (defP : DefProof) (dpThen : DirectProof)
deriving DecidableEq, Repr, BEq

/-- Level-0 structural cooperation-derivation size for `CondProof`.
    Note: for `.ifProveAndDef defP dpT`, `CondProof.size` measures the Level-0 cooperation
    derivation (`dpT.size + 2`, counting the conditional gate and invocation of the certified
    Level-1 premise), while `defP.size ≤ bD` is independently enforced by `verifyDef` inside
    `checkCond` (so Level-1 `PA+1` defection proof length is bounded by `bD`, separate from `bC`). -/
def CondProof.size : CondProof → Nat
  | .seqNoop s | .burn s | .eqSelfT s | .eqSelfF s | .eqProgT s | .eqProgF s => s.size + 1
  | .ifProve dpT | .ifProveParam dpT => dpT.size + 1
  | .ifProveAndDef _ dpT => dpT.size + 2

/-- Checkable simulation-conditional derivation tree (Oesterheld `SimBot` / `ε-GFB`). -/
inductive SimCondProof where
  | seqNoop (sub : SimCondProof)
  | burn (sub : SimCondProof)
  | ifCoin (dpThen : DirectProof) (subElse : SimCondProof)
  | ifSim (dpOnC : DirectProof)
deriving DecidableEq, Repr, BEq

def SimCondProof.size : SimCondProof → Nat
  | .seqNoop s | .burn s => s.size + 1
  | .ifCoin dpT sE => 1 + dpT.size + sE.size
  | .ifSim dpC => 1 + dpC.size

/-- Diagonalization overhead constant `C_diag` for mutual Löb reflection (Critch 2019). -/
def cDiag : Nat := 4

/-- Overhead constant `C_sim` for cross-paradigm Löb-simulation reflection (Oesterheld 2022). -/
def cSim : Nat := 3

/-- Top-level inspectable, serializable proof object verified by `verifyProof`. -/
inductive ProofTerm where
  | direct (dp : DirectProof)
  | lobMutual (cpP cpQ : CondProof)
  | lobSim (spP : SimCondProof) (cpQ : CondProof)
deriving DecidableEq, Repr, BEq

/-- True structural derivation length computed directly from the proof AST (unforgeable). -/
def ProofTerm.size : ProofTerm → Nat
  | .direct dp => dp.size
  | .lobMutual cpP cpQ => cDiag + cpP.size + cpQ.size
  | .lobSim spP cpQ => cSim + spP.size + cpQ.size

def DirectProof.toSexpr : DirectProof → String
  | .ret a => s!"(dRet {a.toStr})"
  | .seqNoop s => s!"(dNoop {s.toSexpr})"
  | .burn s => s!"(dBurn {s.toSexpr})"
  | .eqSelfT s => s!"(dEqSelfT {s.toSexpr})"
  | .eqSelfF s => s!"(dEqSelfF {s.toSexpr})"
  | .eqProgT s => s!"(dEqProgT {s.toSexpr})"
  | .eqProgF s => s!"(dEqProgF {s.toSexpr})"
  | .ifCoinBoth s1 s2 => s!"(dCoin {s1.toSexpr} {s2.toSexpr})"
  | .ifSimC s1 s2 => s!"(dSimC {s1.toSexpr} {s2.toSexpr})"
  | .ifSimD s1 s2 => s!"(dSimD {s1.toSexpr} {s2.toSexpr})"

def DefProof.toSexpr : DefProof → String
  | .direct dp => s!"(defDirect {dp.toSexpr})"
  | .seqNoop s => s!"(defNoop {s.toSexpr})"
  | .burn s => s!"(defBurn {s.toSexpr})"
  | .eqSelfT s => s!"(defEqSelfT {s.toSexpr})"
  | .eqSelfF s => s!"(defEqSelfF {s.toSexpr})"
  | .eqProgT s => s!"(defEqProgT {s.toSexpr})"
  | .eqProgF s => s!"(defEqProgF {s.toSexpr})"
  | .refuteSound o e => s!"(refutePA1 {o.toSexpr} {e.toSexpr})"

def CondProof.toSexpr : CondProof → String
  | .seqNoop s => s!"(cNoop {s.toSexpr})"
  | .burn s => s!"(cBurn {s.toSexpr})"
  | .eqSelfT s => s!"(cEqSelfT {s.toSexpr})"
  | .eqSelfF s => s!"(cEqSelfF {s.toSexpr})"
  | .eqProgT s => s!"(cEqProgT {s.toSexpr})"
  | .eqProgF s => s!"(cEqProgF {s.toSexpr})"
  | .ifProve d => s!"(cProve {d.toSexpr})"
  | .ifProveParam d => s!"(cProveParam {d.toSexpr})"
  | .ifProveAndDef defP d => s!"(cPrudent {defP.toSexpr} {d.toSexpr})"

def SimCondProof.toSexpr : SimCondProof → String
  | .seqNoop s => s!"(sNoop {s.toSexpr})"
  | .burn s => s!"(sBurn {s.toSexpr})"
  | .ifCoin d s => s!"(sCoin {d.toSexpr} {s.toSexpr})"
  | .ifSim d => s!"(sSim {d.toSexpr})"

def ProofTerm.toSexpr : ProofTerm → String
  | .direct dp => s!"(direct {dp.toSexpr})"
  | .lobMutual cpP cpQ => s!"(lobMutual {cpP.toSexpr} {cpQ.toSexpr})"
  | .lobSim spP cpQ => s!"(lobSim {spP.toSexpr} {cpQ.toSexpr})"

/-! ### INDEPENDENT TRUSTED PROOF-CARRYING CHECKER KERNEL (Zero Proof Search) -/

/-- Independent checker for `DirectProof`. Returns `some minStepsRequired` iff valid. -/
def checkDirect (matchGas : Nat) (self0 opp cur : Prog) (rem : Nat)
    (a : Action) (dp : DirectProof) : Option Nat :=
  match rem with
  | 0 => none
  | r + 1 =>
    match cur, dp with
    | .ret act, .ret a' => if act == a && a' == a then some 1 else none
    | .seqNoop _ body, .seqNoop sub =>
        (checkDirect matchGas self0 opp body r a sub).map (· + 1)
    | .burn k body, .burn sub =>
        if k ≤ r then (checkDirect matchGas self0 opp body (r - k) a sub).map (· + k + 1) else none
    | .eqSelf t _, .eqSelfT sub =>
        if opp == self0 then (checkDirect matchGas self0 opp t r a sub).map (· + 1) else none
    | .eqSelf _ f, .eqSelfF sub =>
        if !(opp == self0) then (checkDirect matchGas self0 opp f r a sub).map (· + 1) else none
    | .eqProg tgt t _, .eqProgT sub =>
        if opp == tgt then (checkDirect matchGas self0 opp t r a sub).map (· + 1) else none
    | .eqProg tgt _ f, .eqProgF sub =>
        if !(opp == tgt) then (checkDirect matchGas self0 opp f r a sub).map (· + 1) else none
    | .ifCoin _ _ t f, .ifCoinBoth sT sF =>
        match checkDirect matchGas self0 opp t r a sT, checkDirect matchGas self0 opp f r a sF with
        | some st1, some st2 => some (1 + max st1 st2)
        | _, _ => none
    | .ifSim subFuel onC _ _, .ifSimC sOpp sOnC =>
        if _h : subFuel ≤ r then
          match checkDirect matchGas opp self0 opp subFuel .C sOpp,
                checkDirect matchGas self0 opp onC (r - subFuel) a sOnC with
          | some _, some st2 => some (subFuel + 1 + st2)
          | _, _ => none
        else none
    | .ifSim subFuel _ onD _, .ifSimD sOpp sOnD =>
        if _h : subFuel ≤ r then
          match checkDirect matchGas opp self0 opp subFuel .D sOpp,
                checkDirect matchGas self0 opp onD (r - subFuel) a sOnD with
          | some _, some st2 => some (subFuel + 1 + st2)
          | _, _ => none
        else none
    | _, _ => none
termination_by rem

/-- Independent checker for `DefProof` (`PA+1` Level-1 defection witness). -/
def checkDef (matchGas : Nat) (self0 opp cur : Prog) (rem : Nat) (dp : DefProof) : Bool :=
  match dp with
  | .direct d => (checkDirect matchGas self0 opp cur rem .D d).isSome
  | _ =>
    match rem with
    | 0 => false
    | r + 1 =>
      match cur, dp with
      | .seqNoop _ body, .seqNoop sub => checkDef matchGas self0 opp body r sub
      | .burn k body, .burn sub => if k ≤ r then checkDef matchGas self0 opp body (r - k) sub else false
      | .eqSelf t _, .eqSelfT sub => (opp == self0) && checkDef matchGas self0 opp t r sub
      | .eqSelf _ f, .eqSelfF sub => !(opp == self0) && checkDef matchGas self0 opp f r sub
      | .eqProg tgt t _, .eqProgT sub => (opp == tgt) && checkDef matchGas self0 opp t r sub
      | .eqProg tgt _ f, .eqProgF sub => !(opp == tgt) && checkDef matchGas self0 opp f r sub
      | .ifProve _ _ f, .refuteSound dpO dpE
      | .ifProveParam _ _ _ f, .refuteSound dpO dpE
      | .ifProveAndDef _ _ _ f, .refuteSound dpO dpE =>
          (checkDirect matchGas opp self0 opp matchGas .D dpO).isSome &&
          (checkDirect matchGas self0 opp f r .D dpE).isSome
      | _, _ => false

/-- Top-level independent `PA+1` defection proof checker (checks structural size ≤ `bound`). -/
def verifyDef (bound matchGas : Nat) (p q : Prog) (dp : DefProof) : Bool :=
  dp.size ≤ bound && checkDef matchGas p q p matchGas dp

/-- Independent checker for `CondProof`. Returns `some (reqBound, stepsUsed)` iff valid. -/
def checkCond (matchGas : Nat) (self0 opp cur : Prog) (rem : Nat)
    (cp : CondProof) : Option (Nat × Nat) :=
  match rem with
  | 0 => none
  | r + 1 =>
    match cur, cp with
    | .seqNoop _ body, .seqNoop sub =>
        match checkCond matchGas self0 opp body r sub with
        | some (rb, st) => some (rb, st + 1)
        | none => none
    | .burn k body, .burn sub =>
        if k ≤ r then
          match checkCond matchGas self0 opp body (r - k) sub with
          | some (rb, st) => some (rb, st + k + 1)
          | none => none
        else none
    | .eqSelf t _, .eqSelfT sub =>
        if opp == self0 then
          match checkCond matchGas self0 opp t r sub with
          | some (rb, st) => some (rb, st + 1)
          | none => none
        else none
    | .eqSelf _ f, .eqSelfF sub =>
        if !(opp == self0) then
          match checkCond matchGas self0 opp f r sub with
          | some (rb, st) => some (rb, st + 1)
          | none => none
        else none
    | .eqProg tgt t _, .eqProgT sub =>
        if opp == tgt then
          match checkCond matchGas self0 opp t r sub with
          | some (rb, st) => some (rb, st + 1)
          | none => none
        else none
    | .eqProg tgt _ f, .eqProgF sub =>
        if !(opp == tgt) then
          match checkCond matchGas self0 opp f r sub with
          | some (rb, st) => some (rb, st + 1)
          | none => none
        else none
    | .ifProve b t _, .ifProve dpT =>
        match checkDirect matchGas self0 opp t r .C dpT with
        | some stT => some (b, stT + 1)
        | none => none
    | .ifProveParam k alpha t _, .ifProveParam dpT =>
        let effB := k + alpha * (astSize self0 + astSize opp)
        match checkDirect matchGas self0 opp t r .C dpT with
        | some stT => some (effB, stT + 1)
        | none => none
    | .ifProveAndDef bC bD t _, .ifProveAndDef defP dpT =>
        if verifyDef bD matchGas opp defectBot defP then
          match checkDirect matchGas self0 opp t r .C dpT with
          | some stT => some (bC, stT + 1)
          | none => none
        else none
    | _, _ => none

/-- Independent checker for `SimCondProof`. Returns `some subFuel` iff valid. -/
def checkSimCond (matchGas : Nat) (self0 opp cur : Prog) (rem : Nat)
    (sp : SimCondProof) : Option Nat :=
  match rem with
  | 0 => none
  | r + 1 =>
    match cur, sp with
    | .seqNoop _ body, .seqNoop sub => checkSimCond matchGas self0 opp body r sub
    | .burn k body, .burn sub =>
        if k ≤ r then checkSimCond matchGas self0 opp body (r - k) sub else none
    | .ifCoin _ _ t f, .ifCoin dpT sE =>
        match checkDirect matchGas self0 opp t r .C dpT, checkSimCond matchGas self0 opp f r sE with
        | some _, some sf => some sf
        | _, _ => none
    | .ifSim subFuel onC _ _, .ifSim dpOnC =>
        if subFuel ≤ r then
          match checkDirect matchGas self0 opp onC (r - subFuel) .C dpOnC with
          | some _ => some subFuel
          | none => none
        else none
    | _, _ => none

/-- **INDEPENDENT PROOF-CARRYING CHECKER KERNEL (`verifyProof`):**
    Validates ANY untrusted `ProofTerm` AST against `(bound, matchGas, p, q)`.
    Soundness (`verifyProof_sound`) is proved in `OSPE/Soundness.lean` for ALL `π : ProofTerm`. -/
def verifyProof (bound matchGas : Nat) (p q : Prog) (π : ProofTerm) : Bool :=
  if π.size ≤ bound then
    match π with
    | .direct dp => (checkDirect matchGas p q p matchGas .C dp).isSome
    | .lobMutual cpP cpQ =>
        match checkCond matchGas p q p matchGas cpP, checkCond matchGas q p q matchGas cpQ with
        | some (bP, stP), some (bQ, stQ) =>
            π.size ≤ bP && π.size ≤ bQ && stP ≤ matchGas && stQ ≤ matchGas
        | _, _ => false
    | .lobSim spP cpQ =>
        match checkSimCond matchGas p q p matchGas spP, checkCond matchGas q p q matchGas cpQ with
        | some subFuel, some (bQ, stQ) =>
            π.size ≤ bQ && stQ ≤ subFuel && stQ ≤ matchGas
        | _, _ => false
  else false

/-! ### PROOF-PRODUCING SEARCHERS (Emitting Concrete Checkable `ProofTerm` / `DefProof` Witnesses) -/

/-- Direct witness synthesizer (Layer 0A). Returns `some (action, dp, minSteps)`. -/
def findDirect (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat) :
    Option (Action × DirectProof × Nat) :=
  match remGas with
  | 0 => none
  | r + 1 =>
    match cur with
    | .ret a => some (a, .ret a, 1)
    | .seqNoop _ body =>
        match findDirect matchGas self0 opp body r with
        | some (a, dp, st) => some (a, .seqNoop dp, st + 1)
        | none => none
    | .burn k body =>
        if k ≤ r then
          match findDirect matchGas self0 opp body (r - k) with
          | some (a, dp, st) => some (a, .burn dp, st + k + 1)
          | none => none
        else none
    | .eqSelf t f =>
        if opp == self0 then
          match findDirect matchGas self0 opp t r with
          | some (a, dp, st) => some (a, .eqSelfT dp, st + 1)
          | none => none
        else
          match findDirect matchGas self0 opp f r with
          | some (a, dp, st) => some (a, .eqSelfF dp, st + 1)
          | none => none
    | .eqProg tgt t f =>
        if opp == tgt then
          match findDirect matchGas self0 opp t r with
          | some (a, dp, st) => some (a, .eqProgT dp, st + 1)
          | none => none
        else
          match findDirect matchGas self0 opp f r with
          | some (a, dp, st) => some (a, .eqProgF dp, st + 1)
          | none => none
    | .ifCoin _ _ t f =>
        match findDirect matchGas self0 opp t r, findDirect matchGas self0 opp f r with
        | some (a1, dp1, st1), some (a2, dp2, st2) =>
            if a1 == a2 then some (a1, .ifCoinBoth dp1 dp2, 1 + max st1 st2) else none
        | _, _ => none
    | .ifSim subFuel onC onD _ =>
        if _h : subFuel ≤ r then
          match findDirect matchGas opp self0 opp subFuel with
          | some (.C, dpOpp, _) =>
              match findDirect matchGas self0 opp onC (r - subFuel) with
              | some (a, dp2, st2) => some (a, .ifSimC dpOpp dp2, subFuel + 1 + st2)
              | none => none
          | some (.D, dpOpp, _) =>
              match findDirect matchGas self0 opp onD (r - subFuel) with
              | some (a, dp2, st2) => some (a, .ifSimD dpOpp dp2, subFuel + 1 + st2)
              | none => none
          | none => none
        else none
    | .ifProve _ _ _ => none
    | .ifProveParam _ _ _ _ => none
    | .ifProveAndDef _ _ _ _ => none
    | .ifProveTarget _ _ _ _ => none
termination_by remGas

/-- `PA+1` defection witness synthesizer (never calls `searchCoop`). -/
def findDefBody (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat) : Option DefProof :=
  match findDirect matchGas self0 opp cur remGas with
  | some (.D, dp, _) => some (.direct dp)
  | _ =>
    match remGas with
    | 0 => none
    | r + 1 =>
      match cur with
      | .seqNoop _ body => (findDefBody matchGas self0 opp body r).map .seqNoop
      | .burn k body =>
          if k ≤ r then (findDefBody matchGas self0 opp body (r - k)).map .burn else none
      | .eqSelf t f =>
          if opp == self0 then (findDefBody matchGas self0 opp t r).map .eqSelfT
          else (findDefBody matchGas self0 opp f r).map .eqSelfF
      | .eqProg tgt t f =>
          if opp == tgt then (findDefBody matchGas self0 opp t r).map .eqProgT
          else (findDefBody matchGas self0 opp f r).map .eqProgF
      | .ifProve _ _ f | .ifProveParam _ _ _ f | .ifProveAndDef _ _ _ f =>
          match findDirect matchGas opp self0 opp matchGas,
                findDirect matchGas self0 opp f r with
          | some (.D, dpOpp, _), some (.D, dpF, _) => some (.refuteSound dpOpp dpF)
          | _, _ => none
      | _ => none

/-- Bounded defection witness searcher gated by independent `verifyDef`. -/
def searchDef (bound : Nat) (p q : Prog) (matchGas : Nat) : Option DefProof :=
  match findDefBody matchGas p q p matchGas with
  | some dp => if verifyDef bound matchGas p q dp then some dp else none
  | none => none

/-- Conditional-cooperation witness synthesizer. -/
def findCondCoopBody (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat) :
    Option (Nat × Nat × CondProof) :=
  match remGas with
  | 0 => none
  | r + 1 =>
    match cur with
    | .seqNoop _ body =>
        match findCondCoopBody matchGas self0 opp body r with
        | some (rb, st, cp) => some (rb, st + 1, .seqNoop cp)
        | none => none
    | .burn k body =>
        if k ≤ r then
          match findCondCoopBody matchGas self0 opp body (r - k) with
          | some (rb, st, cp) => some (rb, st + k + 1, .burn cp)
          | none => none
        else none
    | .eqSelf t f =>
        if opp == self0 then
          match findCondCoopBody matchGas self0 opp t r with
          | some (rb, st, cp) => some (rb, st + 1, .eqSelfT cp)
          | none => none
        else
          match findCondCoopBody matchGas self0 opp f r with
          | some (rb, st, cp) => some (rb, st + 1, .eqSelfF cp)
          | none => none
    | .eqProg tgt t f =>
        if opp == tgt then
          match findCondCoopBody matchGas self0 opp t r with
          | some (rb, st, cp) => some (rb, st + 1, .eqProgT cp)
          | none => none
        else
          match findCondCoopBody matchGas self0 opp f r with
          | some (rb, st, cp) => some (rb, st + 1, .eqProgF cp)
          | none => none
    | .ifProve b t _ =>
        match findDirect matchGas self0 opp t r with
        | some (.C, dpT, stT) => some (b, stT + 1, .ifProve dpT)
        | _ => none
    | .ifProveParam k alpha t _ =>
        let effB := k + alpha * (astSize self0 + astSize opp)
        match findDirect matchGas self0 opp t r with
        | some (.C, dpT, stT) => some (effB, stT + 1, .ifProveParam dpT)
        | _ => none
    | .ifProveAndDef bC bD t _ =>
        match searchDef bD opp defectBot matchGas, findDirect matchGas self0 opp t r with
        | some defP, some (.C, dpT, stT) => some (bC, stT + 1, .ifProveAndDef defP dpT)
        | _, _ => none
    | _ => none

def findCondCoop (p q : Prog) (matchGas : Nat) : Option (Nat × Nat × CondProof) :=
  findCondCoopBody matchGas p q p matchGas

/-- Simulation-conditional witness synthesizer. -/
def findSimCondBody (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat) :
    Option (Nat × SimCondProof) :=
  match remGas with
  | 0 => none
  | r + 1 =>
    match cur with
    | .seqNoop _ body =>
        match findSimCondBody matchGas self0 opp body r with
        | some (sf, sp) => some (sf, .seqNoop sp)
        | none => none
    | .burn k body =>
        if k ≤ r then
          match findSimCondBody matchGas self0 opp body (r - k) with
          | some (sf, sp) => some (sf, .burn sp)
          | none => none
        else none
    | .ifCoin _ _ t f =>
        match findDirect matchGas self0 opp t r, findSimCondBody matchGas self0 opp f r with
        | some (.C, dpT, _), some (sf, sE) => some (sf, .ifCoin dpT sE)
        | _, _ => none
    | .ifSim subFuel onC _ _ =>
        if subFuel ≤ r then
          match findDirect matchGas self0 opp onC (r - subFuel) with
          | some (.C, dpC, _) => some (subFuel, .ifSim dpC)
          | _ => none
        else none
    | _ => none

def findSimCond (p q : Prog) (matchGas : Nat) : Option (Nat × SimCondProof) :=
  findSimCondBody matchGas p q p matchGas

/-- Stratified bounded cooperation proof searcher emitting a concrete `ProofTerm`
    gated by the independent checker `verifyProof`. -/
def searchCoop (bound : Nat) (p q : Prog) (matchGas : Nat) : Option ProofTerm :=
  match findDirect matchGas p q p matchGas with
  | some (.C, dp, _) =>
      let π := ProofTerm.direct dp
      if verifyProof bound matchGas p q π then some π else none
  | _ =>
    match findCondCoop p q matchGas, findCondCoop q p matchGas with
    | some (_, _, cpP), some (_, _, cpQ) =>
        let π := ProofTerm.lobMutual cpP cpQ
        if verifyProof bound matchGas p q π then some π else none
    | _, _ =>
      match findSimCond p q matchGas, findCondCoop q p matchGas with
      | some (_, spP), some (_, _, cpQ) =>
          let π := ProofTerm.lobSim spP cpQ
          if verifyProof bound matchGas p q π then some π else none
      | _, _ => none

/-- Deterministic gas-bounded operational semantics of the Core IR.
    Every proof-based branch verifies the emitted `ProofTerm`/`DefProof` through
    the independent `verifyProof`/`verifyDef` kernel at runtime (zero external oracle). -/
def evalBody (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat)
    (tape : Nat → Bool) : Option Action :=
  match remGas with
  | 0 => none
  | r + 1 =>
    match cur with
    | .ret a => some a
    | .seqNoop _ body => evalBody matchGas self0 opp body r tape
    | .burn k body =>
        if k ≤ r then evalBody matchGas self0 opp body (r - k) tape else none
    | .eqSelf t f =>
        evalBody matchGas self0 opp (if opp == self0 then t else f) r tape
    | .eqProg tgt t f =>
        evalBody matchGas self0 opp (if opp == tgt then t else f) r tape
    | .ifCoin num bits t f =>
        let v := tapeVal tape bits
        let nextTape := shiftTape tape bits
        evalBody matchGas self0 opp (if v < num then t else f) r nextTape
    | .ifSim subFuel onC onD onTO =>
        match r with
        | 0 => none
        | r' + 1 =>
          let sf := min subFuel r'
          match evalBody matchGas opp self0 opp sf tape with
          | some .C => evalBody matchGas self0 opp onC (r' + 1 - sf) tape
          | some .D => evalBody matchGas self0 opp onD (r' + 1 - sf) tape
          | none    => evalBody matchGas self0 opp onTO (r' + 1 - sf) tape
    | .ifProve b t f =>
        match searchCoop b opp self0 matchGas with
        | some π =>
            if verifyProof b matchGas opp self0 π then evalBody matchGas self0 opp t r tape
            else evalBody matchGas self0 opp f r tape
        | none => evalBody matchGas self0 opp f r tape
    | .ifProveParam k alpha t f =>
        let effB := k + alpha * (astSize self0 + astSize opp)
        match searchCoop effB opp self0 matchGas with
        | some π =>
            if verifyProof effB matchGas opp self0 π then evalBody matchGas self0 opp t r tape
            else evalBody matchGas self0 opp f r tape
        | none => evalBody matchGas self0 opp f r tape
    | .ifProveAndDef bC bD t f =>
        match searchCoop bC opp self0 matchGas, searchDef bD opp defectBot matchGas with
        | some π, some dp =>
            if verifyProof bC matchGas opp self0 π && verifyDef bD matchGas opp defectBot dp then
              evalBody matchGas self0 opp t r tape
            else evalBody matchGas self0 opp f r tape
        | _, _ => evalBody matchGas self0 opp f r tape
    | .ifProveTarget b tgt t f =>
        match searchCoop b opp tgt matchGas with
        | some π =>
            if verifyProof b matchGas opp tgt π then evalBody matchGas self0 opp t r tape
            else evalBody matchGas self0 opp f r tape
        | none => evalBody matchGas self0 opp f r tape
termination_by remGas

/-- Top-level match execution of program `p` against quoted opponent `q` at match gas `G`. -/
def eval (G : Nat) (p q : Prog) (tape : Nat → Bool := zeroTape) : Option Action :=
  evalBody G p q p G tape

/-- Match outcome mapping gas exhaustion (`none`) to default `.D` (Oesterheld 2019 / Barasz 2014). -/
def playAction (G : Nat) (p q : Prog) (tape : Nat → Bool := zeroTape) : Action :=
  match eval G p q tape with
  | some a => a
  | none => .D

/-- Deliberately UNSOUND naive simulator-verifier (omits the `stQ ≤ subFuel` gas-cliff check)
    used exclusively as a positive control for CEGIS exploit synthesis. -/
def searchCoopNaiveNoGasCheck (bound : Nat) (p q : Prog) (matchGas : Nat) : Option ProofTerm :=
  match findSimCond p q matchGas, findCondCoop q p matchGas with
  | some (_, spP), some (bQ, _, cpQ) =>
      let π := ProofTerm.lobSim spP cpQ
      if π.size ≤ bound && π.size ≤ bQ then some π else none
  | _, _ => searchCoop bound p q matchGas

end OSPE.CoreIR
