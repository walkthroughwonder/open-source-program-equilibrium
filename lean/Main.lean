import OSPE

open OSPE.GLModal
open OSPE.CoreIR
open OSPE.Oesterheld
open OSPE.GasProbe

/-! Simple deterministic S-expression parser for Core IR `Prog`, enabling
    differential fuzzing and direct Lean-kernel execution of Z3/cvc5 CEGIS witnesses. -/

def tokenize (s : String) : List String :=
  let s' := (s.replace "(" " ( ").replace ")" " ) "
  s'.splitOn " " |>.filter (fun t => !t.isEmpty)

partial def parseProgToks : List String → Option (Prog × List String)
  | [] => none
  | "(" :: op :: rest =>
    match op with
    | "ret" =>
      match rest with
      | "C" :: ")" :: r => some (.ret .C, r)
      | "D" :: ")" :: r => some (.ret .D, r)
      | _ => none
    | "eqSelf" => do
      let (t, r1) ← parseProgToks rest
      let (f, r2) ← parseProgToks r1
      match r2 with | ")" :: r3 => some (.eqSelf t f, r3) | _ => none
    | "eqProg" => do
      let (tgt, r1) ← parseProgToks rest
      let (t, r2) ← parseProgToks r1
      let (f, r3) ← parseProgToks r2
      match r3 with | ")" :: r4 => some (.eqProg tgt t f, r4) | _ => none
    | "seqNoop" =>
      match rest with
      | nStr :: r1 => do
        let n ← nStr.toNat?
        let (body, r2) ← parseProgToks r1
        match r2 with | ")" :: r3 => some (.seqNoop n body, r3) | _ => none
      | _ => none
    | "burn" =>
      match rest with
      | nStr :: r1 => do
        let n ← nStr.toNat?
        let (body, r2) ← parseProgToks r1
        match r2 with | ")" :: r3 => some (.burn n body, r3) | _ => none
      | _ => none
    | "ifSim" =>
      match rest with
      | sfStr :: r1 => do
        let sf ← sfStr.toNat?
        let (onC, r2) ← parseProgToks r1
        let (onD, r3) ← parseProgToks r2
        let (onTO, r4) ← parseProgToks r3
        match r4 with | ")" :: r5 => some (.ifSim sf onC onD onTO, r5) | _ => none
      | _ => none
    | "ifCoin" =>
      match rest with
      | numStr :: bitsStr :: r1 => do
        let num ← numStr.toNat?
        let bits ← bitsStr.toNat?
        let (t, r2) ← parseProgToks r1
        let (f, r3) ← parseProgToks r2
        match r3 with | ")" :: r4 => some (.ifCoin num bits t f, r4) | _ => none
      | _ => none
    | "ifProve" =>
      match rest with
      | bStr :: r1 => do
        let b ← bStr.toNat?
        let (t, r2) ← parseProgToks r1
        let (f, r3) ← parseProgToks r2
        match r3 with | ")" :: r4 => some (.ifProve b t f, r4) | _ => none
      | _ => none
    | "ifProveParam" =>
      match rest with
      | kStr :: aStr :: r1 => do
        let k ← kStr.toNat?
        let a ← aStr.toNat?
        let (t, r2) ← parseProgToks r1
        let (f, r3) ← parseProgToks r2
        match r3 with | ")" :: r4 => some (.ifProveParam k a t f, r4) | _ => none
      | _ => none
    | "ifProveAndDef" =>
      match rest with
      | bcStr :: bdStr :: r1 => do
        let bc ← bcStr.toNat?
        let bd ← bdStr.toNat?
        let (t, r2) ← parseProgToks r1
        let (f, r3) ← parseProgToks r2
        match r3 with | ")" :: r4 => some (.ifProveAndDef bc bd t f, r4) | _ => none
      | _ => none
    | "ifProveTarget" =>
      match rest with
      | bStr :: r1 => do
        let b ← bStr.toNat?
        let (tgt, r2) ← parseProgToks r1
        let (t, r3) ← parseProgToks r2
        let (f, r4) ← parseProgToks r3
        match r4 with | ")" :: r5 => some (.ifProveTarget b tgt t f, r5) | _ => none
      | _ => none
    | _ => none
  | _ => none

def parseProg (s : String) : Option Prog :=
  match parseProgToks (tokenize s) with
  | some (p, []) => some p
  | _ => none

def optActStr : Option Action → String
  | some .C => "C"
  | some .D => "D"
  | none => "TIMEOUT"

def jsonQuote (s : String) : String := "\"" ++ s ++ "\""

def joinComma (xs : List String) : String := String.intercalate ", " xs

def boolActStr (b : Bool) : String := if b then "C" else "D"

def glMatrixJson : String :=
  let bots := canonicalSix ++ [.JustBot]
  let rows := bots.map fun a =>
    let cells := bots.map fun b =>
      let actA := glAction a b standardWorld
      let actB := glAction b a standardWorld
      let (uA, uB) := pdPayoff actA actB
      s!"\"{b.name}\": \{\"a\": \"{boolActStr actA}\", \"b\": \"{boolActStr actB}\", \"payoff\": [{uA}, {uB}]}"
    s!"\"{a.name}\": \{" ++ joinComma cells ++ "}"
  "{" ++ joinComma rows ++ "}"

def coreBots : List (String × Prog) :=
  [ ("CoopBot", coopBot)
  , ("DefectBot", defectBot)
  , ("CliqueBot", cliqueBot)
  , ("FairBot_12", fairBot 12)
  , ("Pad5_FairBot_20", padProg 5 (fairBot 20))
  , ("ParamLob_2_1", paramLobBot 2 1)
  , ("Pad5_ParamLob_2_1", padProg 5 (paramLobBot 2 1))
  , ("PrudentBot_14_10", prudentBot 14 10)
  , ("JustBot_FB10", justBot (fairBot 10) 10)
  , ("TrollBot_10", trollBot 10)
  , ("SimBot_4", simBot 4)
  , ("EpsGFB_1_2_f4", epsilonGFB 1 1 4)
  ]

def coreMatrixJson : String :=
  let G := 30
  let rows := coreBots.map fun (nA, pA) =>
    let cells := coreBots.map fun (nB, pB) =>
      let rA := optActStr (eval G pA pB zeroTape)
      let rB := optActStr (eval G pB pA zeroTape)
      s!"\"{nB}\": \{\"a\": \"{rA}\", \"b\": \"{rB}\"}"
    s!"\"{nA}\": \{" ++ joinComma cells ++ "}"
  "{" ++ joinComma rows ++ "}"

def critchSweepJson : String :=
  let G := 30
  let ks := List.range 13
  let selfSweep := ks.map fun k =>
    let r := optActStr (eval G (fairBot k) (fairBot k) zeroTape)
    s!"\{\"k\": {k}, \"outcome\": \"{r}\"}"
  let ls := List.range 11
  let padSweep := ls.map fun L =>
    let rFixedA := optActStr (eval G (fairBot 12) (padProg L (fairBot 30)) zeroTape)
    let rFixedB := optActStr (eval G (padProg L (fairBot 30)) (fairBot 12) zeroTape)
    let rParamA := optActStr (eval G (paramLobBot 2 1) (padProg L (paramLobBot 2 1)) zeroTape)
    let rParamB := optActStr (eval G (padProg L (paramLobBot 2 1)) (paramLobBot 2 1) zeroTape)
    s!"\{\"L\": {L}, \"fixed_FB12\": [\"{rFixedA}\", \"{rFixedB}\"], \"param_Lob_2_1\": [\"{rParamA}\", \"{rParamB}\"]}"
  let fuels := List.range 8
  let gasSweep := fuels.map fun sf =>
    let rFB := optActStr (eval 30 (fairBot 12) (epsilonGFB 1 1 sf) zeroTape)
    let rEG0 := optActStr (eval 30 (epsilonGFB 1 1 sf) (fairBot 12) (natTape 0))
    let rEG1 := optActStr (eval 30 (epsilonGFB 1 1 sf) (fairBot 12) (natTape 1))
    let rBurnFB := optActStr (eval 30 (Prog.burn 3 (fairBot 12)) (simBot sf) zeroTape)
    let rBurnSim := optActStr (eval 30 (simBot sf) (Prog.burn 3 (fairBot 12)) zeroTape)
    s!"\{\"subFuel\": {sf}, \"FB12_vs_eGFB\": [\"{rFB}\", \"{rEG0}\", \"{rEG1}\"], \"burn3_FB12_vs_Sim\": [\"{rBurnFB}\", \"{rBurnSim}\"]}"
  s!"\{\"fairbot_self_k_sweep\": [{joinComma selfSweep}], \"padding_L_sweep\": [{joinComma padSweep}], \"gas_cliff_sweep\": [{joinComma gasSweep}]}"

/-- Exact 2-player symmetric enumeration of `E = epsilonGFB num bits 12` against `defectBot`,
    against `coopBot`, and against ITSELF `(E, E)` at exact depths `d = 2` (`G = 6`) and
    `d = 3` (`G = 9`), computing BOTH players' actions `(eval G E E t, eval G E E t)` explicitly
    via `countOutcomes` (tallying `(cc, cd, dc, dd)` with zero symmetric extrapolation). -/
def oesterheldSweepJson : String :=
  let cases : List (Nat × Nat × String) :=
    [(1, 2, "1/4"), (1, 1, "1/2"), (5, 3, "5/8"), (3, 2, "3/4")]
  let entries := cases.map fun (num, bits, label) =>
    let denom := 2 ^ bits
    let e := epsilonGFB num bits 12
    let cVsDB := countCoop 30 e defectBot bits
    let (ccCB, cdCB, dcCB, ddCB) := countOutcomes 9 e coopBot bits
    let (cc2, cd2, dc2, dd2) := countOutcomes 6 e e (2 * bits)
    let totalD2 := 2 ^ (2 * bits)
    let (cc3, cd3, dc3, dd3) := countOutcomes 9 e e (3 * bits)
    let totalD3 := 2 ^ (3 * bits)
    let dbPayNum := num * 4 + (denom - num) * 1
    let selfD2PayNum := cc2 * 3 + cd2 * 0 + dc2 * 4 + dd2 * 1
    let dbD2PayNum := denom * dbPayNum
    let selfD3PayNum := cc3 * 3 + cd3 * 0 + dc3 * 4 + dd3 * 1
    let dbD3PayNum := denom * denom * dbPayNum
    let etaD2Num := 3 * totalD2 - selfD2PayNum
    let etaD3Num := 3 * totalD3 - selfD3PayNum
    s!"\{\"eps\": \"{label}\", \"num\": {num}, \"denom\": {denom}, \"exact_coop_vs_DB\": {cVsDB}, \"coopbot_vs_e_d3_outcomes\": [{ccCB}, {cdCB}, {dcCB}, {ddCB}], \"sym_d2_outcomes\": [{cc2}, {cd2}, {dc2}, {dd2}], \"total_tapes_d2\": {totalD2}, \"sym_d3_outcomes\": [{cc3}, {cd3}, {dc3}, {dd3}], \"total_tapes_d3\": {totalD3}, \"db_payoff_num\": {dbPayNum}, \"self_d2_payoff_num\": {selfD2PayNum}, \"db_d2_payoff_num\": {dbD2PayNum}, \"self_d3_payoff_num\": {selfD3PayNum}, \"db_d3_payoff_num\": {dbD3PayNum}, \"eta_d2_num\": {etaD2Num}, \"eta_d3_num\": {etaD3Num}, \"db_resist_d2\": {if selfD2PayNum ≥ dbD2PayNum then "true" else "false"}, \"db_resist_d3\": {if selfD3PayNum ≥ dbD3PayNum then "true" else "false"}, \"db_resist_inf\": {if dbPayNum ≤ 3 * denom then "true" else "false"}}"
  s!"[{joinComma entries}]"

def dichotomyWitnessesJson : String :=
  let eToC := epsilonGFB_toC 5 3 4
  let dd := delayDefect 4
  let (ccDD, cdDD, dcDD, ddDD) := countOutcomes 20 eToC dd 3
  let axDB := dbPayoffD 5 1 1 2 1
  let axMix := mixedPayoffAgainstEGFB 3 5 1 0 1 2 1 2
  s!"\{\"toC_vs_delayDefect_outcomes\": [{ccDD}, {cdDD}, {dcDD}, {ddDD}], \"axelrod_eps_half_db_num\": {axDB}, \"axelrod_eps_half_db_denom\": 2, \"axelrod_eps_half_mix50_num\": {axMix}, \"axelrod_eps_half_mix50_denom\": 8}"

def criticalDepthsJson : String :=
  let cases : List (Nat × Nat × String) :=
    [(1, 4, "1/4"), (1, 2, "1/2"), (5, 8, "5/8"), (21, 32, "21/32"), (2, 3, "2/3"), (3, 4, "3/4")]
  let entries := cases.map fun (num, denom, label) =>
    let dStar := findCritDepth 4 3 1 num denom 25 1
    let dStr := match dStar with | some d => toString d | none => "null"
    let belowCeiling := num * 3 < denom * 2
    s!"\{\"eps\": \"{label}\", \"num\": {num}, \"denom\": {denom}, \"strictly_below_2_3\": {if belowCeiling then "true" else "false"}, \"critical_depth_d_star\": {dStr}}"
  s!"[{joinComma entries}]"

def proofWitnessEntry (name : String) (bound G : Nat) (p q : Prog) : String :=
  match searchCoop bound p q G with
  | some π =>
      let ok := verifyProof bound G p q π
      s!"\{\"case\": \"{name}\", \"found\": true, \"verified\": {if ok then "true" else "false"}, \"size\": {π.size}, \"bound\": {bound}, \"sexpr\": \"{π.toSexpr}\"}"
  | none =>
      s!"\{\"case\": \"{name}\", \"found\": false, \"verified\": false, \"size\": null, \"bound\": {bound}, \"sexpr\": null}"

def defWitnessEntry (name : String) (bound G : Nat) (p q : Prog) : String :=
  match searchDef bound p q G with
  | some dp =>
      let ok := verifyDef bound G p q dp
      s!"\{\"case\": \"{name}\", \"found\": true, \"verified\": {if ok then "true" else "false"}, \"size\": {dp.size}, \"bound\": {bound}, \"sexpr\": \"{dp.toSexpr}\"}"
  | none =>
      s!"\{\"case\": \"{name}\", \"found\": false, \"verified\": false, \"size\": null, \"bound\": {bound}, \"sexpr\": null}"

def proofWitnessesJson : String :=
  let fb12 := fairBot 12
  let pb14 := prudentBot 14 10
  let pl21 := paramLobBot 2 1
  let padPl := padProg 5 pl21
  let egfb := epsilonGFB 1 1 4
  let effB := 2 + 1 * (astSize pl21 + astSize padPl)
  let forgedDB := verifyProof 100 30 defectBot fb12 (.direct (.ret .C))
  let forgedGB := verifyProof 100 20 (simBot 2) (.burn 3 fb12)
      (.lobSim (.ifSim (.ret .C)) (.burn (.ifProve (.ret .C))))
  let coopEntries :=
    [ proofWitnessEntry "FairBot12_proves_FairBot12" 12 30 fb12 fb12
    , proofWitnessEntry "PrudentBot14_10_proves_FairBot12_coop" 14 30 fb12 pb14
    , proofWitnessEntry "ParamLob2_1_proves_Pad5_ParamLob2_1" effB 30 padPl pl21
    , proofWitnessEntry "FairBot12_proves_EpsGFB_1_2_f4" 12 30 egfb fb12
    ]
  let defEntry := defWitnessEntry "PrudentBot14_10_proves_FairBot12_def_vs_DB" 10 30 fb12 defectBot
  s!"\{\"coop_proofs\": [{joinComma coopEntries}], \"def_proofs\": [{defEntry}], \"forged_defectbot_rejected\": {if !forgedDB then "true" else "false"}, \"forged_gasbomb_rejected\": {if !forgedGB then "true" else "false"}}"

def gasProbeSeparationJson : String :=
  let egfb := epsilonGFB 5 3 12
  let egfbToC := epsilonGFB_toC 5 3 12
  let qProbe := universalGasProbeBot 9
  let (ccE, cdE, dcE, ddE) := countOutcomes 12 egfb qProbe 3
  let (ccToC, cdToC, dcToC, ddToC) := countOutcomes 12 egfbToC qProbe 3
  let fbA := optActStr (eval 12 (fairBot 12) qProbe zeroTape)
  let fbQ := optActStr (eval 12 qProbe (fairBot 12) zeroTape)
  let plA := optActStr (eval 12 (paramLobBot 2 1) qProbe zeroTape)
  let plQ := optActStr (eval 12 qProbe (paramLobBot 2 1) zeroTape)
  let pbA := optActStr (eval 12 (prudentBot 14 10) qProbe zeroTape)
  let pbQ := optActStr (eval 12 qProbe (prudentBot 14 10) zeroTape)
  let n3Self := selfPayoffD 3 1 3 4 2
  let n3DB := nPlayerDBPayoff 4 1 3 4 3
  let n2DB := nPlayerDBPayoff 4 1 3 4 2
  s!"\{\"G\": 12, \"subFuel\": 12, \"eff\": 9, \"egfb_5_8_vs_gasProbe_outcomes\": [{ccE}, {cdE}, {dcE}, {ddE}], \"egfb_toC_5_8_vs_gasProbe_outcomes\": [{ccToC}, {cdToC}, {dcToC}, {ddToC}], \"fairbot12_vs_gasProbe\": [\"{fbA}\", \"{fbQ}\"], \"paramlob21_vs_gasProbe\": [\"{plA}\", \"{plQ}\"], \"prudentbot1410_vs_gasProbe\": [\"{pbA}\", \"{pbQ}\"], \"nplayer_eps_3_4_d2_self_num\": {n3Self}, \"nplayer_eps_3_4_n3_db_num\": {n3DB}, \"nplayer_eps_3_4_n2_db_num\": {n2DB}}"

def summaryJson : String :=
  s!"\{\"gl_standard_world\": {standardWorld}, \"gl_modal_matrix\": {glMatrixJson}, \"core_ir_matrix\": {coreMatrixJson}, \"phase_boundaries\": {critchSweepJson}, \"oesterheld_exact_enumeration\": {oesterheldSweepJson}, \"oesterheld_critical_depths\": {criticalDepthsJson}, \"oesterheld_dichotomy_witnesses\": {dichotomyWitnessesJson}, \"proof_carrying_witnesses\": {proofWitnessesJson}, \"gas_probe_and_nplayer_v11\": {gasProbeSeparationJson}}"

def handleBatchLine (line : String) : String :=
  let parts := line.splitOn " | "
  match parts with
  | [hdr, sP, sQ] =>
    match hdr.splitOn " " |>.filter (fun t => !t.isEmpty) with
    | [gStr, seedStr, bStr] =>
      match gStr.toNat?, seedStr.toNat?, bStr.toNat?, parseProg sP, parseProg sQ with
      | some G, some seed, some b, some p, some q =>
        let t := natTape seed
        let aP := optActStr (eval G p q t)
        let aQ := optActStr (eval G q p t)
        let cP := match searchCoop b p q G with | some _ => "1" | none => "0"
        let cQ := match searchCoop b q p G with | some _ => "1" | none => "0"
        let dP := match searchDef b p q G with | some _ => "1" | none => "0"
        let nP := match searchCoopNaiveNoGasCheck b p q G with | some _ => "1" | none => "0"
        s!"OK {aP} {aQ} {cP} {cQ} {dP} {nP}"
      | _, _, _, _, _ => "ERR parse"
    | _ => "ERR header"
  | _ => "ERR format"

partial def runBatch (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then pure ()
  else
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      IO.println (handleBatchLine trimmed)
    runBatch stdin

def main (args : List String) : IO Unit := do
  match args with
  | ["summary"] => IO.println summaryJson
  | ["eval-batch"] =>
    let stdin ← IO.getStdin
    runBatch stdin
  | _ =>
    IO.println "Usage: ospe [summary | eval-batch]"
