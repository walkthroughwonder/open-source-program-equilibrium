# Kernel-Verified Proof-Carrying Open-Source Program Equilibrium Under Finite Compute and Proof Bounds

**Author:** Edwin Rosero  
**Repository:** https://github.com/walkthroughwonder/open-source-program-equilibrium  
**Clean-Room Verification Entrypoint:** `./verify_all.sh`  
**Canonical Verified Output:** `verified_results.json`  
**Compiled Paper:** `paper/ospe_paper.pdf` (`paper/ospe_paper.tex`)  
**Toolchain:** Lean `4.36.0` (`lake clean && lake build`), Z3 `5.0.0` (CLI) / `5.4.1`, cvc5 `1.4.2`, Hypothesis `6.170.27`

---

## 1. Raw Formal Substrate & Explicit Scope

No external `peer_cert` trust flag and no Python AST scraping are used anywhere. Agents inspect each other's actual quoted AST (`self, opp : Prog`) inside one deterministic, gas-bounded 11-constructor Core IR (`lean/OSPE/CoreIR.lean`):

`ret | eqSelf | eqProg | seqNoop | burn | ifSim | ifCoin | ifProve | ifProveParam | ifProveAndDef | ifProveTarget`

- **Operational semantics:** `evalBody (matchGas : Nat) (self0 opp cur : Prog) (remGas : Nat) (tape : Nat → Bool) : Option Action`, structurally terminating on `remGas : Nat` (`0 partial`). On `.ifSim subFuel onC onD onTO` at `remGas = r + 1`, `r = 0` exhausts gas (`none`), while `r = r' + 1` runs the inner simulation with remaining-gas-capped fuel `sf = min subFuel r'`, leaving `r - sf ≥ 1` steps for continuation—enabling a single symmetric `epsilonGFB` program to reach arbitrary finite depth `d ≥ 1` at `G = 3 * d`.
- **Proof-Carrying Architecture (`PA` → `PA+1`):**
  - **Untrusted witness production (`searchCoop`, `searchDef`):** Emits explicit, serializable AST derivation trees (`DirectProof`, `DefProof`, `CondProof`, `SimCondProof`, `ProofTerm`) with unforgeable structural derivation length `.size` (`cDiag = 4`, `cSim = 3`). For `ifProveAndDef defP dpT`, `CondProof.size` measures the Level-0 cooperation derivation (`dpT.size + 2`, bounded by `bC`), while `defP.size ≤ bD` is independently enforced by `verifyDef`.
  - **Independent zero-search kernel (`verifyProof`, `verifyDef`):** Invoked directly at runtime inside `evalBody`, validating arbitrary untrusted proof trees against quoted ASTs `(p, q)` and enforcing gas-cliff accounting (`steps(Q) ≤ subFuel`) plus size bounds.
- **Explicit Scope Boundary:** `verifyProof` / `verifyDef` mechanize a decidable, sound two-level reflection fragment (`PA` → `PA+1`) over `Prog` (not unbounded Peano Arithmetic theorem proving); gas exhaustion (`none`) maps to default `.D`; our $\eta(d, \epsilon)$-Nash theorem bounds all 1-ply simulation-transparent mixed strategies $Q_p$ (noting that gas-probing open-source opponents can distinguish top-level gas `G` from simulated `sf`).

---

## 2. Lean 4.36.0 Kernel Axiom Audit (72/72 Theorems, `0 sorryAx`, `0` Custom Axioms)

Audited via `lake env lean lean/OSPE/AxiomAudit.lean`: every theorem reduces strictly to `{propext, Quot.sound}` or `{propext, Classical.choice, Quot.sound}` (with 5 theorems depending on **zero axioms**, and all 33 theorems in `OSPE/Soundness.lean` + `OSPE/GasProbe.lean` strictly constructive):

- **`OSPE/GLModal.lean` (16 theorems):** General `GLFrame W` Kripke semantics (arbitrary transitive, conversely well-founded frames via `WellFounded.induction`): `GLFrame.irrefl` (0 axioms), `gl_lob_theorem` (0 axioms), `gl_modal_fixed_point_unique`, `barasz_thm47_rank0_impossibility` (rank-0 = no third-party bot references: cooperating with `FairBot` implies cooperating with `CoopBot`), `evalGL_iff_satGL_natChain` (bridge to `(Nat, <)` justified by letterless rank invariance), plus all 11 canonical Barasz matrix/equivalence theorems.
- **`OSPE/Soundness.lean` (21 theorems — ALL strictly constructive `[propext, Quot.sound]`):** `checkDirect_sound`, `findDirect_complete`, `searchDef_complete`, `searchCoop_emits_verified`, `searchCoop_complete`, `verifyProof_sound`, `searchCoop_sound`, `verifyDef_sound`, `searchDef_sound`, `verifyProof_rejects_forged_defectbot`, `verifyProof_rejects_forged_gasbomb` (generalized to all `b`, `sf < 6`, `G ≥ sf + 2`), `fairbot_unexploitable`, `param_lob_unexploitable`, `prudentbot_unexploitable`, `prudentbot_defects_against_coopbot`, `fairbot_exact_threshold` (`G ≥ 2`), `fixed_fairbot_impossibility`, `param_lob_universal_padding` (`G ≥ max(L₁, L₂) + 2`), `fairbot_egfb_gas_cliff`, `justbot_exploited_witness`, `naive_sim_exploited_by_gasbomb`.
- **`OSPE/Oesterheld.lean` (23 theorems):** `egfb_vs_defectbot_exact_count`, `egfb_symmetric_self_exact_depth`, `egfb_vs_coopbot_always_coop`, `egfb_toC_exploited_by_delayDefect`, `oesterheld_indep_vs_additive_gap`, `oesterheld_indep_eq_corr_of_additive`, `oesterheld_finite_depth_impossibility_dichotomy`, `oesterheld_nash_exact_boundary`, `oesterheld_threshold_gap_identity`, `oesterheld_randomized_deviation_iff`, `oesterheld_axelrod_counterexample` (0 axioms), `oesterheld_general_d_db_resist_iff`, `oesterheld_general_d_db_resist_monotone`, `oesterheld_general_d_db_resist_strict_ceiling`, `oesterheld_two_thirds_impossible_finite_d`, `oesterheld_small_d_zero_plateau`, `nat_bernoulli_ratio`, `oesterheld_critical_depth_exists`, `oesterheld_eta_nash_bound`, `oesterheld_finite_depth_impossibility_d1`, `oesterheld_finite_depth_boundary_d2`, `oesterheld_concrete_critical_depths` (0 axioms), `oesterheld_prudentbot_compat_boundary`.
- **`OSPE/GasProbe.lean` (12 theorems — ALL strictly constructive `[propext, Quot.sound]`):** `gasProbe_inner_always_cooperates`, `egfb_halts_at_fuel_3`, `egfb_toC_halts_at_fuel_3`, `egfb_cooperates_against_gasProbe`, `gasProbe_defects_against_egfb`, `egfb_universally_exploited_by_gasProbe`, `egfb_toC_universally_exploited_by_gasProbe`, `proof_carrying_immune_to_gasProbe`, `nplayer_general_d_db_resist_iff`, `nplayer_ceiling_fails_finite_d`, `nplayer_db_payoff_strictly_decreases`, `nplayer_concrete_n3_witness` (0 axioms).

---

## 3. Concrete Proof-Carrying Witnesses (`ospe summary`)

| Interaction / Forged Attack | Size | Bound | `verifyProof` / `verifyDef` | Serialized Derivation Tree S-Expression |
| :--- | :---: | :---: | :---: | :--- |
| `FairBot_12` ⊢ `FairBot_12` | 8 | 12 | `true` | `(lobMutual (cProve (dRet C)) (cProve (dRet C)))` |
| `PrudentBot_14_10` ⊢ `FairBot_12` (C) | 9 | 14 | `true` | `(lobMutual (cProve (dRet C)) (cPrudent (refutePA1 (dRet D) (dRet D)) (dRet C)))` |
| `PrudentBot_14_10` ⊢ `FairBot_12(DB)` (D) | 4 | 10 | `true` | `(refutePA1 (dRet D) (dRet D))` |
| `ParamLob_2_1` ⊢ `Pad5(ParamLob_2_1)` | 13 | 13 | `true` | `(lobMutual (cNoop (cNoop (cNoop (cNoop (cNoop (cProveParam (dRet C))))))) (cProveParam (dRet C)))` |
| `FairBot_12` ⊢ `EpsGFB_1_2_f4` | 9 | 12 | `true` | `(lobSim (sCoin (dRet C) (sSim (dRet C))) (cProve (dRet C)))` |
| Forged `DefectBot` proof | 1 | 100 | `false` | `(direct (dRet C))` — rejected (`verifyProof_rejects_forged_defectbot`) |
| Forged GasBomb (`simBot 2`, `G=20`) | 7 | 100 | `false` | `(lobSim (sSim (dRet C)) (cBurn (cProve (dRet C))))` — rejected (`stQ = 6 > subFuel = 2`) |

---

## 4. Exact Barasz et al. (2014) 6×6 GL Provability-Logic Matrix (`w = 6`)

Evaluated on `natChainFrame = (Nat, <)` (`OSPE/GLModal.lean`, exact across all finite GL frames by letterless rank invariance; PD payoffs `(3,4,1,0)`):

| Row \ Col | CoopBot | DefectBot | FairBot | PrudentBot | WaitFairBot2 | TrollBot |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **CoopBot** | C,C (3,3) | C,D (0,4) | C,C (3,3) | C,D (0,4) | C,C (3,3) | C,C (3,3) |
| **DefectBot** | D,C (4,0) | D,D (1,1) | D,D (1,1) | D,D (1,1) | D,D (1,1) | D,D (1,1) |
| **FairBot** | C,C (3,3) | D,D (1,1) | C,C (3,3) | C,C (3,3) | D,D (1,1) | D,D (1,1) |
| **PrudentBot** | D,C (4,0) | D,D (1,1) | C,C (3,3) | C,C (3,3) | D,D (1,1) | D,D (1,1) |
| **WaitFairBot2** | C,C (3,3) | D,D (1,1) | D,D (1,1) | D,D (1,1) | C,C (3,3) | D,D (1,1) |
| **TrollBot** | C,C (3,3) | D,D (1,1) | D,D (1,1) | D,D (1,1) | D,D (1,1) | D,D (1,1) |

---

## 5. Automated Dual-Solver CEGIS Synthesis (`Z3` + `cvc5`) & Fuzzing

Eight standalone `QF_LIA` SMT-LIB 2.6 files (`smt/01_*.smt2`–`smt/08_*.smt2`) encode the full 11-constructor Core IR grammar up to depth 2 (13 AST nodes) for exploit synthesis, depth-5 wrapper chains for deadlock synthesis, and exact gas-probing synthesis against `ε-GFB`:

| Query (`.smt2`) | Defender | Z3 CLI | cvc5 | Lean 4 Binary Execution of Synthesized Witness |
| :--- | :--- | :---: | :---: | :--- |
| `01_exploit_fairbot12` | `FairBot_12` | `unsat` | `unsat` | Bounded-completeness non-exploitability confirmed |
| `02_exploit_param_lob` | `ParamLob_2_1` | `unsat` | `unsat` | Bounded-completeness non-exploitability confirmed |
| `03_exploit_prudentbot` | `PrudentBot_14_10` | `unsat` | `unsat` | Bounded-completeness non-exploitability confirmed |
| `04_synth_exploit_justbot` | `JustBot_FB10` | `sat` | `sat` | **Z3:** `(ifProveAndDef 18 4 (eqProg (ifProveTarget 10 (ifProve 10 (ret C) (ret D)) (ret C) (ret D)) (ret D) (ret C)) (ifProveAndDef 19 3 (ret C) (ret D)))` → `(C, D)`; **cvc5:** `(ifProveAndDef 10 4 (eqProg (ifProve 10 (ret C) (ret D)) (ret C) (ret D)) (ifSim 1 (ret C) (ret C) (ret D)))` → `(C, D)` |
| `05_synth_exploit_naive_sim` | `Burn3_FB12_NaiveNoGas` | `sat` | `sat` | **Z3:** `(burn 0 (ifSim 0 (ret C) (ret C) (ret D)))`; **cvc5:** `(burn 7 (ifSim 3 (ret C) (ret C) (ret D)))` → `naive=1`, `sound=0`, `eval(Q,A)=D` |
| `06_exploit_sound_burn3_fairbot` | `Burn3_FB12_Sound` | `unsat` | `unsat` | Adding `stQ ≤ subFuel` closes the entire grammar against gas-cliff exploits |
| `07_synth_deadlock_fairbot10_vs_param_lob` | `FairBot_10` vs `ParamLob_2_1` | `sat` | `sat` | Both synthesized padded fair `Q*` forcing `FairBot_10 → (D, D)` while `ParamLob_2_1 → (C, C)` |
| `08_synth_gasprobe_egfb` | `EpsGFB_5_8_f12` | `sat` | `sat` | **Z3:** `(burn 5 (ifSim 3 (ret D) (ret D) (ret C)))`; **cvc5:** `(burn 6 (ifSim 3 (ret D) (ret D) (ret C)))` → `8/8` `(C, D)` on both `ε-GFB` variants, `0/3` on proof-carrying agents |

- **SMT Encoder Faithfulness Audit:** `40/40` random concrete AST instantiations matched the compiled Lean 4 binary (`0` mismatches).
- **Deterministic Hypothesis Differential Fuzzing (`scripts/diff_fuzz.py`, `@seed(20260401), database=None`):** `1,200` randomized Core IR pairs (`20,375` AST nodes covering all 11 constructors), `0` mismatches between `.lake/build/bin/ospe eval-batch` and `scripts/core_ir_ref.py`, `0` runtime soundness violations.

---

## 6. Tight Two-Sided Phase Boundaries, Timeout Dichotomy & General-$d$ Oesterheld Theory

1. **Critch Proof-Length Threshold (`fairbot_exact_threshold`):** For all `G ≥ 2`, `eval G (fairBot k) (fairBot k) = some .C ↔ k ≥ 8` (`k = 7 → D`, `k = 8 → C`).
2. **Fixed-Budget Impossibility vs. Parametric Recovery (`fixed_fairbot_impossibility`, `param_lob_universal_padding`):** `FairBot(12)` cooperates with `padProg L (FairBot 30)` for `L ≤ 4` and collapses to `(D, D)` for all `L ≥ 5`, whereas `ParamLobBot(2, 1)` cooperates `(C, C)` for all `L₁, L₂ ∈ ℕ` at `G ≥ max(L₁, L₂) + 2`.
3. **Simulation Gas-Cliff (`fairbot_egfb_gas_cliff`):** `FairBot(12)` vs. `ε-GFB(subFuel)` yields probability-1 `(C, C)` iff `subFuel ≥ 2` (`burn 3 (FairBot 12)` vs. `SimBot(subFuel)` flips from `(D, D)` at `subFuel = 5` to `(C, C)` at `subFuel = 6`).
4. **Finite-Depth Timeout-Fallback Impossibility Dichotomy (`oesterheld_finite_depth_impossibility_dichotomy`, `egfb_vs_coopbot_always_coop`, `egfb_toC_exploited_by_delayDefect`):**
   - Neither timeout fallback yields an exact Nash equilibrium at any finite `d ≥ 1`, `ε ∈ (0, 1)` under any standard PD (`R > P`, `T > R`, `2R ≥ T + S`): fallback `D` is strictly beaten by `DefectBot` at `d = 1` and strictly beaten by `CoopBot` (earning `R > U_self(d)` under both correlated/additive and independent tapes) at every `d ≥ 2`; fallback `C` (`epsilonGFB_toC`) is exploited with probability 1 to `(C, D)` (earning `T > R`) by `delayDefect sf = burn (sf + 1) (ret .D)` (`[0, 8, 0, 0]` confirmed live at `G = 20`).
5. **Full Randomized-Deviation Bound & Axelrod Counterexample (`oesterheld_randomized_deviation_iff`, `oesterheld_threshold_gap_identity`, `oesterheld_axelrod_counterexample`):**
   - Every 1-ply mixed strategy earns `≤ R` iff `ε ≤ min((R - P)/(T - P), (2R - T - S)/(R - S))`, differing by the factor `(T - R)((S + T) - (R + P))`. On Axelrod's PD `(3,5,1,0)` at `ε = 1/2`, `DefectBot` ties (`3 = 3`) while a 50/50 randomizer earns `25/8 = 3.125 > 3`.
6. **General-$d$ DefectBot-Resistance, Small-$d$ Zero-Plateau & Exact $\eta(d, \epsilon)$-Nash (`oesterheld_general_d_db_resist_iff`, `oesterheld_small_d_zero_plateau`, `oesterheld_two_thirds_impossible_finite_d`, `oesterheld_critical_depth_exists`, `oesterheld_eta_nash_bound`):**
   - On correlated tapes or additive PD (`S + T = R + P`, where `U_indep(d) = U_corr(d)` identically), DefectBot-resistance holds iff `(1 - (1 - ε)^d)(R - P) ≥ ε(T - P)`. Across the entire small-$d$ plateau `d ≤ (T - P)/(R - P)` (e.g., `d = 1` on `(3,4,1,0)` and `d ∈ {1, 2}` on Axelrod's `(3,5,1,0)`), *no* `ε ∈ (0, 1)` achieves DefectBot-resistance. Likewise, the infinite-depth ceiling `ε = 2/3` fails at *every* finite `d ≥ 1`, while every strictly interior `ε < 2/3` achieves DefectBot-resistance at and above a finite critical depth `d*` (`1/4 → 2`, `1/2 → 2`, `5/8 → 3`, `21/32 → 4`), and achieves exact $\eta(d, \epsilon)$-Nash equilibrium over all 1-ply mixed deviations with $\eta_{\text{corr}}(d, \epsilon) = (1 - \epsilon)^d (R - P) \to 0$ exponentially in `d`.
   - **Symmetric 2-Player Core IR Separation at `ε = 5/8` (`E = epsilonGFB 5 3 12` vs `E`):** At `d = 2` (`G = 6`), `(cc, cd, dc, dd) = (55, 0, 0, 9)` → payoff `174/64 < 184/64` (`db_resist_d2 = false`); at `d = 3` (`G = 9`), `(cc, cd, dc, dd) = (485, 0, 0, 27)` → true 2-player payoff `1482/512 > 1472/512` (`db_resist_d3 = true`, exact $\eta(3, 5/8) = 54/512 = 27/256$ against `CoopBot`).
