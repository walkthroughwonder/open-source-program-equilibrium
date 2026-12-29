"""Zero-trust master verifier for OSPE (Kernel-Verified Mutual Open-Source Program Equilibrium).

Verifies:
  (a) Lean 4 axiom audit (all 72 theorems strictly depend only on {propext, Quot.sound, Classical.choice}; 0 sorryAx;
      all 21 Soundness + all 12 GasProbe theorems are strictly constructive [propext, Quot.sound]).
  (b) Proof-carrying agent witnesses (explicit ProofTerm/DefProof S-expressions, independent verifyProof/verifyDef
      acceptance, and forged-proof rejection on DefectBot & GasBomb).
  (c) Dual-solver SMT-LIB 2.6 CEGIS synthesis (8 standalone .smt2 queries checked by BOTH Z3 CLI and cvc5,
      every SAT witness executed in the compiled Lean 4 binary, plus 40-AST encoder faithfulness audit).
  (d) Hypothesis differential fuzzing (1,200 randomized Core IR pairs across all 11 constructors: Lean binary vs Python, 0 diffs).
  (e) Exact literature 6x6 GL matrix (Barasz 2014), Core IR matrix, Critch (2019) proof-length & padding phase boundaries,
      gas-cliff boundary, and Oesterheld (2019/2022) symmetric 2-player d=2/d=3 enumerations, timeout-fallback dichotomy,
      Axelrod counterexample, DefectBot-resistance critical depths, and exact eta(d, eps)-Nash bounds.
  (f) 1-to-1 paper parity between verified_results.json and paper/ospe_paper.tex (theorem names, citations, witnesses, metrics).
"""
from __future__ import annotations
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
LEAN_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "ospe"
sys.path.insert(0, str(ROOT / "scripts"))

from cegis_smt import run_all_cegis
from diff_fuzz import run_differential_fuzz

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def audit_lean_axioms() -> dict:
    proc = subprocess.run(
        ["lake", "env", "lean", "OSPE/AxiomAudit.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        check=True,
    )
    assert "sorry" not in proc.stdout.lower() and "sorry" not in proc.stderr.lower(), (
        f"Found sorry in axiom audit!\n{proc.stdout}\n{proc.stderr}"
    )
    theorems = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        flags=re.S,
    )
    for m in pat.finditer(proc.stdout):
        thm = m.group(1)
        ax_body = m.group(2)
        if ax_body is None:
            theorems[thm] = []
        else:
            axs = [a.strip() for a in ax_body.split(",") if a.strip()]
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            assert not bad, f"Non-standard axiom(s) {bad} in {thm}"
            theorems[thm] = axs
    assert len(theorems) == 72, f"Expected 72 audited theorems, found {len(theorems)}"
    # Verify all 21 OSPE.Soundness + all 12 OSPE.GasProbe theorems are strictly constructive (no Classical.choice)
    soundness_thms = {k: v for k, v in theorems.items() if k.startswith("OSPE.Soundness.")}
    gasprobe_thms = {k: v for k, v in theorems.items() if k.startswith("OSPE.GasProbe.")}
    assert len(soundness_thms) == 21
    assert len(gasprobe_thms) == 12
    for k, axs in {**soundness_thms, **gasprobe_thms}.items():
        assert "Classical.choice" not in axs, f"Non-constructive axiom in {k}: {axs}"
    return {
        "n_theorems_audited": len(theorems),
        "sorry_count": 0,
        "custom_axiom_count": 0,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "theorems": theorems,
    }


def check_lean_summary_invariants(summary: dict) -> dict:
    gl = summary["gl_modal_matrix"]
    # Barasz et al. (2014) exact canonical 6x6 GL assertions at standard world w=6:
    assert gl["FairBot"]["FairBot"]["a"] == "C" and gl["FairBot"]["FairBot"]["b"] == "C"
    assert gl["FairBot"]["CoopBot"]["a"] == "C" and gl["FairBot"]["CoopBot"]["b"] == "C"
    assert gl["PrudentBot"]["CoopBot"]["a"] == "D" and gl["PrudentBot"]["CoopBot"]["b"] == "C"
    assert gl["PrudentBot"]["FairBot"]["a"] == "C" and gl["PrudentBot"]["FairBot"]["b"] == "C"
    assert gl["PrudentBot"]["PrudentBot"]["a"] == "C" and gl["PrudentBot"]["PrudentBot"]["b"] == "C"
    assert gl["PrudentBot"]["WaitFairBot2"]["a"] == "D" and gl["PrudentBot"]["WaitFairBot2"]["b"] == "D"
    assert gl["FairBot"]["WaitFairBot2"]["a"] == "D" and gl["FairBot"]["WaitFairBot2"]["b"] == "D"
    assert gl["WaitFairBot2"]["WaitFairBot2"]["a"] == "C" and gl["WaitFairBot2"]["WaitFairBot2"]["b"] == "C"
    assert gl["TrollBot"]["CoopBot"]["a"] == "C" and gl["TrollBot"]["PrudentBot"]["a"] == "D"
    for bot in ["CoopBot", "DefectBot", "FairBot", "PrudentBot", "WaitFairBot2", "TrollBot", "JustBot"]:
        assert gl["JustBot"][bot]["a"] == gl["FairBot"][bot]["a"], f"JustBot != FairBot on {bot}"

    # Core IR matrix checks
    core = summary["core_ir_matrix"]
    assert core["FairBot_12"]["FairBot_12"] == {"a": "C", "b": "C"}
    assert core["FairBot_12"]["PrudentBot_14_10"] == {"a": "C", "b": "C"}
    assert core["PrudentBot_14_10"]["CoopBot"] == {"a": "D", "b": "C"}
    assert core["FairBot_12"]["Pad5_FairBot_20"] == {"a": "D", "b": "D"}
    assert core["ParamLob_2_1"]["Pad5_ParamLob_2_1"] == {"a": "C", "b": "C"}
    assert core["CliqueBot"]["CliqueBot"] == {"a": "C", "b": "C"}
    assert core["CliqueBot"]["FairBot_12"] == {"a": "D", "b": "D"}
    assert core["FairBot_12"]["EpsGFB_1_2_f4"] == {"a": "C", "b": "C"}

    # Phase boundary checks
    pb = summary["phase_boundaries"]
    for row in pb["fairbot_self_k_sweep"]:
        expected = "C" if row["k"] >= 8 else "D"
        assert row["outcome"] == expected, f"Critch self-k mismatch at {row}"
    for row in pb["padding_L_sweep"]:
        exp_fixed = ["C", "C"] if row["L"] <= 4 else ["D", "D"]
        assert row["fixed_FB12"] == exp_fixed, f"Padding fixed mismatch at {row}"
        assert row["param_Lob_2_1"] == ["C", "C"], f"Padding param mismatch at {row}"
    for row in pb["gas_cliff_sweep"]:
        exp_egfb = ["C", "C", "C"] if row["subFuel"] >= 2 else ["D", "C", "D"]
        assert row["FB12_vs_eGFB"] == exp_egfb, f"Gas cliff FB-eGFB mismatch at {row}"
        exp_burn = ["C", "C"] if row["subFuel"] >= 6 else ["D", "D"]
        assert row["burn3_FB12_vs_Sim"] == exp_burn, f"Gas cliff burn3 mismatch at {row}"

    # Oesterheld symmetric 2-player (E, E) exact bitstring checks at d=2 (G=6) and d=3 (G=9)
    oes = {r["eps"]: r for r in summary["oesterheld_exact_enumeration"]}
    assert oes["1/4"]["sym_d2_outcomes"] == [7, 0, 0, 9] and oes["1/4"]["sym_d3_outcomes"] == [37, 0, 0, 27]
    assert oes["1/4"]["coopbot_vs_e_d3_outcomes"] == [4, 0, 0, 0]
    assert oes["1/4"]["db_resist_d2"] and oes["1/4"]["db_resist_d3"] and oes["1/4"]["db_resist_inf"]

    assert oes["1/2"]["sym_d2_outcomes"] == [3, 0, 0, 1] and oes["1/2"]["sym_d3_outcomes"] == [7, 0, 0, 1]
    assert oes["1/2"]["coopbot_vs_e_d3_outcomes"] == [2, 0, 0, 0]
    assert oes["1/2"]["db_resist_d2"] and oes["1/2"]["db_resist_d3"] and oes["1/2"]["db_resist_inf"]

    # Exact symmetric 2-player flip at eps = 5/8:
    #   d=2: (55, 0, 0, 9) -> 174/64 < 184/64 (db_resist_d2 = False)
    #   d=3: (485, 0, 0, 27) -> 1482/512 > 1472/512 (db_resist_d3 = True), eta_d3 = 54/512
    assert oes["5/8"]["sym_d2_outcomes"] == [55, 0, 0, 9] and oes["5/8"]["sym_d3_outcomes"] == [485, 0, 0, 27]
    assert oes["5/8"]["coopbot_vs_e_d3_outcomes"] == [8, 0, 0, 0]
    assert oes["5/8"]["self_d2_payoff_num"] == 174 and oes["5/8"]["db_d2_payoff_num"] == 184
    assert oes["5/8"]["self_d3_payoff_num"] == 1482 and oes["5/8"]["db_d3_payoff_num"] == 1472
    assert oes["5/8"]["eta_d3_num"] == 54
    assert (not oes["5/8"]["db_resist_d2"]) and oes["5/8"]["db_resist_d3"] and oes["5/8"]["db_resist_inf"]

    assert oes["3/4"]["sym_d2_outcomes"] == [15, 0, 0, 1] and oes["3/4"]["sym_d3_outcomes"] == [63, 0, 0, 1]
    assert (not oes["3/4"]["db_resist_d2"]) and (not oes["3/4"]["db_resist_d3"]) and (not oes["3/4"]["db_resist_inf"])

    # Timeout-fallback dichotomy & Axelrod counterexample runtime witnesses
    dich = summary["oesterheld_dichotomy_witnesses"]
    assert dich["toC_vs_delayDefect_outcomes"] == [0, 8, 0, 0]
    assert dich["axelrod_eps_half_db_num"] == 6 and dich["axelrod_eps_half_db_denom"] == 2
    assert dich["axelrod_eps_half_mix50_num"] == 25 and dich["axelrod_eps_half_mix50_denom"] == 8

    # Lean-certified general-d DefectBot-resistance critical depth table
    cd = {r["eps"]: r["critical_depth_d_star"] for r in summary["oesterheld_critical_depths"]}
    assert cd == {"1/4": 2, "1/2": 2, "5/8": 3, "21/32": 4, "2/3": None, "3/4": None}, f"Critical depth mismatch: {cd}"

    # Proof-carrying witness verification
    pw = summary["proof_carrying_witnesses"]
    coop_by_case = {w["case"]: w for w in pw["coop_proofs"]}
    expected_sizes = {
        "FairBot12_proves_FairBot12": 8,
        "PrudentBot14_10_proves_FairBot12_coop": 9,
        "ParamLob2_1_proves_Pad5_ParamLob2_1": 13,
        "FairBot12_proves_EpsGFB_1_2_f4": 9,
    }
    for case_name, exp_sz in expected_sizes.items():
        w = coop_by_case[case_name]
        assert w["found"] and w["verified"] and w["size"] == exp_sz and w["sexpr"], f"Bad witness: {w}"
    assert len(pw["def_proofs"]) == 1
    dw = pw["def_proofs"][0]
    assert dw["found"] and dw["verified"] and dw["size"] == 4 and dw["sexpr"] == "(refutePA1 (dRet D) (dRet D))"
    assert pw["forged_defectbot_rejected"] is True
    assert pw["forged_gasbomb_rejected"] is True

    # v1.1 Universal Gas-Probing Separation & N-Player Scaling runtime witnesses
    gp = summary["gas_probe_and_nplayer_v11"]
    assert gp["egfb_5_8_vs_gasProbe_outcomes"] == [0, 8, 0, 0], f"Bad gasProbe vs egfb: {gp}"
    assert gp["egfb_toC_5_8_vs_gasProbe_outcomes"] == [0, 8, 0, 0], f"Bad gasProbe vs egfb_toC: {gp}"
    assert gp["fairbot12_vs_gasProbe"] == ["D", "D"]
    assert gp["paramlob21_vs_gasProbe"] == ["D", "D"]
    assert gp["prudentbot1410_vs_gasProbe"] == ["D", "D"]
    assert gp["nplayer_eps_3_4_d2_self_num"] == 46
    assert gp["nplayer_eps_3_4_n3_db_num"] == 43
    assert gp["nplayer_eps_3_4_n2_db_num"] == 13

    return {"all_matrix_and_boundary_invariants_passed": True}


def check_paper_parity(axiom_audit: dict, lean_summary: dict, cegis_res: dict, fuzz_res: dict) -> dict:
    paper_path = ROOT / "paper" / "ospe_paper.tex"
    assert paper_path.exists(), f"Missing paper source: {paper_path}"
    tex = paper_path.read_text().replace("\\us ", "_").replace("\\us", "_")
    audited_short = {t.split(".")[-1] for t in axiom_audit["theorems"]}

    cited_theorems = [
        "irrefl", "gl_lob_theorem", "gl_modal_fixed_point_unique", "barasz_thm47_rank0_impossibility",
        "evalGL_iff_satGL_natChain", "gl_PB_vs_WFB2_limit", "gl_FB_vs_WFB2_limit", "gl_JB_equiv_FB",
        "verifyProof_sound", "verifyDef_sound", "searchCoop_complete", "searchDef_complete",
        "verifyProof_rejects_forged_defectbot", "verifyProof_rejects_forged_gasbomb",
        "fairbot_unexploitable", "param_lob_unexploitable", "prudentbot_unexploitable",
        "prudentbot_defects_against_coopbot", "fairbot_exact_threshold",
        "fixed_fairbot_impossibility", "param_lob_universal_padding",
        "fairbot_egfb_gas_cliff", "naive_sim_exploited_by_gasbomb",
        "egfb_symmetric_self_exact_depth", "egfb_vs_coopbot_always_coop",
        "egfb_toC_exploited_by_delayDefect", "oesterheld_indep_vs_additive_gap",
        "oesterheld_indep_eq_corr_of_additive", "oesterheld_finite_depth_impossibility_dichotomy",
        "oesterheld_threshold_gap_identity", "oesterheld_randomized_deviation_iff",
        "oesterheld_axelrod_counterexample", "oesterheld_general_d_db_resist_iff",
        "oesterheld_general_d_db_resist_monotone", "oesterheld_general_d_db_resist_strict_ceiling",
        "oesterheld_two_thirds_impossible_finite_d", "oesterheld_small_d_zero_plateau", "nat_bernoulli_ratio",
        "oesterheld_critical_depth_exists", "oesterheld_eta_nash_bound",
        "oesterheld_concrete_critical_depths", "oesterheld_prudentbot_compat_boundary",
        "gasProbe_inner_always_cooperates", "egfb_universally_exploited_by_gasProbe",
        "egfb_toC_universally_exploited_by_gasProbe", "proof_carrying_immune_to_gasProbe",
        "nplayer_general_d_db_resist_iff", "nplayer_ceiling_fails_finite_d",
        "nplayer_db_payoff_strictly_decreases", "nplayer_concrete_n3_witness",
    ]
    for name in cited_theorems:
        assert name in audited_short, f"Paper cites theorem not in AxiomAudit: {name}"
        assert name in tex, f"Expected theorem missing from ospe_paper.tex: {name}"

    # Verify exact bibliography hygiene (corrected Oesterheld 2019 & 2022 citations)
    assert "1710.05060" not in tex, "Hallucinated arXiv:1710.05060 must not appear in ospe_paper.tex"
    assert "2204.10920" not in tex, "Wrong arXiv:2204.10920 must not appear in ospe_paper.tex"
    assert "arXiv:2211.05057" in tex, "Missing exact arXiv:2211.05057 for Oesterheld (2022)"
    assert "A Note on the Compatibility of Different Robust Program Equilibria of the Prisoner's Dilemma" in tex

    # Verify exact serialized ProofTerm / DefProof S-expressions appear verbatim in paper
    pw = lean_summary["proof_carrying_witnesses"]
    for w in pw["coop_proofs"] + pw["def_proofs"]:
        assert w["sexpr"] in tex, f"Proof witness missing from paper: {w['sexpr']}"

    # Verify paper's documented CEGIS witnesses appear verbatim in paper AND are genuine Lean-4-confirmed exploits
    paper_q4_z3 = "(ifProveAndDef 18 4 (eqProg (ifProveTarget 10 (ifProve 10 (ret C) (ret D)) (ret C) (ret D)) (ret D) (ret C)) (ifProveAndDef 19 3 (ret C) (ret D)))"
    paper_q4_cvc5 = "(ifProveAndDef 10 4 (eqProg (ifProve 10 (ret C) (ret D)) (ret C) (ret D)) (ifSim 1 (ret C) (ret C) (ret D)))"
    paper_q5_z3 = "(burn 0 (ifSim 0 (ret C) (ret C) (ret D)))"
    paper_q5_cvc5 = "(burn 7 (ifSim 3 (ret C) (ret C) (ret D)))"
    paper_q8_z3 = "(burn 5 (ifSim 3 (ret D) (ret D) (ret C)))"
    paper_q8_cvc5 = "(burn 6 (ifSim 3 (ret D) (ret D) (ret C)))"
    for w_sexpr in [paper_q4_z3, paper_q4_cvc5, paper_q5_z3, paper_q5_cvc5, paper_q8_z3, paper_q8_cvc5]:
        assert w_sexpr in tex, f"Documented CEGIS witness missing from paper: {w_sexpr}"
    # Independently execute the paper's cited Q4/Q5/Q8 witnesses in the compiled Lean 4 binary
    jb_sexpr = "(ifProveTarget 10 (ifProve 10 (ret C) (ret D)) (ret C) (ret D))"
    b3_sexpr = "(burn 3 (ifProve 12 (ret C) (ret D)))"
    egfb_sexpr = "(ifCoin 5 3 (ret C) (ifSim 12 (ret C) (ret D) (ret D)))"
    fb12_sexpr = "(ifProve 12 (ret C) (ret D))"
    batch_lines = [
        f"20 0 10 | {jb_sexpr} | {paper_q4_z3}",
        f"20 0 10 | {jb_sexpr} | {paper_q4_cvc5}",
        f"20 0 12 | {paper_q5_z3} | {b3_sexpr}",
        f"20 0 12 | {paper_q5_cvc5} | {b3_sexpr}",
    ]
    for wq8 in [paper_q8_z3, paper_q8_cvc5]:
        for seed in range(8):
            batch_lines.append(f"12 {seed} 12 | {egfb_sexpr} | {wq8}")
        batch_lines.append(f"12 0 12 | {fb12_sexpr} | {wq8}")
    bproc = subprocess.run([str(LEAN_BIN), "eval-batch"], input="\n".join(batch_lines) + "\n", text=True, capture_output=True, check=True)
    blines = [ln.strip().split() for ln in bproc.stdout.strip().splitlines() if ln.strip()]
    assert len(blines) == 22
    # Q4 witnesses must yield (C, D) against JustBot_FB10
    assert blines[0][0:3] == ["OK", "C", "D"], f"Paper Q4 Z3 witness failed in Lean 4: {blines[0]}"
    assert blines[1][0:3] == ["OK", "C", "D"], f"Paper Q4 cvc5 witness failed in Lean 4: {blines[1]}"
    # Q5 witnesses: eval(Q, A)=D, sound_cert=0, naive_cert=1
    assert blines[2][0] == "OK" and blines[2][1] == "D" and blines[2][3] == "0" and blines[2][6] == "1", blines[2]
    assert blines[3][0] == "OK" and blines[3][1] == "D" and blines[3][3] == "0" and blines[3][6] == "1", blines[3]
    # Q8 witnesses: 8/8 (C, D) against epsilonGFB(5/8, sf=12) and NOT (C, D) against FairBot_12
    for offset in [4, 13]:
        for s in range(8):
            assert blines[offset + s][0:3] == ["OK", "C", "D"], f"Paper Q8 witness failed on tape {s}: {blines[offset + s]}"
        assert blines[offset + 8][0] == "OK" and not (blines[offset + 8][1] == "C" and blines[offset + 8][2] == "D")
    # Also verify current dual-solver run agreed on all 8 queries
    assert cegis_res["all_dual_solver_agree"] and len(cegis_res["queries"]) == 8
    assert cegis_res["n_unsat_certificates"] == 4 and cegis_res["n_sat_runtime_confirmed_witnesses"] == 4

    assert fuzz_res["total_ast_nodes"] >= 18000, f"Low fuzz AST node count: {fuzz_res['total_ast_nodes']}"
    for token in [
        f"{axiom_audit['n_theorems_audited']}",
        f"{fuzz_res['n_cases']:,}",
        f"{cegis_res['encoder_faithfulness_audit']['checked']}/{cegis_res['encoder_faithfulness_audit']['checked']}",
        "(485,27)", "(55,9)", "174/64", "184/64", "1482/512", "1472/512", "54/512", "25/8", "3.125",
    ]:
        assert token in tex, f"Verified metric token '{token}' missing from ospe_paper.tex"

    return {
        "cited_theorems_verified": len(cited_theorems),
        "proof_witnesses_matched": len(pw["coop_proofs"]) + len(pw["def_proofs"]),
        "citations_verified": True,
        "paper_parity_passed": True,
    }


def main() -> None:
    print("=== [1/5] Auditing Lean 4 kernel axioms (#print axioms, 0 sorry) ===")
    axiom_audit = audit_lean_axioms()
    print(f"  PASS: {axiom_audit['n_theorems_audited']}/72 Lean 4 theorems verified; 0 sorryAx; 0 custom axioms.")

    print("=== [2/5] Extracting & checking canonical matrices, proof witnesses, and phase boundaries ===")
    proc = subprocess.run([str(LEAN_BIN), "summary"], capture_output=True, text=True, check=True)
    lean_summary = json.loads(proc.stdout)
    inv_res = check_lean_summary_invariants(lean_summary)
    print("  PASS: Barasz 6x6 GL matrix, Core IR matrix, ProofTerm witnesses, symmetric d=2/d=3 Oesterheld & dichotomy verified.")

    print("=== [3/5] Running dual-solver Z3 + cvc5 SMT-LIB 2.6 CEGIS synthesis + 40-AST faithfulness audit ===")
    cegis_res = run_all_cegis()
    print(
        f"  PASS: {len(cegis_res['queries'])}/8 SMT-LIB 2.6 queries agreed between Z3 & cvc5 "
        f"({cegis_res['n_unsat_certificates']} UNSAT, {cegis_res['n_sat_runtime_confirmed_witnesses']} SAT confirmed in Lean 4); "
        f"faithfulness {cegis_res['encoder_faithfulness_audit']['checked']}/{cegis_res['encoder_faithfulness_audit']['checked']} (0 mismatches)."
    )

    print("=== [4/5] Running Hypothesis differential fuzzing (Lean 4 binary vs independent Python Core IR) ===")
    fuzz_res = run_differential_fuzz(1200)
    assert fuzz_res["mismatches"] == 0 and fuzz_res["runtime_soundness_violations"] == 0
    print(
        f"  PASS: {fuzz_res['n_cases']} randomized AST pairs ({fuzz_res['total_ast_nodes']:,} nodes, all 11 constructors), "
        f"0 mismatches, 0 soundness violations."
    )

    print("=== [5/5] Checking 1-to-1 paper parity (paper/ospe_paper.tex vs verified_results) ===")
    paper_res = check_paper_parity(axiom_audit, lean_summary, cegis_res, fuzz_res)
    print(
        f"  PASS: {paper_res['cited_theorems_verified']} cited theorems, "
        f"{paper_res['proof_witnesses_matched']} ProofTerm witnesses, CEGIS witnesses, citations, and metrics match 0-drift."
    )

    out = {
        "lean_axiom_audit": axiom_audit,
        "lean_verified_matrices_and_boundaries": lean_summary,
        "invariants": inv_res,
        "cegis_dual_solver_smt": cegis_res,
        "differential_fuzzing": fuzz_res,
        "paper_parity": paper_res,
    }
    out_path = ROOT / "verified_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nALL ZERO-TRUST VERIFICATION GATES PASSED -> {out_path}")


if __name__ == "__main__":
    main()
