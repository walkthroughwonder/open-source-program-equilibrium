"""Property-based differential fuzzing (Hypothesis) between the compiled Lean 4
reference binary (`.lake/build/bin/ospe eval-batch`) and the independent Python
Core IR evaluator across all 11 AST constructors, gas cliffs, tapes, and bounds.
"""
from __future__ import annotations
import json
import subprocess
import sys
from pathlib import Path
from typing import List, Tuple

from hypothesis import given, seed as hyp_seed, settings, strategies as st

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "ospe"
sys.path.insert(0, str(ROOT / "scripts"))

from core_ir_ref import (
    Burn,
    COOP_BOT,
    DEFECT_BOT,
    EqProg,
    EqSelf,
    IfCoin,
    IfProve,
    IfProveAndDef,
    IfProveParam,
    IfProveTarget,
    IfSim,
    Prog,
    Ret,
    SeqNoop,
    eval_prog,
    fair_bot,
    param_lob_bot,
    prudent_bot,
    search_coop,
    search_coop_naive_no_gas_check,
    search_def,
    to_sexpr,
)

TARGET_POOL = [
    COOP_BOT,
    DEFECT_BOT,
    fair_bot(10),
    fair_bot(12),
    param_lob_bot(2, 1),
    prudent_bot(14, 10),
]


def prog_strategy(max_depth: int = 3) -> st.SearchStrategy[Prog]:
    leaves = st.one_of(
        st.just(Ret("C")),
        st.just(Ret("D")),
        st.sampled_from(TARGET_POOL),
    )

    def extend(children: st.SearchStrategy[Prog]) -> st.SearchStrategy[Prog]:
        return st.one_of(
            st.builds(EqSelf, children, children),
            st.builds(EqProg, st.sampled_from(TARGET_POOL), children, children),
            st.builds(SeqNoop, st.integers(0, 7), children),
            st.builds(Burn, st.integers(0, 6), children),
            st.builds(IfSim, st.integers(0, 8), children, children, children),
            st.builds(IfCoin, st.integers(0, 8), st.integers(1, 3), children, children),
            st.builds(IfProve, st.integers(0, 20), children, children),
            st.builds(IfProveParam, st.integers(0, 10), st.integers(0, 2), children, children),
            st.builds(IfProveAndDef, st.integers(0, 20), st.integers(0, 15), children, children),
            st.builds(IfProveTarget, st.integers(0, 20), st.sampled_from(TARGET_POOL), children, children),
        )

    return st.recursive(leaves, extend, max_leaves=8)


def run_differential_fuzz(n_cases: int = 1200) -> dict:
    cases: List[Tuple[int, int, int, Prog, Prog]] = []

    @hyp_seed(20260401)
    @settings(max_examples=n_cases, database=None, deadline=None)
    @given(
        G=st.integers(0, 24),
        seed=st.integers(0, 255),
        bound=st.integers(0, 20),
        p=prog_strategy(),
        q=prog_strategy(),
    )
    def collect(G: int, seed: int, bound: int, p: Prog, q: Prog) -> None:
        cases.append((G, seed, bound, p, q))

    collect()

    # Batch-execute every generated pair directly through the compiled Lean 4 binary
    stdin_lines = [
        f"{G} {seed} {bound} | {to_sexpr(p)} | {to_sexpr(q)}"
        for (G, seed, bound, p, q) in cases
    ]
    proc = subprocess.run(
        [str(LEAN_BIN), "eval-batch"],
        input="\n".join(stdin_lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    lean_lines = [ln.strip() for ln in proc.stdout.strip().splitlines() if ln.strip()]
    assert len(lean_lines) == len(cases), f"Line count mismatch: {len(lean_lines)} vs {len(cases)}"

    mismatches = []
    soundness_violations = 0
    constructor_hits = {
        "Ret": 0, "EqSelf": 0, "EqProg": 0, "SeqNoop": 0, "Burn": 0,
        "IfSim": 0, "IfCoin": 0, "IfProve": 0, "IfProveParam": 0,
        "IfProveAndDef": 0, "IfProveTarget": 0,
    }

    def count_nodes(node: Prog) -> None:
        constructor_hits[type(node).__name__] += 1
        if isinstance(node, (SeqNoop, Burn)):
            count_nodes(node.body)
        elif isinstance(node, (EqSelf, IfCoin, IfProve, IfProveParam, IfProveAndDef)):
            count_nodes(node.t)
            count_nodes(node.f)
        elif isinstance(node, (EqProg, IfProveTarget)):
            count_nodes(node.target)
            count_nodes(node.t)
            count_nodes(node.f)
        elif isinstance(node, IfSim):
            count_nodes(node.on_c)
            count_nodes(node.on_d)
            count_nodes(node.on_to)

    for idx, ((G, seed, bound, p, q), lline) in enumerate(zip(cases, lean_lines)):
        count_nodes(p)
        count_nodes(q)
        parts = lline.split()
        assert len(parts) == 7 and parts[0] == "OK", f"Lean parse/exec error at {idx}: {lline}"
        l_aP, l_aQ, l_cP, l_cQ, l_dP, l_nP = parts[1:]

        p_aP = eval_prog(G, p, q, seed)
        p_aQ = eval_prog(G, q, p, seed)
        p_cP = "1" if search_coop(bound, p, q, G) is not None else "0"
        p_cQ = "1" if search_coop(bound, q, p, G) is not None else "0"
        p_dP = "1" if search_def(bound, p, q, G) is not None else "0"
        p_nP = "1" if search_coop_naive_no_gas_check(bound, p, q, G) is not None else "0"

        if (l_aP, l_aQ, l_cP, l_cQ, l_dP, l_nP) != (p_aP, p_aQ, p_cP, p_cQ, p_dP, p_nP):
            mismatches.append({
                "idx": idx,
                "G": G, "seed": seed, "bound": bound,
                "p": to_sexpr(p), "q": to_sexpr(q),
                "lean": [l_aP, l_aQ, l_cP, l_cQ, l_dP, l_nP],
                "python": [p_aP, p_aQ, p_cP, p_cQ, p_dP, p_nP],
            })

        # Runtime sanity check of kernel soundness invariants on every fuzzed pair
        if l_cP == "1" and l_aP != "C":
            soundness_violations += 1
        if l_cQ == "1" and l_aQ != "C":
            soundness_violations += 1
        if l_dP == "1" and l_aP != "D":
            soundness_violations += 1

    return {
        "n_cases": len(cases),
        "total_ast_nodes": sum(constructor_hits.values()),
        "mismatches": len(mismatches),
        "sample_mismatches": mismatches[:3],
        "runtime_soundness_violations": soundness_violations,
        "constructor_coverage": constructor_hits,
    }


if __name__ == "__main__":
    res = run_differential_fuzz(1200)
    print(json.dumps(res, indent=2))
    assert res["mismatches"] == 0, f"Differential fuzzing found mismatches: {res['sample_mismatches']}"
    assert res["runtime_soundness_violations"] == 0
    assert all(v > 0 for v in res["constructor_coverage"].values()), "Missing constructor coverage!"
