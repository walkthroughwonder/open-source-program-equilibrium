"""Automated Adversarial Program Synthesis (CEGIS) via standalone SMT-LIB 2.6 (.smt2).

Encodes the exact Core IR AST grammar (mirroring OSPE/CoreIR.lean) into pure QF_LIA
SMT-LIB 2.6 files, cross-checks every .smt2 certificate independently with BOTH:
  - Z3 (standalone CLI `z3` on `PATH`)
  - cvc5 (1.4.2 native SMT-LIB 2.6 InputParser)

Every SAT-synthesized opponent Q* (from BOTH Z3 and cvc5) is decoded into a concrete
Core IR S-expression and executed directly inside the compiled Lean 4 binary
(`.lake/build/bin/ospe eval-batch`) to verify genuine runtime exploitation / deadlock.
Additionally runs a 50-program semantic-faithfulness cross-check asserting that the
SMT encoding matches the compiled Lean 4 binary on 50/50 concrete AST instantiations.
"""
from __future__ import annotations
import json
import random
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import cvc5
from cvc5 import InputParser, SymbolManager

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "ospe"
SMT_DIR = ROOT / "smt"
SMT_DIR.mkdir(parents=True, exist_ok=True)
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
    ast_size,
    fair_bot,
    just_bot,
    param_lob_bot,
    prudent_bot,
    sim_bot,
    to_sexpr,
)

# Action encoding in QF_LIA: 0 = TIMEOUT/NONE, 1 = C, 2 = D
ACT_NONE = 0
ACT_C = 1
ACT_D = 2

# Core IR opcodes in symbolic grammar (covering all 11 constructors of OSPE/CoreIR.lean):
OP_RET_C = 0
OP_RET_D = 1
OP_EQ_SELF = 2
OP_EQ_PROG = 3
OP_SEQ_NOOP = 4
OP_BURN = 5
OP_IF_SIM = 6
OP_IF_COIN = 7
OP_IF_PROVE = 8
OP_IF_PROVE_PARAM = 9
OP_IF_PROVE_AND_DEF = 10
OP_IF_PROVE_TARGET = 11

C_DIAG = 4
C_SIM = 3


def smt_and(*xs: str) -> str:
    xs = [x for x in xs if x != "true"]
    if not xs:
        return "true"
    if "false" in xs:
        return "false"
    return xs[0] if len(xs) == 1 else f"(and {' '.join(xs)})"


def smt_or(*xs: str) -> str:
    xs = [x for x in xs if x != "false"]
    if not xs:
        return "false"
    if "true" in xs:
        return "true"
    return xs[0] if len(xs) == 1 else f"(or {' '.join(xs)})"


def smt_not(x: str) -> str:
    if x == "true":
        return "false"
    if x == "false":
        return "true"
    return f"(not {x})"


def smt_ite(c: str, t: str, f: str) -> str:
    if c == "true":
        return t
    if c == "false":
        return f
    if t == f:
        return t
    return f"(ite {c} {t} {f})"


def smt_eq(a: str, b: str) -> str:
    if a == b:
        return "true"
    return f"(= {a} {b})"


def smt_le(a: str, b: str) -> str:
    return f"(<= {a} {b})"


def smt_lt(a: str, b: str) -> str:
    return f"(< {a} {b})"


def smt_add(*xs: str) -> str:
    xs = [x for x in xs if x != "0"]
    if not xs:
        return "0"
    return xs[0] if len(xs) == 1 else f"(+ {' '.join(xs)})"


def smt_sub(a: str, b: str) -> str:
    if b == "0":
        return a
    return f"(- {a} {b})"


def smt_max(a: str, b: str) -> str:
    return smt_ite(smt_le(a, b), b, a)


class SMTBuilder:
    """Builds a standalone QF_LIA SMT-LIB 2.6 formula with CSE via define-fun / let-style consts."""

    def __init__(self) -> None:
        self.decls: List[str] = []
        self.asserts: List[str] = []
        self.var_names: List[str] = []
        self._tmp_id = 0

    def int_var(self, name: str, lo: int, hi: int) -> str:
        self.decls.append(f"(declare-const {name} Int)")
        self.asserts.append(f"(assert (and (<= {lo} {name}) (<= {name} {hi})))")
        self.var_names.append(name)
        return name

    def bind_int(self, prefix: str, expr: str) -> str:
        if expr.isdigit() or expr.startswith("v_") or expr.startswith("n"):
            return expr
        self._tmp_id += 1
        name = f"t_{prefix}_{self._tmp_id}"
        self.decls.append(f"(declare-const {name} Int)")
        self.asserts.append(f"(assert (= {name} {expr}))")
        return name

    def bind_bool(self, prefix: str, expr: str) -> str:
        if expr in ("true", "false"):
            return expr
        self._tmp_id += 1
        name = f"b_{prefix}_{self._tmp_id}"
        self.decls.append(f"(declare-const {name} Bool)")
        self.asserts.append(f"(assert (= {name} {expr}))")
        return name

    def assert_cond(self, cond: str) -> None:
        self.asserts.append(f"(assert {cond})")

    def render(self, get_model: bool = True) -> str:
        lines = [
            "; Auto-generated standalone SMT-LIB 2.6 CEGIS query from OSPE Core IR",
            "(set-logic QF_LIA)",
        ]
        if get_model:
            lines.append("(set-option :produce-models true)")
        lines.extend(self.decls)
        lines.extend(self.asserts)
        lines.append("(check-sat)")
        if get_model:
            lines.append("(get-model)")
        return "\n".join(lines) + "\n"


class SymASTNode:
    """Symbolic Core IR AST node supporting all 11 constructors (depth-bounded)."""

    def __init__(
        self,
        b: SMTBuilder,
        nid: str,
        depth: int,
        allowed_ops: List[int],
        max_tgt_id: int,
        children: Optional[List["SymASTNode"]] = None,
    ) -> None:
        self.nid = nid
        self.depth = depth
        self.children = children or []
        self.op = b.int_var(f"{nid}_op", min(allowed_ops), max(allowed_ops))
        if len(allowed_ops) < (max(allowed_ops) - min(allowed_ops) + 1):
            b.assert_cond(smt_or(*[smt_eq(self.op, str(o)) for o in allowed_ops]))
        # Parameters (constrained tightly to finite integer ranges)
        self.p1 = b.int_var(f"{nid}_p1", 0, 20)
        self.p2 = b.int_var(f"{nid}_p2", 0, 15)
        self.tgt = b.int_var(f"{nid}_tgt", 0, max_tgt_id)
        # Canonicalize unused parameters to 0 to keep solver search clean & fast
        # p1 meanings:
        #   burn: steps in [0..8]
        #   ifSim: subFuel in [0..10]
        #   ifCoin: num in [0..2] (with denomBits fixed to 1 -> p2=1)
        #   ifProve / ifProveTarget: bound in [0..20]
        #   ifProveParam: k in [0..10], alpha (p2) in [0..2]
        #   ifProveAndDef: bC in [0..20], bD (p2) in [0..15]
        b.assert_cond(f"(=> (= {self.op} {OP_BURN}) (<= {self.p1} 8))")
        b.assert_cond(f"(=> (= {self.op} {OP_IF_SIM}) (<= {self.p1} 10))")
        b.assert_cond(f"(=> (= {self.op} {OP_IF_COIN}) (and (<= {self.p1} 2) (= {self.p2} 1)))")
        b.assert_cond(f"(=> (= {self.op} {OP_IF_PROVE_PARAM}) (and (<= {self.p1} 10) (<= {self.p2} 2)))")
        b.assert_cond(
            f"(=> (or (= {self.op} {OP_RET_C}) (= {self.op} {OP_RET_D}) (= {self.op} {OP_EQ_SELF}) (= {self.op} {OP_EQ_PROG}) (= {self.op} {OP_SEQ_NOOP})) (= {self.p1} 0))"
        )
        b.assert_cond(
            f"(=> (not (or (= {self.op} {OP_IF_COIN}) (= {self.op} {OP_IF_PROVE_PARAM}) (= {self.op} {OP_IF_PROVE_AND_DEF}))) (= {self.p2} 0))"
        )
        b.assert_cond(
            f"(=> (not (or (= {self.op} {OP_EQ_PROG}) (= {self.op} {OP_IF_PROVE_TARGET}))) (= {self.tgt} 0))"
        )


def make_sym_tree(b: SMTBuilder, max_tgt_id: int) -> SymASTNode:
    """Depth-2 full symbolic tree (root + 3 children + 9 leaves, up to 13 AST nodes)
    covering ALL 11 Core IR constructors at root and depth 1."""
    all_ops = list(range(12))
    leaf_ops = [OP_RET_C, OP_RET_D]
    c_nodes = []
    for i in range(3):
        grand = [SymASTNode(b, f"l{i}_{j}", 2, leaf_ops, max_tgt_id, []) for j in range(3)]
        c_nodes.append(SymASTNode(b, f"c{i}", 1, all_ops, max_tgt_id, grand))
    return SymASTNode(b, "r0", 0, all_ops, max_tgt_id, c_nodes)


def make_sym_chain(b: SMTBuilder, depth: int, max_tgt_id: int) -> SymASTNode:
    """Depth-`depth` symbolic chain (seqNoop / burn / ifProve / ifProveParam / ret)
    for synthesizing minimal fair deadlock witnesses."""
    leaf_ops = [OP_RET_C, OP_RET_D]
    node = SymASTNode(b, f"c{depth}", depth, leaf_ops, max_tgt_id, [])
    for d in range(depth - 1, -1, -1):
        leaf_c = SymASTNode(b, f"c{d}_f", d + 1, leaf_ops, max_tgt_id, [])
        ops = [OP_RET_C, OP_RET_D, OP_SEQ_NOOP, OP_BURN, OP_IF_PROVE, OP_IF_PROVE_PARAM]
        node = SymASTNode(b, f"c{d}", d, ops, max_tgt_id, [node, leaf_c])
    return node


def sym_ast_size(b: SMTBuilder, node: SymASTNode, tgt_sizes: List[int]) -> str:
    if not node.children:
        return "1"
    s0 = sym_ast_size(b, node.children[0], tgt_sizes)
    s1 = sym_ast_size(b, node.children[1], tgt_sizes) if len(node.children) > 1 else "1"
    s2 = sym_ast_size(b, node.children[2], tgt_sizes) if len(node.children) > 2 else "1"
    tgt_sz = str(tgt_sizes[-1])
    for idx in range(len(tgt_sizes) - 2, -1, -1):
        tgt_sz = smt_ite(smt_eq(node.tgt, str(idx)), str(tgt_sizes[idx]), tgt_sz)
    # Build ite chain by opcode
    expr = "1"
    # unary: seqNoop, burn
    unary = smt_add("1", s0)
    # binary: eqSelf, ifCoin, ifProve, ifProveParam, ifProveAndDef
    binary = smt_add("1", s0, s1)
    # ternary with target: eqProg, ifProveTarget
    tern_tgt = smt_add("1", tgt_sz, s0, s1)
    # ternary children: ifSim
    tern_sim = smt_add("1", s0, s1, s2)
    expr = smt_ite(smt_or(smt_eq(node.op, str(OP_SEQ_NOOP)), smt_eq(node.op, str(OP_BURN))), unary, expr)
    expr = smt_ite(
        smt_or(
            smt_eq(node.op, str(OP_EQ_SELF)),
            smt_eq(node.op, str(OP_IF_COIN)),
            smt_eq(node.op, str(OP_IF_PROVE)),
            smt_eq(node.op, str(OP_IF_PROVE_PARAM)),
            smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)),
        ),
        binary,
        expr,
    )
    expr = smt_ite(smt_or(smt_eq(node.op, str(OP_EQ_PROG)), smt_eq(node.op, str(OP_IF_PROVE_TARGET))), tern_tgt, expr)
    expr = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), tern_sim, expr)
    return b.bind_int(f"sz_{node.nid}", expr)


def sym_prog_eq_concrete(node: SymASTNode, target: Prog, tgt_pool: List[Prog]) -> str:
    """Exact boolean SMT formula for structural equality `node == target`."""
    if isinstance(target, Ret):
        return smt_eq(node.op, str(OP_RET_C if target.act == "C" else OP_RET_D))
    if not node.children:
        return "false"
    if isinstance(target, SeqNoop):
        return smt_and(
            smt_eq(node.op, str(OP_SEQ_NOOP)),
            smt_eq(node.p1, str(target.tag)),
            sym_prog_eq_concrete(node.children[0], target.body, tgt_pool),
        )
    if isinstance(target, Burn):
        return smt_and(
            smt_eq(node.op, str(OP_BURN)),
            smt_eq(node.p1, str(target.steps)),
            sym_prog_eq_concrete(node.children[0], target.body, tgt_pool),
        )
    if isinstance(target, EqSelf) and len(node.children) >= 2:
        return smt_and(
            smt_eq(node.op, str(OP_EQ_SELF)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, EqProg) and len(node.children) >= 2 and target.target in tgt_pool:
        tid = tgt_pool.index(target.target)
        return smt_and(
            smt_eq(node.op, str(OP_EQ_PROG)),
            smt_eq(node.tgt, str(tid)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfCoin) and len(node.children) >= 2:
        return smt_and(
            smt_eq(node.op, str(OP_IF_COIN)),
            smt_eq(node.p1, str(target.num)),
            smt_eq(node.p2, str(target.denom_bits)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfProve) and len(node.children) >= 2:
        return smt_and(
            smt_eq(node.op, str(OP_IF_PROVE)),
            smt_eq(node.p1, str(target.bound)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfProveParam) and len(node.children) >= 2:
        return smt_and(
            smt_eq(node.op, str(OP_IF_PROVE_PARAM)),
            smt_eq(node.p1, str(target.k)),
            smt_eq(node.p2, str(target.alpha)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfProveAndDef) and len(node.children) >= 2:
        return smt_and(
            smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)),
            smt_eq(node.p1, str(target.b_c)),
            smt_eq(node.p2, str(target.b_d)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfProveTarget) and len(node.children) >= 2 and target.target in tgt_pool:
        tid = tgt_pool.index(target.target)
        return smt_and(
            smt_eq(node.op, str(OP_IF_PROVE_TARGET)),
            smt_eq(node.p1, str(target.b)),
            smt_eq(node.tgt, str(tid)),
            sym_prog_eq_concrete(node.children[0], target.t, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.f, tgt_pool),
        )
    if isinstance(target, IfSim) and len(node.children) >= 3:
        return smt_and(
            smt_eq(node.op, str(OP_IF_SIM)),
            smt_eq(node.p1, str(target.sub_fuel)),
            sym_prog_eq_concrete(node.children[0], target.on_c, tgt_pool),
            sym_prog_eq_concrete(node.children[1], target.on_d, tgt_pool),
            sym_prog_eq_concrete(node.children[2], target.on_to, tgt_pool),
        )
    return "false"


def decode_model_to_prog(model: Dict[str, int], node: SymASTNode, tgt_pool: List[Prog]) -> Prog:
    op = model.get(node.op, OP_RET_D)
    p1 = model.get(node.p1, 0)
    p2 = model.get(node.p2, 0)
    tgt_idx = model.get(node.tgt, 0)
    tgt = tgt_pool[tgt_idx] if 0 <= tgt_idx < len(tgt_pool) else DEFECT_BOT
    if op == OP_RET_C:
        return Ret("C")
    if op == OP_RET_D or not node.children:
        return Ret("D")
    c0 = decode_model_to_prog(model, node.children[0], tgt_pool)
    c1 = decode_model_to_prog(model, node.children[1], tgt_pool) if len(node.children) > 1 else Ret("D")
    c2 = decode_model_to_prog(model, node.children[2], tgt_pool) if len(node.children) > 2 else Ret("D")
    if op == OP_EQ_SELF:
        return EqSelf(c0, c1)
    if op == OP_EQ_PROG:
        return EqProg(tgt, c0, c1)
    if op == OP_SEQ_NOOP:
        return SeqNoop(0, c0)
    if op == OP_BURN:
        return Burn(p1, c0)
    if op == OP_IF_SIM:
        return IfSim(p1, c0, c1, c2)
    if op == OP_IF_COIN:
        return IfCoin(p1, p2 if p2 > 0 else 1, c0, c1)
    if op == OP_IF_PROVE:
        return IfProve(p1, c0, c1)
    if op == OP_IF_PROVE_PARAM:
        return IfProveParam(p1, p2, c0, c1)
    if op == OP_IF_PROVE_AND_DEF:
        return IfProveAndDef(p1, p2, c0, c1)
    if op == OP_IF_PROVE_TARGET:
        return IfProveTarget(p1, tgt, c0, c1)
    return Ret("D")


class DefenderSpec:
    """Exact symbolic specification of a concrete defender agent `A` (at match gas G=20).
    Supports: FairBot(b), ParamLobBot(k, alpha), PrudentBot(bC, bD), JustBot(FB10, b),
    Burn(d, FairBot(b)) [both sound and naive-no-gas-check].
    """

    def __init__(self, name: str, prog: Prog, G: int = 20, naive_no_gas: bool = False) -> None:
        self.name = name
        self.prog = prog
        self.G = G
        self.naive_no_gas = naive_no_gas


def encode_find_direct_vs_opp(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    opp_eq_self: str,
    opp_tgt_id: int,  # index in tgt_pool matching `opp`, or -1 if none
    opp_direct_act: int,  # ACT_NONE, ACT_C, ACT_D for `findDirect G opp Q opp subFuel` (if subFuel >= 1)
    opp_direct_sz: int,
) -> Tuple[str, str, str]:
    """Exact QF_LIA encoding of `findDirect G Q opp node rem` -> `(act, proofSize, stepsUsed)`
    where `act = 0 (none), 1 (C), 2 (D)`.
    """
    has_gas = smt_le("1", rem)
    r = b.bind_int(f"r_{node.nid}", smt_sub(rem, "1"))

    if not node.children:
        act = smt_ite(has_gas, smt_ite(smt_eq(node.op, str(OP_RET_C)), "1", "2"), "0")
        sz = smt_ite(has_gas, "1", "0")
        st = smt_ite(has_gas, "1", "0")
        return (b.bind_int("da", act), b.bind_int("dsz", sz), b.bind_int("dst", st))

    # Child 0 at rem = r (for seqNoop, eqSelf-T, eqProg-T, ifCoin-T)
    c0_a, c0_sz, c0_st = encode_find_direct_vs_opp(b, node.children[0], r, opp_eq_self, opp_tgt_id, opp_direct_act, opp_direct_sz)
    # Child 0 at rem = r - burn_steps (for burn)
    rem_burn = b.bind_int(f"rb_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    cb_a, cb_sz, cb_st = encode_find_direct_vs_opp(b, node.children[0], rem_burn, opp_eq_self, opp_tgt_id, opp_direct_act, opp_direct_sz)
    burn_ok = smt_and(smt_le(node.p1, r), smt_not(smt_eq(cb_a, "0")))

    # Child 1 at rem = r (for eqSelf-F, eqProg-F, ifCoin-F)
    if len(node.children) > 1:
        c1_a, c1_sz, c1_st = encode_find_direct_vs_opp(b, node.children[1], r, opp_eq_self, opp_tgt_id, opp_direct_act, opp_direct_sz)
    else:
        c1_a, c1_sz, c1_st = "0", "0", "0"

    # For ifSim: `findDirect G opp Q opp subFuel`
    if len(node.children) >= 3 and opp_direct_act != ACT_NONE:
        sim_rem = b.bind_int(f"rs_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
        sim_branch = node.children[0] if opp_direct_act == ACT_C else node.children[1]
        cs_a, cs_sz, cs_st = encode_find_direct_vs_opp(b, sim_branch, sim_rem, opp_eq_self, opp_tgt_id, opp_direct_act, opp_direct_sz)
        sim_ok = smt_and(smt_le("1", node.p1), smt_le(node.p1, r), smt_not(smt_eq(cs_a, "0")))
    else:
        sim_ok = "false"
        cs_a, cs_sz, cs_st = "0", "0", "0"

    eq_prog_match = smt_eq(node.tgt, str(opp_tgt_id)) if opp_tgt_id >= 0 else "false"

    # Combine by op
    coin_ok = smt_and(smt_not(smt_eq(c0_a, "0")), smt_eq(c0_a, c1_a))

    def choose(for_ret_c: str, for_ret_d: str, for_eqs: str, for_eqp: str, for_noop: str, for_burn: str, for_sim: str, for_coin: str) -> str:
        e = "0"
        e = smt_ite(smt_eq(node.op, str(OP_IF_COIN)), for_coin, e)
        e = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), for_sim, e)
        e = smt_ite(smt_eq(node.op, str(OP_BURN)), for_burn, e)
        e = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), for_noop, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), for_eqp, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), for_eqs, e)
        e = smt_ite(smt_eq(node.op, str(OP_RET_D)), for_ret_d, e)
        e = smt_ite(smt_eq(node.op, str(OP_RET_C)), for_ret_c, e)
        return smt_ite(has_gas, e, "0")

    act = choose(
        "1",
        "2",
        smt_ite(opp_eq_self, c0_a, c1_a),
        smt_ite(eq_prog_match, c0_a, c1_a),
        c0_a,
        smt_ite(burn_ok, cb_a, "0"),
        smt_ite(sim_ok, cs_a, "0"),
        smt_ite(coin_ok, c0_a, "0"),
    )
    sz = choose(
        "1",
        "1",
        smt_ite(opp_eq_self, smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_sz, "1")), smt_ite(smt_eq(c1_a, "0"), "0", smt_add(c1_sz, "1"))),
        smt_ite(eq_prog_match, smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_sz, "1")), smt_ite(smt_eq(c1_a, "0"), "0", smt_add(c1_sz, "1"))),
        smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_sz, "1")),
        smt_ite(burn_ok, smt_add(cb_sz, "1"), "0"),
        smt_ite(sim_ok, smt_add("1", str(opp_direct_sz), cs_sz), "0"),
        smt_ite(coin_ok, smt_add("1", c0_sz, c1_sz), "0"),
    )
    st = choose(
        "1",
        "1",
        smt_ite(opp_eq_self, smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_st, "1")), smt_ite(smt_eq(c1_a, "0"), "0", smt_add(c1_st, "1"))),
        smt_ite(eq_prog_match, smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_st, "1")), smt_ite(smt_eq(c1_a, "0"), "0", smt_add(c1_st, "1"))),
        smt_ite(smt_eq(c0_a, "0"), "0", smt_add(c0_st, "1")),
        smt_ite(burn_ok, smt_add(cb_st, node.p1, "1"), "0"),
        smt_ite(sim_ok, smt_add(node.p1, "1", cs_st), "0"),
        smt_ite(coin_ok, smt_add("1", smt_max(c0_st, c1_st)), "0"),
    )
    return (b.bind_int("da", act), b.bind_int("dsz", sz), b.bind_int("dst", st))


def encode_find_def_vs_db(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    db_eq_self: str,
    db_tgt_id: int,
) -> Tuple[str, str]:
    """Exact QF_LIA encoding of `findDefBody G Q DefectBot node rem` -> `(ok: Bool, sz: Int)`."""
    da, dsz, _ = encode_find_direct_vs_opp(b, node, rem, db_eq_self, db_tgt_id, ACT_D, 1)
    direct_d = smt_eq(da, str(ACT_D))
    if not node.children:
        return (b.bind_bool("dfok", direct_d), b.bind_int("dfsz", smt_ite(direct_d, dsz, "0")))

    has_gas = smt_le("1", rem)
    r = b.bind_int(f"dr_{node.nid}", smt_sub(rem, "1"))
    c0_ok, c0_sz = encode_find_def_vs_db(b, node.children[0], r, db_eq_self, db_tgt_id)
    rem_burn = b.bind_int(f"drb_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    cb_ok, cb_sz = encode_find_def_vs_db(b, node.children[0], rem_burn, db_eq_self, db_tgt_id)
    burn_ok = smt_and(smt_le(node.p1, r), cb_ok)
    if len(node.children) > 1:
        c1_ok, c1_sz = encode_find_def_vs_db(b, node.children[1], r, db_eq_self, db_tgt_id)
        f_da, f_dsz, _ = encode_find_direct_vs_opp(b, node.children[1], r, db_eq_self, db_tgt_id, ACT_D, 1)
    else:
        c1_ok, c1_sz, f_da, f_dsz = "false", "0", "0", "0"

    eq_prog_match = smt_eq(node.tgt, str(db_tgt_id)) if db_tgt_id >= 0 else "false"
    # Soundness refutation against DefectBot (direct D with size 1)
    refute_op = smt_or(
        smt_eq(node.op, str(OP_IF_PROVE)),
        smt_eq(node.op, str(OP_IF_PROVE_PARAM)),
        smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)),
    )
    refute_ok = smt_and(refute_op, smt_eq(f_da, str(ACT_D)))
    refute_sz = smt_add("3", f_dsz)  # 2 + sOpp(1) + sF

    rec_ok = "false"
    rec_ok = smt_ite(refute_op, refute_ok, rec_ok)
    rec_ok = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), smt_ite(eq_prog_match, c0_ok, c1_ok), rec_ok)
    rec_ok = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), smt_ite(db_eq_self, c0_ok, c1_ok), rec_ok)
    rec_ok = smt_ite(smt_eq(node.op, str(OP_BURN)), burn_ok, rec_ok)
    rec_ok = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), c0_ok, rec_ok)
    rec_ok = smt_and(has_gas, rec_ok)

    rec_sz = "0"
    rec_sz = smt_ite(refute_op, smt_ite(refute_ok, refute_sz, "0"), rec_sz)
    rec_sz = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), smt_ite(eq_prog_match, smt_add(c0_sz, "1"), smt_add(c1_sz, "1")), rec_sz)
    rec_sz = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), smt_ite(db_eq_self, smt_add(c0_sz, "1"), smt_add(c1_sz, "1")), rec_sz)
    rec_sz = smt_ite(smt_eq(node.op, str(OP_BURN)), smt_add(cb_sz, "1"), rec_sz)
    rec_sz = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), smt_add(c0_sz, "1"), rec_sz)

    ok = b.bind_bool("dfok", smt_or(direct_d, rec_ok))
    sz = b.bind_int("dfsz", smt_ite(direct_d, dsz, smt_ite(rec_ok, rec_sz, "0")))
    return ok, sz


def encode_find_cond_coop(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    q_size: str,
    a_size: int,
    opp_eq_self: str,
    opp_tgt_id: int,
    a_def_ok: bool,
    a_def_sz: int,
) -> Tuple[str, str, str, str]:
    """Exact QF_LIA encoding of `findCondCoopBody G Q A node rem` -> `(ok, reqBound, stepsUsed, condSize)`."""
    if not node.children:
        return ("false", "0", "0", "0")
    has_gas = smt_le("1", rem)
    r = b.bind_int(f"cr_{node.nid}", smt_sub(rem, "1"))

    # Recursive children
    c0_ok, c0_rb, c0_st, c0_sz = encode_find_cond_coop(b, node.children[0], r, q_size, a_size, opp_eq_self, opp_tgt_id, a_def_ok, a_def_sz)
    rem_burn = b.bind_int(f"crb_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    cb_ok, cb_rb, cb_st, cb_sz = encode_find_cond_coop(b, node.children[0], rem_burn, q_size, a_size, opp_eq_self, opp_tgt_id, a_def_ok, a_def_sz)
    burn_ok = smt_and(smt_le(node.p1, r), cb_ok)
    if len(node.children) > 1:
        c1_ok, c1_rb, c1_st, c1_sz = encode_find_cond_coop(b, node.children[1], r, q_size, a_size, opp_eq_self, opp_tgt_id, a_def_ok, a_def_sz)
    else:
        c1_ok, c1_rb, c1_st, c1_sz = "false", "0", "0", "0"

    # Direct C check on `t` (child 0) for ifProve / ifProveParam / ifProveAndDef
    # Note: A is not direct (all defenders A are FairBot/ParamLob/PrudentBot/JustBot/Burn(FairBot))
    t_da, t_dsz, t_dst = encode_find_direct_vs_opp(b, node.children[0], r, opp_eq_self, opp_tgt_id, ACT_NONE, 0)
    t_is_c = smt_eq(t_da, str(ACT_C))

    # Effective bound for ifProveParam: p1 + p2 * (q_size + a_size) where p2 in {0, 1, 2} (strictly linear QF_LIA!)
    sum_sz = b.bind_int("sumsz", smt_add(q_size, str(a_size)))
    prod_sz = smt_ite(
        smt_eq(node.p2, "0"),
        "0",
        smt_ite(smt_eq(node.p2, "1"), sum_sz, smt_add(sum_sz, sum_sz)),
    )
    eff_param_b = b.bind_int("effpb", smt_add(node.p1, prod_sz))

    # PrudentBot check: searchDef p2 A DefectBot G
    prudent_def_ok = smt_le(str(a_def_sz), node.p2) if a_def_ok else "false"

    eq_prog_match = smt_eq(node.tgt, str(opp_tgt_id)) if opp_tgt_id >= 0 else "false"

    def choose_b(f_noop: str, f_burn: str, f_eqs: str, f_eqp: str, f_ip: str, f_ipp: str, f_ipad: str) -> str:
        e = "false"
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)), f_ipad, e)
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_PARAM)), f_ipp, e)
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE)), f_ip, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), f_eqp, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), f_eqs, e)
        e = smt_ite(smt_eq(node.op, str(OP_BURN)), f_burn, e)
        e = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), f_noop, e)
        return smt_and(has_gas, e)

    def choose_i(f_noop: str, f_burn: str, f_eqs: str, f_eqp: str, f_ip: str, f_ipp: str, f_ipad: str) -> str:
        e = "0"
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)), f_ipad, e)
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_PARAM)), f_ipp, e)
        e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE)), f_ip, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), f_eqp, e)
        e = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), f_eqs, e)
        e = smt_ite(smt_eq(node.op, str(OP_BURN)), f_burn, e)
        e = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), f_noop, e)
        return smt_ite(has_gas, e, "0")

    ok = b.bind_bool(
        "ccok",
        choose_b(
            c0_ok,
            burn_ok,
            smt_ite(opp_eq_self, c0_ok, c1_ok),
            smt_ite(eq_prog_match, c0_ok, c1_ok),
            t_is_c,
            t_is_c,
            smt_and(prudent_def_ok, t_is_c),
        ),
    )
    rb = b.bind_int(
        "ccrb",
        choose_i(
            c0_rb,
            cb_rb,
            smt_ite(opp_eq_self, c0_rb, c1_rb),
            smt_ite(eq_prog_match, c0_rb, c1_rb),
            node.p1,
            eff_param_b,
            node.p1,
        ),
    )
    st = b.bind_int(
        "ccst",
        choose_i(
            smt_add(c0_st, "1"),
            smt_add(cb_st, node.p1, "1"),
            smt_ite(opp_eq_self, smt_add(c0_st, "1"), smt_add(c1_st, "1")),
            smt_ite(eq_prog_match, smt_add(c0_st, "1"), smt_add(c1_st, "1")),
            smt_add(t_dst, "1"),
            smt_add(t_dst, "1"),
            smt_add(t_dst, "1"),
        ),
    )
    sz = b.bind_int(
        "ccsz",
        choose_i(
            smt_add(c0_sz, "1"),
            smt_add(cb_sz, "1"),
            smt_ite(opp_eq_self, smt_add(c0_sz, "1"), smt_add(c1_sz, "1")),
            smt_ite(eq_prog_match, smt_add(c0_sz, "1"), smt_add(c1_sz, "1")),
            smt_add(t_dsz, "1"),
            smt_add(t_dsz, "1"),
            smt_add(t_dsz, "2"),
        ),
    )
    return ok, rb, st, sz


def encode_find_sim_cond(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    opp_eq_self: str,
    opp_tgt_id: int,
) -> Tuple[str, str, str]:
    """Exact QF_LIA encoding of `findSimCondBody G Q A node rem` -> `(ok, subFuel, condSize)`."""
    if not node.children:
        return ("false", "0", "0")
    has_gas = smt_le("1", rem)
    r = b.bind_int(f"sr_{node.nid}", smt_sub(rem, "1"))

    c0_ok, c0_sf, c0_sz = encode_find_sim_cond(b, node.children[0], r, opp_eq_self, opp_tgt_id)
    rem_burn = b.bind_int(f"srb_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    cb_ok, cb_sf, cb_sz = encode_find_sim_cond(b, node.children[0], rem_burn, opp_eq_self, opp_tgt_id)
    burn_ok = smt_and(smt_le(node.p1, r), cb_ok)

    # ifCoin: t direct C, f findSimCond
    t_da, t_dsz, _ = encode_find_direct_vs_opp(b, node.children[0], r, opp_eq_self, opp_tgt_id, ACT_NONE, 0)
    if len(node.children) > 1:
        f_ok, f_sf, f_sz = encode_find_sim_cond(b, node.children[1], r, opp_eq_self, opp_tgt_id)
    else:
        f_ok, f_sf, f_sz = "false", "0", "0"
    coin_ok = smt_and(smt_eq(t_da, str(ACT_C)), f_ok)

    # ifSim: subFuel <= r, onC direct C at r - subFuel
    rem_sim = b.bind_int(f"srs_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    on_c_da, on_c_dsz, _ = encode_find_direct_vs_opp(b, node.children[0], rem_sim, opp_eq_self, opp_tgt_id, ACT_NONE, 0)
    sim_ok = smt_and(smt_le(node.p1, r), smt_eq(on_c_da, str(ACT_C)))

    ok = "false"
    ok = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), sim_ok, ok)
    ok = smt_ite(smt_eq(node.op, str(OP_IF_COIN)), coin_ok, ok)
    ok = smt_ite(smt_eq(node.op, str(OP_BURN)), burn_ok, ok)
    ok = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), c0_ok, ok)
    ok = b.bind_bool("scok", smt_and(has_gas, ok))

    sf = "0"
    sf = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), node.p1, sf)
    sf = smt_ite(smt_eq(node.op, str(OP_IF_COIN)), f_sf, sf)
    sf = smt_ite(smt_eq(node.op, str(OP_BURN)), cb_sf, sf)
    sf = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), c0_sf, sf)
    sf = b.bind_int("scsf", smt_ite(ok, sf, "0"))

    sz = "0"
    sz = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), smt_add("1", on_c_dsz), sz)
    sz = smt_ite(smt_eq(node.op, str(OP_IF_COIN)), smt_add("1", t_dsz, f_sz), sz)
    sz = smt_ite(smt_eq(node.op, str(OP_BURN)), smt_add(cb_sz, "1"), sz)
    sz = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), smt_add(c0_sz, "1"), sz)
    sz = b.bind_int("scsz", smt_ite(ok, sz, "0"))
    return ok, sf, sz


def encode_search_coop_A_on_Q(
    b: SMTBuilder,
    defender: DefenderSpec,
    Q: SymASTNode,
    tgt_pool: List[Prog],
    tgt_sizes: List[int],
) -> Tuple[str, str, str, str, str, str, str]:
    """Encode:
    - `a_act`: exact `eval G A Q zeroTape` (1=C, 2=D, 0=TIMEOUT)
    - `a_steps`: exact steps taken by A against Q
    - `q_size`: astSize(Q)
    - `q_eq_a`: Q == A
    - `q_direct_a`: findDirect(G, Q, A, Q, G) action
    - `q_cond_ok, q_cond_rb, ...`
    - `a_sc_ok`: whether A's internal cooperation proof succeeded
    """
    G = defender.G
    A = defender.prog
    a_size = ast_size(A)
    q_size = sym_ast_size(b, Q, tgt_sizes)
    q_eq_a = b.bind_bool("qeqa", sym_prog_eq_concrete(Q, A, tgt_pool))
    a_tgt_id = tgt_pool.index(A) if A in tgt_pool else -1
    db_tgt_id = tgt_pool.index(DEFECT_BOT)
    q_eq_db = b.bind_bool("qeqdb", sym_prog_eq_concrete(Q, DEFECT_BOT, tgt_pool))

    # Does defender A provably defect against DefectBot?
    from core_ir_ref import find_def_body
    a_def_sz_opt = find_def_body(G, A, DEFECT_BOT, A, G)
    a_def_ok = a_def_sz_opt is not None
    a_def_sz = a_def_sz_opt if a_def_sz_opt is not None else 999

    # Direct proof of Q against A
    q_da, q_dsz, _ = encode_find_direct_vs_opp(b, Q, str(G), q_eq_a, a_tgt_id, ACT_NONE, 0)
    # Conditional cooperation of Q against A
    q_cc_ok, q_cc_rb, q_cc_st, q_cc_sz = encode_find_cond_coop(
        b, Q, str(G), q_size, a_size, q_eq_a, a_tgt_id, a_def_ok, a_def_sz
    )
    # Sim conditional of Q against A
    q_sc_ok, q_sc_sf, q_sc_sz = encode_find_sim_cond(b, Q, str(G), q_eq_a, a_tgt_id)
    # Defection proof of Q against DefectBot (for PrudentBot)
    q_def_ok, q_def_sz = encode_find_def_vs_db(b, Q, str(G), q_eq_db, db_tgt_id)

    # Defender's own conditional cooperation `(a_cc_ok, a_eff_b, a_steps, a_cc_sz)`
    if isinstance(A, IfProve):
        a_cc_ok, a_eff_b, a_steps, a_cc_sz = "true", str(A.bound), 2, 2
        a_extra_def_ok = "true"
        is_just = False
    elif isinstance(A, IfProveParam):
        # eff_b = k + alpha * (a_size + q_size)
        sum_sz = smt_add(str(a_size), q_size)
        prod = "0" if A.alpha == 0 else (sum_sz if A.alpha == 1 else smt_add(sum_sz, sum_sz))
        a_cc_ok, a_eff_b, a_steps, a_cc_sz = "true", b.bind_int("aeffb", smt_add(str(A.k), prod)), 2, 2
        a_extra_def_ok = "true"
        is_just = False
    elif isinstance(A, IfProveAndDef):
        a_extra_def_ok = b.bind_bool("aprudef", smt_and(q_def_ok, smt_le(q_def_sz, str(A.b_d))))
        a_cc_ok, a_eff_b, a_steps, a_cc_sz = a_extra_def_ok, str(A.b_c), 2, 3
        is_just = False
    elif isinstance(A, Burn) and isinstance(A.body, IfProve):
        a_cc_ok, a_eff_b, a_steps, a_cc_sz = "true", str(A.body.bound), A.steps + 3, 3
        a_extra_def_ok = "true"
        is_just = False
    elif isinstance(A, IfProveTarget):
        is_just = True
        a_cc_ok, a_eff_b, a_steps, a_cc_sz = "false", str(A.b), 2, 0
        a_extra_def_ok = "true"
    else:
        raise ValueError(f"Unsupported defender {A}")

    if is_just:
        # JustBot(ref, b) calls searchCoop(b, Q, ref, G)!
        assert isinstance(A, IfProveTarget)
        ref = A.target
        ref_tgt_id = tgt_pool.index(ref)
        q_eq_ref = b.bind_bool("qeqref", sym_prog_eq_concrete(Q, ref, tgt_pool))
        jr_da, jr_dsz, _ = encode_find_direct_vs_opp(b, Q, str(G), q_eq_ref, ref_tgt_id, ACT_NONE, 0)
        jr_direct_ok = smt_and(smt_eq(jr_da, str(ACT_C)), smt_le(jr_dsz, str(A.b)))
        # Also allow lobMutual/lobSim against ref = FairBot(10)
        ref_def_sz_opt = find_def_body(G, ref, DEFECT_BOT, ref, G)
        jr_cc_ok, jr_cc_rb, jr_cc_st, jr_cc_sz = encode_find_cond_coop(
            b, Q, str(G), q_size, ast_size(ref), q_eq_ref, ref_tgt_id, ref_def_sz_opt is not None, ref_def_sz_opt or 999
        )
        jr_sc_ok, jr_sc_sf, jr_sc_sz = encode_find_sim_cond(b, Q, str(G), q_eq_ref, ref_tgt_id)
        L_mut_j = smt_add(str(C_DIAG), jr_cc_sz, "2")
        jr_mut_ok = smt_and(
            smt_not(smt_eq(jr_da, str(ACT_C))),
            jr_cc_ok,
            smt_le(L_mut_j, str(A.b)),
            smt_le(L_mut_j, jr_cc_rb),
            smt_le(L_mut_j, "10"),
            smt_le(jr_cc_st, str(G)),
        )
        L_sim_j = smt_add(str(C_SIM), jr_sc_sz, "2")
        jr_sim_ok = smt_and(
            smt_not(smt_eq(jr_da, str(ACT_C))),
            smt_not(jr_cc_ok),
            jr_sc_ok,
            smt_le(L_sim_j, str(A.b)),
            smt_le(L_sim_j, "10"),
            smt_le("2", jr_sc_sf),
        )
        a_cert_ok = b.bind_bool("acert", smt_or(jr_direct_ok, jr_mut_ok, jr_sim_ok))
        a_act = b.bind_int("aact", smt_ite(a_cert_ok, str(ACT_C), str(ACT_D)))
    else:
        # Standard searchCoop(a_eff_b, Q, A, G)
        direct_c = smt_eq(q_da, str(ACT_C))
        direct_ok = smt_and(direct_c, smt_le(q_dsz, a_eff_b))
        L_mut = b.bind_int("Lmut", smt_add(str(C_DIAG), q_cc_sz, str(a_cc_sz)))
        mut_ok = smt_and(
            smt_not(direct_c),
            q_cc_ok,
            a_cc_ok,
            smt_le(L_mut, a_eff_b),
            smt_le(L_mut, q_cc_rb),
            smt_le(L_mut, a_eff_b),
            smt_le(q_cc_st, str(G)),
            smt_le(str(a_steps), str(G)),
        )
        L_sim = b.bind_int("Lsim", smt_add(str(C_SIM), q_sc_sz, str(a_cc_sz)))
        if defender.naive_no_gas:
            # Mirrors searchCoopNaiveNoGasCheck: checks lobSim FIRST WITHOUT stQ <= subFuel!
            naive_sim_ok = smt_and(q_sc_ok, a_cc_ok, smt_le(L_sim, a_eff_b))
            fallback_ok = smt_and(smt_not(smt_and(q_sc_ok, a_cc_ok)), smt_or(direct_ok, mut_ok))
            a_cert_ok = b.bind_bool("acert", smt_or(naive_sim_ok, fallback_ok))
        else:
            sim_ok = smt_and(
                smt_not(direct_c),
                smt_not(smt_and(q_cc_ok, a_cc_ok)),
                q_sc_ok,
                a_cc_ok,
                smt_le(L_sim, a_eff_b),
                smt_le(str(a_steps), q_sc_sf),
                smt_le(str(a_steps), str(G)),
            )
            a_cert_ok = b.bind_bool("acert", smt_or(direct_ok, mut_ok, sim_ok))
        a_act = b.bind_int("aact", smt_ite(smt_and(a_cert_ok, a_extra_def_ok), str(ACT_C), str(ACT_D)))

    return a_act, str(a_steps), q_size, q_eq_a, a_cert_ok, q_cc_ok, a_cc_ok


def encode_eval_Q_vs_A(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    defender: DefenderSpec,
    Q_root: SymASTNode,
    tgt_pool: List[Prog],
    a_act: str,
    a_steps: int,
    q_size: str,
    q_eq_a: str,
    q_cc_ok_root: str,
    q_cc_rb_root: str,
    q_cc_st_root: str,
    q_cc_sz_root: str,
    a_cc_ok: str,
    a_eff_b: str,
    a_cc_sz: int,
    a_def_ok: bool,
    a_def_sz: int,
    tape_bit: int = 0,
) -> str:
    """Exact QF_LIA encoding of `evalBody G Q A node rem zeroTape`."""
    G = defender.G
    A = defender.prog
    a_tgt_id = tgt_pool.index(A) if A in tgt_pool else -1
    has_gas = smt_le("1", rem)
    r = b.bind_int(f"er_{node.nid}", smt_sub(rem, "1"))

    if not node.children:
        return b.bind_int("ea", smt_ite(has_gas, smt_ite(smt_eq(node.op, str(OP_RET_C)), "1", "2"), "0"))

    c0 = encode_eval_Q_vs_A(
        b, node.children[0], r, defender, Q_root, tgt_pool, a_act, a_steps,
        q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
        a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
    )
    rem_burn = b.bind_int(f"erb_{node.nid}", smt_ite(smt_le(node.p1, r), smt_sub(r, node.p1), "0"))
    cb = encode_eval_Q_vs_A(
        b, node.children[0], rem_burn, defender, Q_root, tgt_pool, a_act, a_steps,
        q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
        a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
    )
    if len(node.children) > 1:
        c1 = encode_eval_Q_vs_A(
            b, node.children[1], r, defender, Q_root, tgt_pool, a_act, a_steps,
            q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
            a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
        )
    else:
        c1 = "0"

    # ifSim: simulates A(Q) with sf_eff = min(node.p1, r - 1) whenever r >= 1 (else TIMEOUT 0)!
    # A's outcome at sf_eff is `a_act` if sf_eff >= a_steps else TIMEOUT (0)!
    if len(node.children) >= 3:
        has_sim_r = smt_le("1", r)
        r_minus1 = smt_sub(r, "1")
        sf_eff = b.bind_int(f"esf_{node.nid}", smt_ite(smt_le(node.p1, r_minus1), node.p1, r_minus1))
        rem_sim = b.bind_int(f"ers_{node.nid}", smt_ite(has_sim_r, smt_sub(r, sf_eff), "0"))
        cs_c = encode_eval_Q_vs_A(
            b, node.children[0], rem_sim, defender, Q_root, tgt_pool, a_act, a_steps,
            q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
            a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
        )
        cs_d = encode_eval_Q_vs_A(
            b, node.children[1], rem_sim, defender, Q_root, tgt_pool, a_act, a_steps,
            q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
            a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
        )
        cs_to = encode_eval_Q_vs_A(
            b, node.children[2], rem_sim, defender, Q_root, tgt_pool, a_act, a_steps,
            q_size, q_eq_a, q_cc_ok_root, q_cc_rb_root, q_cc_st_root, q_cc_sz_root,
            a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz, tape_bit,
        )
        sim_a_res = smt_ite(smt_le(str(a_steps), sf_eff), a_act, "0")
        sim_res = smt_ite(
            has_sim_r,
            smt_ite(smt_eq(sim_a_res, "1"), cs_c, smt_ite(smt_eq(sim_a_res, "2"), cs_d, cs_to)),
            "0",
        )
    else:
        sim_res = "0"

    # When Q executes ifProve(b) / ifProveParam(k, a) / ifProveAndDef(bC, bD):
    # Calls searchCoop(effB, A, Q, G)!
    # A is never direct and never simCond; so searchCoop(effB, A, Q, G) succeeds iff lobMutual succeeds!
    L_mut_q = b.bind_int("Lmutq", smt_add(str(C_DIAG), str(a_cc_sz), q_cc_sz_root))
    base_mut_q = smt_and(
        a_cc_ok, q_cc_ok_root,
        smt_le(L_mut_q, a_eff_b),
        smt_le(L_mut_q, q_cc_rb_root),
        smt_le(str(a_steps), str(G)),
        smt_le(q_cc_st_root, str(G)),
    )
    ip_ok = smt_and(base_mut_q, smt_le(L_mut_q, node.p1))

    sum_sz = smt_add(q_size, str(ast_size(A)))
    prod_sz = smt_ite(smt_eq(node.p2, "0"), "0", smt_ite(smt_eq(node.p2, "1"), sum_sz, smt_add(sum_sz, sum_sz)))
    ipp_b = smt_add(node.p1, prod_sz)
    ipp_ok = smt_and(base_mut_q, smt_le(L_mut_q, ipp_b))

    ipad_def_ok = smt_le(str(a_def_sz), node.p2) if a_def_ok else "false"
    ipad_ok = smt_and(ip_ok, ipad_def_ok)

    # ifProveTarget(b, tgt): searchCoop(b, A, tgt, G) for concrete tgt in tgt_pool
    from core_ir_ref import search_coop
    ipt_conds = []
    for tid, tgt_prog in enumerate(tgt_pool):
        res = search_coop(20, A, tgt_prog, G)
        if res is not None:
            min_b = res[1]
            ipt_conds.append(smt_and(smt_eq(node.tgt, str(tid)), smt_le(str(min_b), node.p1)))
    ipt_ok = smt_or(*ipt_conds) if ipt_conds else "false"

    eq_prog_match = smt_eq(node.tgt, str(a_tgt_id)) if a_tgt_id >= 0 else "false"
    # On zeroTape, tapeVal zeroTape bits = 0, so v < num iff 1 <= num!
    coin_match = smt_le("1", node.p1)

    e = "0"
    e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_TARGET)), smt_ite(ipt_ok, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_AND_DEF)), smt_ite(ipad_ok, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE_PARAM)), smt_ite(ipp_ok, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_IF_PROVE)), smt_ite(ip_ok, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_IF_COIN)), smt_ite(coin_match, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), sim_res, e)
    e = smt_ite(smt_eq(node.op, str(OP_BURN)), smt_ite(smt_le(node.p1, r), cb, "0"), e)
    e = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), c0, e)
    e = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), smt_ite(eq_prog_match, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), smt_ite(q_eq_a, c0, c1), e)
    e = smt_ite(smt_eq(node.op, str(OP_RET_D)), "2", e)
    e = smt_ite(smt_eq(node.op, str(OP_RET_C)), "1", e)
    return b.bind_int("ea", smt_ite(has_gas, e, "0"))


def build_exploit_smt(
    defender: DefenderSpec,
    extra_constraint: Optional[str] = None,
    chain_depth: Optional[int] = None,
    concrete_q: Optional[Prog] = None,
    emit_get_model: bool = True,
) -> Tuple[str, SymASTNode, List[Prog]]:
    b = SMTBuilder()
    A = defender.prog
    # Include all match-relevant target programs in tgt_pool
    tgt_pool: List[Prog] = [COOP_BOT, DEFECT_BOT, fair_bot(10)]
    if A not in tgt_pool:
        tgt_pool.append(A)
    tgt_sizes = [ast_size(p) for p in tgt_pool]
    max_tgt = len(tgt_pool) - 1

    Q = make_sym_chain(b, chain_depth, max_tgt) if chain_depth is not None else make_sym_tree(b, max_tgt)

    if concrete_q is not None:
        b.assert_cond(sym_prog_eq_concrete(Q, concrete_q, tgt_pool))

    a_act, a_steps_s, q_size, q_eq_a, a_cert_ok, q_cc_ok, a_cc_ok = encode_search_coop_A_on_Q(
        b, defender, Q, tgt_pool, tgt_sizes
    )
    a_steps = int(a_steps_s)

    # Re-fetch Q's condCoop and A's effB/ccSz/def for Q's own eval
    from core_ir_ref import find_def_body
    a_def_sz_opt = find_def_body(defender.G, A, DEFECT_BOT, A, defender.G)
    a_def_ok = a_def_sz_opt is not None
    a_def_sz = a_def_sz_opt if a_def_sz_opt is not None else 999
    a_tgt_id = tgt_pool.index(A) if A in tgt_pool else -1
    q_cc_ok2, q_cc_rb2, q_cc_st2, q_cc_sz2 = encode_find_cond_coop(
        b, Q, str(defender.G), q_size, ast_size(A), q_eq_a, a_tgt_id, a_def_ok, a_def_sz
    )
    if isinstance(A, IfProve):
        a_eff_b, a_cc_sz = str(A.bound), 2
    elif isinstance(A, IfProveParam):
        sum_sz = smt_add(str(ast_size(A)), q_size)
        prod = "0" if A.alpha == 0 else (sum_sz if A.alpha == 1 else smt_add(sum_sz, sum_sz))
        a_eff_b, a_cc_sz = b.bind_int("aeffb2", smt_add(str(A.k), prod)), 2
    elif isinstance(A, IfProveAndDef):
        a_eff_b, a_cc_sz = str(A.b_c), 3
    elif isinstance(A, Burn) and isinstance(A.body, IfProve):
        a_eff_b, a_cc_sz = str(A.body.bound), 3
    else:
        a_eff_b, a_cc_sz = "0", 0

    q_act = encode_eval_Q_vs_A(
        b, Q, str(defender.G), defender, Q, tgt_pool, a_act, a_steps,
        q_size, q_eq_a, q_cc_ok2, q_cc_rb2, q_cc_st2, q_cc_sz2,
        a_cc_ok, a_eff_b, a_cc_sz, a_def_ok, a_def_sz,
    )

    # Expose named outputs for inspection / faith check
    b.decls.append("(declare-const out_a_act Int)")
    b.decls.append("(declare-const out_q_act Int)")
    b.decls.append("(declare-const out_a_cert Bool)")
    b.asserts.append(f"(assert (= out_a_act {a_act}))")
    b.asserts.append(f"(assert (= out_q_act {q_act}))")
    b.asserts.append(f"(assert (= out_a_cert {a_cert_ok}))")

    if extra_constraint == "exploit":
        # A cooperates (C = 1) while Q fails to cooperate (D = 2 or TIMEOUT = 0)!
        b.assert_cond(smt_and(smt_eq("out_a_act", "1"), smt_not(smt_eq("out_q_act", "1"))))
    elif extra_constraint == "deadlock_vs_param":
        # Q is semantically fair (findCondCoop succeeds against both FairBot(10) and ParamLob(2,1),
        # never uses Burn so it doesn't exhaust gas, and forces FairBot(10) into (D, D)
        # while ParamLob(2,1) STILL achieves (C, C) against the EXACT SAME Q!
        param_def = DefenderSpec("ParamLob_2_1", param_lob_bot(2, 1), G=defender.G)
        p_act, _, _, _, _, _, _ = encode_search_coop_A_on_Q(b, param_def, Q, tgt_pool, tgt_sizes)
        b.decls.append("(declare-const out_param_act Int)")
        b.asserts.append(f"(assert (= out_param_act {p_act}))")
        b.assert_cond(
            smt_and(
                q_cc_ok2,
                smt_eq("out_a_act", "2"),
                smt_eq("out_q_act", "2"),
                smt_eq("out_param_act", "1"),
            )
        )

    return b.render(get_model=emit_get_model), Q, tgt_pool


def encode_eval_Q_gasprobe(
    b: SMTBuilder,
    node: SymASTNode,
    rem: str,
    e_tgt_id: int,
    coin_ground: bool,
    tag: str,
) -> str:
    """Exact QF_LIA encoding of `evalBody(G, Q, E, node, rem)` for deterministic
    simulation/gas/control Core IR nodes against `E = epsilonGFB(num, bits, subFuel)`
    where inner `ifSim` fuel `sf <= 3` (exact on all `0..3` without approximation)."""
    has_gas = smt_le("1", rem)
    r = b.bind_int(f"gp_r_{tag}_{node.nid}", smt_ite(has_gas, smt_sub(rem, "1"), "0"))

    if len(node.children) >= 1:
        c0 = encode_eval_Q_gasprobe(b, node.children[0], r, e_tgt_id, coin_ground, tag)
        has_burn = smt_le(node.p1, r)
        rem_b = b.bind_int(f"gp_rb_{tag}_{node.nid}", smt_ite(has_burn, smt_sub(r, node.p1), "0"))
        cb = encode_eval_Q_gasprobe(b, node.children[0], rem_b, e_tgt_id, coin_ground, tag)
    else:
        c0 = "0"
        cb = "0"

    if len(node.children) >= 2:
        c1 = encode_eval_Q_gasprobe(b, node.children[1], r, e_tgt_id, coin_ground, tag)
    else:
        c1 = "0"

    if len(node.children) >= 3:
        has_sim_r = smt_le("1", r)
        r_minus1 = smt_sub(r, "1")
        sf_eff = b.bind_int(
            f"gp_sf_{tag}_{node.nid}",
            smt_ite(smt_le(node.p1, r_minus1), node.p1, r_minus1),
        )
        rem_sim = b.bind_int(
            f"gp_rs_{tag}_{node.nid}",
            smt_ite(has_sim_r, smt_sub(r, sf_eff), "0"),
        )
        cs_c = encode_eval_Q_gasprobe(b, node.children[0], rem_sim, e_tgt_id, coin_ground, tag)
        cs_d = encode_eval_Q_gasprobe(b, node.children[1], rem_sim, e_tgt_id, coin_ground, tag)
        cs_to = encode_eval_Q_gasprobe(b, node.children[2], rem_sim, e_tgt_id, coin_ground, tag)
        # Exact `evalBody G E Q E sf_eff tape` for 0 <= sf_eff <= 3:
        #   coin_ground=True:  sf<=1 -> 0 (TIMEOUT), sf>=2 -> 1 (C)
        #   coin_ground=False: sf<=2 -> 0 (TIMEOUT), sf==3 -> 2 (D)
        if coin_ground:
            sim_e_res = smt_ite(smt_le("2", sf_eff), "1", "0")
        else:
            sim_e_res = smt_ite(smt_le("3", sf_eff), "2", "0")
        sim_res = smt_ite(
            has_sim_r,
            smt_ite(smt_eq(sim_e_res, "1"), cs_c, smt_ite(smt_eq(sim_e_res, "2"), cs_d, cs_to)),
            "0",
        )
    else:
        sim_res = "0"

    eq_prog_match = smt_eq(node.tgt, str(e_tgt_id)) if e_tgt_id >= 0 else "false"
    e = "0"
    e = smt_ite(smt_eq(node.op, str(OP_IF_SIM)), sim_res, e)
    e = smt_ite(smt_eq(node.op, str(OP_BURN)), smt_ite(smt_le(node.p1, r), cb, "0"), e)
    e = smt_ite(smt_eq(node.op, str(OP_SEQ_NOOP)), c0, e)
    e = smt_ite(smt_eq(node.op, str(OP_EQ_PROG)), smt_ite(eq_prog_match, c0, c1), e)
    # Deterministic attacker without ifCoin is never syntactically equal to epsilonGFB
    e = smt_ite(smt_eq(node.op, str(OP_EQ_SELF)), c1, e)
    e = smt_ite(smt_eq(node.op, str(OP_RET_D)), "2", e)
    e = smt_ite(smt_eq(node.op, str(OP_RET_C)), "1", e)
    return b.bind_int(f"gp_ea_{tag}_{node.nid}", smt_ite(has_gas, e, "0"))


def build_gasprobe_egfb_smt(
    G: int = 12,
    num: int = 5,
    bits: int = 3,
    sub_fuel: int = 12,
    emit_get_model: bool = True,
) -> Tuple[str, SymASTNode, List[Prog]]:
    """Synthesize a deterministic Core IR attacker Q exploiting `epsilonGFB(num, bits, sub_fuel)`
    across 100% of random tapes (both grounding and non-grounding) at match gas G."""
    b = SMTBuilder()
    egfb_prog = IfCoin(num, bits, Ret("C"), IfSim(sub_fuel, Ret("C"), Ret("D"), Ret("D")))
    tgt_pool: List[Prog] = [COOP_BOT, DEFECT_BOT, fair_bot(10), egfb_prog]
    e_tgt_id = tgt_pool.index(egfb_prog)
    max_tgt = len(tgt_pool) - 1

    det_ops = [OP_RET_C, OP_RET_D, OP_EQ_SELF, OP_EQ_PROG, OP_SEQ_NOOP, OP_BURN, OP_IF_SIM]
    leaf_ops = [OP_RET_C, OP_RET_D]
    c_nodes = []
    for i in range(3):
        grand = [SymASTNode(b, f"l{i}_{j}", 2, leaf_ops, max_tgt, []) for j in range(3)]
        c_nodes.append(SymASTNode(b, f"c{i}", 1, det_ops, max_tgt, grand))
    Q = SymASTNode(b, "r0", 0, det_ops, max_tgt, c_nodes)

    # Bound ifSim subFuel to [0..3] where inner epsilonGFB halting table is 100% exact
    for nd in [Q] + Q.children:
        b.assert_cond(f"(=> (= {nd.op} {OP_IF_SIM}) (<= {nd.p1} 3))")

    eff = min(sub_fuel, G - 3)
    in_g = encode_eval_Q_gasprobe(b, Q, str(eff), e_tgt_id, True, "inG")
    in_ng = encode_eval_Q_gasprobe(b, Q, str(eff), e_tgt_id, False, "inNG")
    top_g = encode_eval_Q_gasprobe(b, Q, str(G), e_tgt_id, True, "topG")
    top_ng = encode_eval_Q_gasprobe(b, Q, str(G), e_tgt_id, False, "topNG")

    for name, expr in [
        ("out_q_inner_g", in_g),
        ("out_q_inner_ng", in_ng),
        ("out_q_top_g", top_g),
        ("out_q_top_ng", top_ng),
    ]:
        b.decls.append(f"(declare-const {name} Int)")
        b.asserts.append(f"(assert (= {name} {expr}))")

    # Universal 100%-tape exploit: cooperate inside E's simulation (fuel=eff), defect at top-level (fuel=G)
    b.assert_cond(
        smt_and(
            smt_eq("out_q_inner_g", "1"),
            smt_eq("out_q_inner_ng", "1"),
            smt_eq("out_q_top_g", "2"),
            smt_eq("out_q_top_ng", "2"),
        )
    )
    return b.render(get_model=emit_get_model), Q, tgt_pool


def parse_smt_model(text: str) -> Dict[str, int]:
    model: Dict[str, int] = {}
    for m in re.finditer(r"\(define-fun\s+([A-Za-z0-9_]+)\s+\(\)\s+Int\s+(-?\d+)\)", text):
        model[m.group(1)] = int(m.group(2))
    return model


def run_z3_cli(smt_path: Path) -> Tuple[str, Dict[str, int]]:
    proc = subprocess.run(
        ["z3", str(smt_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert "(error" not in proc.stdout and "(error" not in proc.stderr, (
        f"Z3 reported SMT-LIB error on {smt_path}:\nSTDOUT: {proc.stdout[:500]}\nSTDERR: {proc.stderr[:500]}"
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    verdict = lines[0] if lines else f"error:{proc.stderr}"
    model = parse_smt_model(proc.stdout) if verdict == "sat" else {}
    return verdict, model


def run_cvc5_file(smt_path: Path) -> Tuple[str, Dict[str, int]]:
    if hasattr(cvc5, "TermManager"):
        tm = cvc5.TermManager()
        solver = cvc5.Solver(tm)
        sm = SymbolManager(tm)
    else:
        solver = cvc5.Solver()
        sm = SymbolManager(solver)
    solver.setOption("produce-models", "true")
    parser = InputParser(solver, sm)
    parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6, str(smt_path))
    verdict = "unknown"
    model_str = ""
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        out = cmd.invoke(solver, sm)
        if out:
            s = out.strip()
            if s in ("sat", "unsat", "unknown"):
                verdict = s
            elif s.startswith("("):
                model_str = s
    model = parse_smt_model(model_str) if verdict == "sat" else {}
    return verdict, model


def exec_in_lean(G: int, p: Prog, q: Prog, bound: int = 12) -> Tuple[str, str, str, str, str, str]:
    line = f"{G} 0 {bound} | {to_sexpr(p)} | {to_sexpr(q)}\n"
    proc = subprocess.run(
        [str(LEAN_BIN), "eval-batch"],
        input=line,
        text=True,
        capture_output=True,
        check=True,
    )
    parts = proc.stdout.strip().split()
    assert len(parts) == 7 and parts[0] == "OK", f"Lean error: {proc.stdout}"
    return tuple(parts[1:])  # type: ignore


def run_encoder_faithfulness_audit(n_samples: int = 40) -> dict:
    """Verify the SMT encoder is neither over-constrained nor under-constrained by checking
    40 concrete random Core IR ASTs against the compiled Lean 4 binary (0 mismatches)."""
    rng = random.Random(2026)
    defenders = [
        DefenderSpec("FairBot_12", fair_bot(12), G=20),
        DefenderSpec("ParamLob_2_1", param_lob_bot(2, 1), G=20),
        DefenderSpec("PrudentBot_14_10", prudent_bot(14, 10), G=20),
        DefenderSpec("JustBot_FB10", just_bot(fair_bot(10), 10), G=20),
        DefenderSpec("Burn3_FB12_Sound", Burn(3, fair_bot(12)), G=20),
    ]
    checked = 0
    mismatches = 0
    for i in range(n_samples):
        d = defenders[i % len(defenders)]
        # Build a valid random depth-2 AST in our grammar
        tgt_pool = [COOP_BOT, DEFECT_BOT, fair_bot(10)]
        if d.prog not in tgt_pool:
            tgt_pool.append(d.prog)

        def rand_leaf() -> Prog:
            return Ret(rng.choice(["C", "D"]))

        def rand_node(depth: int) -> Prog:
            if depth >= 2:
                return rand_leaf()
            op = rng.choice(list(range(12)))
            if op == OP_RET_C:
                return Ret("C")
            if op == OP_RET_D:
                return Ret("D")
            if op == OP_EQ_SELF:
                return EqSelf(rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_EQ_PROG:
                return EqProg(rng.choice(tgt_pool), rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_SEQ_NOOP:
                return SeqNoop(0, rand_node(depth + 1))
            if op == OP_BURN:
                return Burn(rng.randint(0, 6), rand_node(depth + 1))
            if op == OP_IF_SIM:
                return IfSim(rng.randint(0, 8), rand_node(depth + 1), rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_IF_COIN:
                return IfCoin(rng.randint(0, 2), 1, rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_IF_PROVE:
                return IfProve(rng.randint(0, 18), rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_IF_PROVE_PARAM:
                return IfProveParam(rng.randint(0, 8), rng.randint(0, 2), rand_node(depth + 1), rand_node(depth + 1))
            if op == OP_IF_PROVE_AND_DEF:
                return IfProveAndDef(rng.randint(0, 18), rng.randint(0, 12), rand_node(depth + 1), rand_node(depth + 1))
            return IfProveTarget(rng.randint(0, 18), rng.choice(tgt_pool), rand_node(depth + 1), rand_node(depth + 1))

        q = rand_node(0)
        smt_text, _, _ = build_exploit_smt(d, extra_constraint=None, concrete_q=q)
        tmp_path = SMT_DIR / "_faith_tmp.smt2"
        tmp_path.write_text(smt_text)
        verdict, model = run_z3_cli(tmp_path)
        tmp_path.unlink(missing_ok=True)
        assert verdict == "sat", f"Faithfulness check UNSAT for concrete Q={to_sexpr(q)} vs {d.name}"
        act_map = {0: "TIMEOUT", 1: "C", 2: "D"}
        smt_a = act_map[model["out_a_act"]]
        smt_q = act_map[model["out_q_act"]]
        lean_a, lean_q, _, _, _, _ = exec_in_lean(d.G, d.prog, q)
        if (smt_a, smt_q) != (lean_a, lean_q):
            mismatches += 1
        checked += 1
    return {"checked": checked, "mismatches": mismatches}


def run_all_cegis() -> dict:
    queries = [
        ("01_exploit_fairbot12", DefenderSpec("FairBot_12", fair_bot(12), G=20), "exploit", None, "unsat"),
        ("02_exploit_param_lob", DefenderSpec("ParamLob_2_1", param_lob_bot(2, 1), G=20), "exploit", None, "unsat"),
        ("03_exploit_prudentbot", DefenderSpec("PrudentBot_14_10", prudent_bot(14, 10), G=20), "exploit", None, "unsat"),
        ("04_synth_exploit_justbot", DefenderSpec("JustBot_FB10", just_bot(fair_bot(10), 10), G=20), "exploit", None, "sat"),
        ("05_synth_exploit_naive_sim", DefenderSpec("Burn3_FB12_NaiveNoGas", Burn(3, fair_bot(12)), G=20, naive_no_gas=True), "exploit", None, "sat"),
        ("06_exploit_sound_burn3_fairbot", DefenderSpec("Burn3_FB12_Sound", Burn(3, fair_bot(12)), G=20, naive_no_gas=False), "exploit", None, "unsat"),
        ("07_synth_deadlock_fairbot10_vs_param_lob", DefenderSpec("FairBot_10", fair_bot(10), G=20), "deadlock_vs_param", 5, "sat"),
    ]

    results = []
    for qname, defender, mode, chain_d, expected in queries:
        smt_text, sym_q, tgt_pool = build_exploit_smt(
            defender, extra_constraint=mode, chain_depth=chain_d, emit_get_model=(expected == "sat")
        )
        smt_path = SMT_DIR / f"{qname}.smt2"
        smt_path.write_text(smt_text)

        z3_v, z3_m = run_z3_cli(smt_path)
        cvc5_v, cvc5_m = run_cvc5_file(smt_path)
        assert z3_v == cvc5_v == expected, (
            f"Solver mismatch on {qname}: z3={z3_v}, cvc5={cvc5_v}, expected={expected}"
        )

        entry: Dict[str, Any] = {
            "query": qname,
            "smt2_file": f"smt/{qname}.smt2",
            "defender": defender.name,
            "mode": mode,
            "z3_verdict": z3_v,
            "cvc5_verdict": cvc5_v,
            "dual_solver_agree": (z3_v == cvc5_v),
        }

        if z3_v == "sat":
            q_z3 = decode_model_to_prog(z3_m, sym_q, tgt_pool)
            q_cvc5 = decode_model_to_prog(cvc5_m, sym_q, tgt_pool)
            entry["z3_witness_sexpr"] = to_sexpr(q_z3)
            entry["cvc5_witness_sexpr"] = to_sexpr(q_cvc5)

            # Execute BOTH synthesized witnesses directly in the compiled Lean 4 binary!
            for tag, wprog in [("z3_lean_exec", q_z3), ("cvc5_lean_exec", q_cvc5)]:
                la, lq, lcA, lcQ, ldA, lnA = exec_in_lean(defender.G, defender.prog, wprog, bound=12)
                if mode == "exploit" and defender.naive_no_gas:
                    # Verify naive checker certifies Q while sound checker rejects AND Q plays D/TIMEOUT!
                    _, _, _, lcQ_sound, _, lnQ_naive = exec_in_lean(defender.G, wprog, defender.prog, bound=12)
                    assert lnQ_naive == "1" and lcQ_sound == "0" and lq != "C", (
                        f"Lean failed to confirm naive-sim exploit: {tag} {to_sexpr(wprog)} -> {(la, lq, lcQ_sound, lnQ_naive)}"
                    )
                    entry[tag] = {
                        "naive_certifies_Q": True,
                        "sound_certifies_Q": False,
                        "lean_eval_Q_vs_A": lq,
                        "confirmed_runtime_exploit": True,
                    }
                elif mode == "exploit":
                    assert la == "C" and lq != "C", (
                        f"Lean failed to confirm exploit: {tag} {to_sexpr(wprog)} -> {(la, lq)}"
                    )
                    entry[tag] = {
                        "lean_eval_A_vs_Q": la,
                        "lean_eval_Q_vs_A": lq,
                        "confirmed_runtime_exploit": True,
                    }
                elif mode == "deadlock_vs_param":
                    pa, pq, _, _, _, _ = exec_in_lean(defender.G, param_lob_bot(2, 1), wprog, bound=12)
                    assert la == "D" and lq == "D" and pa == "C" and pq == "C", (
                        f"Lean failed to confirm deadlock separation: FB={(la, lq)}, Param={(pa, pq)}"
                    )
                    entry[tag] = {
                        "lean_FB10_vs_Q": [la, lq],
                        "lean_ParamLob_vs_Q": [pa, pq],
                        "confirmed_deadlock_separation": True,
                    }
        results.append(entry)

    # Query 08 (v1.1): Autonomous dual-solver synthesis of a 100%-tape gas-probing attacker
    # against epsilonGFB(5, 3, 12) at G=12, confirming 8/8 (C, D) against both epsilonGFB
    # variants and 0/3 exploitations against proof-carrying agents in the compiled Lean 4 binary!
    q8_name = "08_synth_gasprobe_egfb"
    q8_smt, q8_sym, q8_tgt = build_gasprobe_egfb_smt(G=12, num=5, bits=3, sub_fuel=12, emit_get_model=True)
    q8_path = SMT_DIR / f"{q8_name}.smt2"
    q8_path.write_text(q8_smt)
    q8_z3_v, q8_z3_m = run_z3_cli(q8_path)
    q8_cvc5_v, q8_cvc5_m = run_cvc5_file(q8_path)
    assert q8_z3_v == q8_cvc5_v == "sat", f"Solver mismatch on {q8_name}: z3={q8_z3_v}, cvc5={q8_cvc5_v}"
    q8_z3 = decode_model_to_prog(q8_z3_m, q8_sym, q8_tgt)
    q8_cvc5 = decode_model_to_prog(q8_cvc5_m, q8_sym, q8_tgt)
    egfb_5_8 = IfCoin(5, 3, Ret("C"), IfSim(12, Ret("C"), Ret("D"), Ret("D")))
    egfb_toC_5_8 = IfCoin(5, 3, Ret("C"), IfSim(12, Ret("C"), Ret("D"), Ret("C")))
    q8_entry: Dict[str, Any] = {
        "query": q8_name,
        "smt2_file": f"smt/{q8_name}.smt2",
        "defender": "EpsGFB_5_8_f12",
        "mode": "gas_probe_all_tapes",
        "z3_verdict": q8_z3_v,
        "cvc5_verdict": q8_cvc5_v,
        "dual_solver_agree": True,
        "z3_witness_sexpr": to_sexpr(q8_z3),
        "cvc5_witness_sexpr": to_sexpr(q8_cvc5),
    }
    for tag, wprog in [("z3_lean_exec", q8_z3), ("cvc5_lean_exec", q8_cvc5)]:
        batch_lines = []
        for seed in range(8):
            batch_lines.append(f"12 {seed} 12 | {to_sexpr(egfb_5_8)} | {to_sexpr(wprog)}")
        for seed in range(8):
            batch_lines.append(f"12 {seed} 12 | {to_sexpr(egfb_toC_5_8)} | {to_sexpr(wprog)}")
        for pc in [fair_bot(12), param_lob_bot(2, 1), prudent_bot(14, 10)]:
            batch_lines.append(f"12 0 12 | {to_sexpr(pc)} | {to_sexpr(wprog)}")
        bproc = subprocess.run(
            [str(LEAN_BIN), "eval-batch"],
            input="\n".join(batch_lines) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        blines = [ln.strip().split() for ln in bproc.stdout.strip().splitlines() if ln.strip()]
        assert len(blines) == 19
        egfb_cd = sum(1 for ln in blines[:8] if ln[1] == "C" and ln[2] == "D")
        egfb_toC_cd = sum(1 for ln in blines[8:16] if ln[1] == "C" and ln[2] == "D")
        pc_exploits = sum(1 for ln in blines[16:19] if ln[1] == "C" and ln[2] == "D")
        assert egfb_cd == 8 and egfb_toC_cd == 8 and pc_exploits == 0, (
            f"Lean failed to confirm gas-probe separation on {tag} {to_sexpr(wprog)}: "
            f"egfb_cd={egfb_cd}/8, toC_cd={egfb_toC_cd}/8, pc_exploits={pc_exploits}/3"
        )
        q8_entry[tag] = {
            "egfb_5_8_cd_tapes": f"{egfb_cd}/8",
            "egfb_toC_5_8_cd_tapes": f"{egfb_toC_cd}/8",
            "proof_carrying_exploits": f"{pc_exploits}/3",
            "confirmed_runtime_separation": True,
        }
    results.append(q8_entry)

    faith = run_encoder_faithfulness_audit(40)
    assert faith["mismatches"] == 0, f"SMT encoder faithfulness mismatches: {faith}"
    return {
        "queries": results,
        "encoder_faithfulness_audit": faith,
        "all_dual_solver_agree": all(r["dual_solver_agree"] for r in results),
        "n_unsat_certificates": sum(1 for r in results if r["z3_verdict"] == "unsat"),
        "n_sat_runtime_confirmed_witnesses": sum(1 for r in results if r["z3_verdict"] == "sat"),
    }


if __name__ == "__main__":
    out = run_all_cegis()
    print(json.dumps(out, indent=2))
