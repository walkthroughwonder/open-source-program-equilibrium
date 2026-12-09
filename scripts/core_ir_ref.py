"""Independent Python reference implementation of OSPE Core IR (mirroring OSPE/CoreIR.lean)
used for Hypothesis differential fuzzing against the compiled Lean 4 binary and for
decoding/validating Z3 + cvc5 synthesized ASTs.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Optional, Tuple, Union

C_DIAG = 4
C_SIM = 3


@dataclass(frozen=True)
class Ret:
    act: str  # "C" or "D"


@dataclass(frozen=True)
class EqSelf:
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class EqProg:
    target: "Prog"
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class SeqNoop:
    tag: int
    body: "Prog"


@dataclass(frozen=True)
class Burn:
    steps: int
    body: "Prog"


@dataclass(frozen=True)
class IfSim:
    sub_fuel: int
    on_c: "Prog"
    on_d: "Prog"
    on_to: "Prog"


@dataclass(frozen=True)
class IfCoin:
    num: int
    denom_bits: int
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class IfProve:
    bound: int
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class IfProveParam:
    k: int
    alpha: int
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class IfProveAndDef:
    b_c: int
    b_d: int
    t: "Prog"
    f: "Prog"


@dataclass(frozen=True)
class IfProveTarget:
    b: int
    target: "Prog"
    t: "Prog"
    f: "Prog"


Prog = Union[
    Ret, EqSelf, EqProg, SeqNoop, Burn, IfSim, IfCoin,
    IfProve, IfProveParam, IfProveAndDef, IfProveTarget,
]

COOP_BOT = Ret("C")
DEFECT_BOT = Ret("D")
CLIQUE_BOT = EqSelf(Ret("C"), Ret("D"))


def fair_bot(b: int) -> Prog:
    return IfProve(b, Ret("C"), Ret("D"))


def param_lob_bot(k: int, alpha: int) -> Prog:
    return IfProveParam(k, alpha, Ret("C"), Ret("D"))


def prudent_bot(b_c: int, b_d: int) -> Prog:
    return IfProveAndDef(b_c, b_d, Ret("C"), Ret("D"))


def just_bot(ref: Prog, b: int) -> Prog:
    return IfProveTarget(b, ref, Ret("C"), Ret("D"))


def sim_bot(sf: int) -> Prog:
    return IfSim(sf, Ret("C"), Ret("D"), Ret("D"))


def to_sexpr(p: Prog) -> str:
    if isinstance(p, Ret):
        return f"(ret {p.act})"
    if isinstance(p, EqSelf):
        return f"(eqSelf {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, EqProg):
        return f"(eqProg {to_sexpr(p.target)} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, SeqNoop):
        return f"(seqNoop {p.tag} {to_sexpr(p.body)})"
    if isinstance(p, Burn):
        return f"(burn {p.steps} {to_sexpr(p.body)})"
    if isinstance(p, IfSim):
        return f"(ifSim {p.sub_fuel} {to_sexpr(p.on_c)} {to_sexpr(p.on_d)} {to_sexpr(p.on_to)})"
    if isinstance(p, IfCoin):
        return f"(ifCoin {p.num} {p.denom_bits} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, IfProve):
        return f"(ifProve {p.bound} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, IfProveParam):
        return f"(ifProveParam {p.k} {p.alpha} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, IfProveAndDef):
        return f"(ifProveAndDef {p.b_c} {p.b_d} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    if isinstance(p, IfProveTarget):
        return f"(ifProveTarget {p.b} {to_sexpr(p.target)} {to_sexpr(p.t)} {to_sexpr(p.f)})"
    raise TypeError(p)


def ast_size(p: Prog) -> int:
    if isinstance(p, Ret):
        return 1
    if isinstance(p, (SeqNoop, Burn)):
        return 1 + ast_size(p.body)
    if isinstance(p, (EqSelf, IfCoin, IfProve, IfProveParam, IfProveAndDef)):
        return 1 + ast_size(p.t) + ast_size(p.f)
    if isinstance(p, (EqProg, IfProveTarget)):
        return 1 + ast_size(p.target) + ast_size(p.t) + ast_size(p.f)
    if isinstance(p, IfSim):
        return 1 + ast_size(p.on_c) + ast_size(p.on_d) + ast_size(p.on_to)
    raise TypeError(p)


def tape_val(seed: int, offset: int, bits: int) -> int:
    val = 0
    for i in range(bits):
        if ((seed >> (offset + i)) & 1) == 1:
            val += (1 << i)
    return val


def find_direct(match_gas: int, self0: Prog, opp: Prog, cur: Prog, rem_gas: int) -> Optional[Tuple[str, int, int]]:
    if rem_gas == 0:
        return None
    r = rem_gas - 1
    if isinstance(cur, Ret):
        return (cur.act, 1, 1)
    if isinstance(cur, SeqNoop):
        res = find_direct(match_gas, self0, opp, cur.body, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, Burn):
        if cur.steps <= r:
            res = find_direct(match_gas, self0, opp, cur.body, r - cur.steps)
            return None if res is None else (res[0], res[1] + 1, res[2] + cur.steps + 1)
        return None
    if isinstance(cur, EqSelf):
        br = cur.t if opp == self0 else cur.f
        res = find_direct(match_gas, self0, opp, br, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, EqProg):
        br = cur.t if opp == cur.target else cur.f
        res = find_direct(match_gas, self0, opp, br, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, IfCoin):
        r1 = find_direct(match_gas, self0, opp, cur.t, r)
        r2 = find_direct(match_gas, self0, opp, cur.f, r)
        if r1 is not None and r2 is not None and r1[0] == r2[0]:
            return (r1[0], 1 + r1[1] + r2[1], 1 + max(r1[2], r2[2]))
        return None
    if isinstance(cur, IfSim):
        if cur.sub_fuel <= r:
            rs = find_direct(match_gas, opp, self0, opp, cur.sub_fuel)
            if rs is not None:
                br = cur.on_c if rs[0] == "C" else cur.on_d
                r2 = find_direct(match_gas, self0, opp, br, r - cur.sub_fuel)
                if r2 is not None:
                    return (r2[0], 1 + rs[1] + r2[1], cur.sub_fuel + 1 + r2[2])
        return None
    return None


def find_def_body(match_gas: int, self0: Prog, opp: Prog, cur: Prog, rem_gas: int) -> Optional[int]:
    hd = find_direct(match_gas, self0, opp, cur, rem_gas)
    if hd is not None and hd[0] == "D":
        return hd[1]
    if rem_gas == 0:
        return None
    r = rem_gas - 1
    if isinstance(cur, SeqNoop):
        res = find_def_body(match_gas, self0, opp, cur.body, r)
        return None if res is None else res + 1
    if isinstance(cur, Burn):
        if cur.steps <= r:
            res = find_def_body(match_gas, self0, opp, cur.body, r - cur.steps)
            return None if res is None else res + 1
        return None
    if isinstance(cur, EqSelf):
        br = cur.t if opp == self0 else cur.f
        res = find_def_body(match_gas, self0, opp, br, r)
        return None if res is None else res + 1
    if isinstance(cur, EqProg):
        br = cur.t if opp == cur.target else cur.f
        res = find_def_body(match_gas, self0, opp, br, r)
        return None if res is None else res + 1
    if isinstance(cur, (IfProve, IfProveParam, IfProveAndDef)):
        r_opp = find_direct(match_gas, opp, self0, opp, match_gas)
        r_f = find_direct(match_gas, self0, opp, cur.f, r)
        if r_opp is not None and r_opp[0] == "D" and r_f is not None and r_f[0] == "D":
            return 2 + r_opp[1] + r_f[1]
        return None
    return None


def search_def(bound: int, p: Prog, q: Prog, match_gas: int) -> Optional[int]:
    sz = find_def_body(match_gas, p, q, p, match_gas)
    if sz is not None and sz <= bound:
        return sz
    return None


def find_cond_coop_body(match_gas: int, self0: Prog, opp: Prog, cur: Prog, rem_gas: int) -> Optional[Tuple[int, int, int]]:
    if rem_gas == 0:
        return None
    r = rem_gas - 1
    if isinstance(cur, SeqNoop):
        res = find_cond_coop_body(match_gas, self0, opp, cur.body, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, Burn):
        if cur.steps <= r:
            res = find_cond_coop_body(match_gas, self0, opp, cur.body, r - cur.steps)
            return None if res is None else (res[0], res[1] + cur.steps + 1, res[2] + 1)
        return None
    if isinstance(cur, EqSelf):
        br = cur.t if opp == self0 else cur.f
        res = find_cond_coop_body(match_gas, self0, opp, br, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, EqProg):
        br = cur.t if opp == cur.target else cur.f
        res = find_cond_coop_body(match_gas, self0, opp, br, r)
        return None if res is None else (res[0], res[1] + 1, res[2] + 1)
    if isinstance(cur, IfProve):
        rt = find_direct(match_gas, self0, opp, cur.t, r)
        if rt is not None and rt[0] == "C":
            return (cur.bound, rt[2] + 1, rt[1] + 1)
        return None
    if isinstance(cur, IfProveParam):
        eff_b = cur.k + cur.alpha * (ast_size(self0) + ast_size(opp))
        rt = find_direct(match_gas, self0, opp, cur.t, r)
        if rt is not None and rt[0] == "C":
            return (eff_b, rt[2] + 1, rt[1] + 1)
        return None
    if isinstance(cur, IfProveAndDef):
        if search_def(cur.b_d, opp, DEFECT_BOT, match_gas) is not None:
            rt = find_direct(match_gas, self0, opp, cur.t, r)
            if rt is not None and rt[0] == "C":
                return (cur.b_c, rt[2] + 1, rt[1] + 2)
        return None
    return None


def find_cond_coop(p: Prog, q: Prog, match_gas: int) -> Optional[Tuple[int, int, int]]:
    return find_cond_coop_body(match_gas, p, q, p, match_gas)


def find_sim_cond_body(match_gas: int, self0: Prog, opp: Prog, cur: Prog, rem_gas: int) -> Optional[Tuple[int, int]]:
    if rem_gas == 0:
        return None
    r = rem_gas - 1
    if isinstance(cur, SeqNoop):
        res = find_sim_cond_body(match_gas, self0, opp, cur.body, r)
        return None if res is None else (res[0], res[1] + 1)
    if isinstance(cur, Burn):
        if cur.steps <= r:
            res = find_sim_cond_body(match_gas, self0, opp, cur.body, r - cur.steps)
            return None if res is None else (res[0], res[1] + 1)
        return None
    if isinstance(cur, IfCoin):
        rt = find_direct(match_gas, self0, opp, cur.t, r)
        rf = find_sim_cond_body(match_gas, self0, opp, cur.f, r)
        if rt is not None and rt[0] == "C" and rf is not None:
            return (rf[0], 1 + rt[1] + rf[1])
        return None
    if isinstance(cur, IfSim):
        if cur.sub_fuel <= r:
            rc = find_direct(match_gas, self0, opp, cur.on_c, r - cur.sub_fuel)
            if rc is not None and rc[0] == "C":
                return (cur.sub_fuel, 1 + rc[1])
        return None
    return None


def find_sim_cond(p: Prog, q: Prog, match_gas: int) -> Optional[Tuple[int, int]]:
    return find_sim_cond_body(match_gas, p, q, p, match_gas)


def search_coop(bound: int, p: Prog, q: Prog, match_gas: int) -> Optional[Tuple[str, int]]:
    hd = find_direct(match_gas, p, q, p, match_gas)
    if hd is not None and hd[0] == "C":
        return ("direct", hd[1]) if hd[1] <= bound else None
    cp = find_cond_coop(p, q, match_gas)
    cq = find_cond_coop(q, p, match_gas)
    if cp is not None and cq is not None:
        bP, stP, sP = cp
        bQ, stQ, sQ = cq
        L = C_DIAG + sP + sQ
        if L <= bound and L <= bP and L <= bQ and stP <= match_gas and stQ <= match_gas:
            return ("lobMutual", L)
        return None
    sp = find_sim_cond(p, q, match_gas)
    if sp is not None and cq is not None:
        sf, sP = sp
        bQ, stQ, sQ = cq
        L = C_SIM + sP + sQ
        if L <= bound and L <= bQ and stQ <= sf and stQ <= match_gas:
            return ("lobSim", L)
        return None
    return None


def search_coop_naive_no_gas_check(bound: int, p: Prog, q: Prog, match_gas: int) -> Optional[Tuple[str, int]]:
    sp = find_sim_cond(p, q, match_gas)
    cq = find_cond_coop(q, p, match_gas)
    if sp is not None and cq is not None:
        _, sP = sp
        bQ, _, sQ = cq
        L = C_SIM + sP + sQ
        if L <= bound and L <= bQ:
            return ("lobSim", L)
        return None
    return search_coop(bound, p, q, match_gas)


def eval_body(match_gas: int, self0: Prog, opp: Prog, cur: Prog, rem_gas: int, seed: int, offset: int) -> Optional[str]:
    if rem_gas == 0:
        return None
    r = rem_gas - 1
    if isinstance(cur, Ret):
        return cur.act
    if isinstance(cur, SeqNoop):
        return eval_body(match_gas, self0, opp, cur.body, r, seed, offset)
    if isinstance(cur, Burn):
        if cur.steps <= r:
            return eval_body(match_gas, self0, opp, cur.body, r - cur.steps, seed, offset)
        return None
    if isinstance(cur, EqSelf):
        br = cur.t if opp == self0 else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    if isinstance(cur, EqProg):
        br = cur.t if opp == cur.target else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    if isinstance(cur, IfCoin):
        v = tape_val(seed, offset, cur.denom_bits)
        br = cur.t if v < cur.num else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset + cur.denom_bits)
    if isinstance(cur, IfSim):
        if r == 0:
            return None
        sf = min(cur.sub_fuel, r - 1)
        sim_res = eval_body(match_gas, opp, self0, opp, sf, seed, offset)
        if sim_res == "C":
            br = cur.on_c
        elif sim_res == "D":
            br = cur.on_d
        else:
            br = cur.on_to
        return eval_body(match_gas, self0, opp, br, r - sf, seed, offset)
    if isinstance(cur, IfProve):
        br = cur.t if search_coop(cur.bound, opp, self0, match_gas) is not None else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    if isinstance(cur, IfProveParam):
        eff_b = cur.k + cur.alpha * (ast_size(self0) + ast_size(opp))
        br = cur.t if search_coop(eff_b, opp, self0, match_gas) is not None else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    if isinstance(cur, IfProveAndDef):
        ok = (
            search_coop(cur.b_c, opp, self0, match_gas) is not None
            and search_def(cur.b_d, opp, DEFECT_BOT, match_gas) is not None
        )
        br = cur.t if ok else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    if isinstance(cur, IfProveTarget):
        br = cur.t if search_coop(cur.b, opp, cur.target, match_gas) is not None else cur.f
        return eval_body(match_gas, self0, opp, br, r, seed, offset)
    raise TypeError(cur)


def eval_prog(match_gas: int, p: Prog, q: Prog, seed: int = 0) -> str:
    res = eval_body(match_gas, p, q, p, match_gas, seed, 0)
    return "TIMEOUT" if res is None else res
