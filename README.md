# OSPE: Kernel-Verified Proof-Carrying Open-Source Program Equilibrium

[![Zero-Trust OSPE Verification](https://github.com/walkthroughwonder/open-source-program-equilibrium/actions/workflows/verify.yml/badge.svg)](https://github.com/walkthroughwonder/open-source-program-equilibrium/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Edwin Rosero  
**Repository:** https://github.com/walkthroughwonder/open-source-program-equilibrium

A standalone, zero-trust formalization of bounded open-source program equilibrium in **Lean 4.36.0** with **dual-solver (`Z3` + `cvc5`) SMT-LIB 2.6 CEGIS synthesis** and **deterministic Hypothesis differential fuzzing**.

- **Paper:** [`paper/ospe_paper.pdf`](paper/ospe_paper.pdf) ([`paper/ospe_paper.tex`](paper/ospe_paper.tex))
- **Technical Summary:** [`REPORT.md`](REPORT.md)
- **Citation Metadata:** [`CITATION.cff`](CITATION.cff)
- **Clean-Room Verification Entrypoint:** `./verify_all.sh` → regenerates [`verified_results.json`](verified_results.json)

## Quickstart (Clean-Room Reproduction)

### Prerequisites
- Lean 4 toolchain matching [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.36.0`, installed via `elan`)
- Standalone `z3` CLI on `PATH`
- Python 3.10+ with `pip install -r requirements.txt` (`cvc5`, `z3-solver`, `hypothesis`)
- Optional (only to recompile the paper PDF): `tectonic`

### Run All Verification Gates
```bash
./verify_all.sh
```
This executes five zero-trust gates end-to-end from a clean build (`lake clean && lake build`):
1. **Lean 4 Kernel Axiom Audit (`OSPE/AxiomAudit.lean`):** Verifies all **72** theorems (`16` `GLModal` + `21` `Soundness` + `23` `Oesterheld` + `12` `GasProbe`) depend strictly on `{propext, Quot.sound, Classical.choice}` (`0 sorryAx`, `0` custom axioms; all **33** `OSPE/Soundness.lean` + `OSPE/GasProbe.lean` theorems are strictly constructive using only `{propext, Quot.sound}`).
2. **Canonical Matrices, Proof-Carrying Witnesses & Phase Boundaries (`ospe summary`):** Verifies the Barasz et al. (2014) $6\times 6$ $\mathbf{GL}$ matrix, Core IR interaction matrix, concrete serialized `ProofTerm` / `DefProof` S-expression witnesses + forged-proof rejections (`simBot 2`), Critch proof-length/padding sweeps, simulation gas cliffs, exact symmetric 2-player $(E, E)$ Oesterheld enumerations ($d=2$ at $G=6$ and $d=3$ at $G=9$ over all `512` bitstrings), timeout-fallback dichotomy (`CoopBot` & `delayDefect`), Axelrod $(3,5,1,0)$ counterexample, Universal Gas-Probing Separation (`universalGasProbeBot` vs. `ε-GFB` / proof-carrying agents), and `N=3` scaling witness.
3. **Dual-Solver SMT-LIB 2.6 CEGIS (`scripts/cegis_smt.py`):** Solves all 8 standalone `QF_LIA` queries (`smt/01_*.smt2`–`08_*.smt2`, including autonomous gas-probing synthesis against `ε-GFB`) with **both `z3` CLI and `cvc5`**, executes every `SAT` witness directly in the compiled Lean 4 binary, and runs a 40-AST SMT encoder faithfulness audit (`0` mismatches).
4. **Hypothesis Differential Fuzzing (`scripts/diff_fuzz.py`):** Executes 1,200 deterministic randomized Core IR pairs (`20,375` AST nodes across all 11 constructors) through both the compiled Lean 4 binary and the independent Python reference semantics (`0` mismatches, `0` runtime soundness violations).
5. **Paper Parity Audit:** Verifies 1-to-1 correspondence between `verified_results.json` and `paper/ospe_paper.tex` (all 50 cited Lean theorem names, all emitted `ProofTerm` / `DefProof` S-expressions, CEGIS witnesses including Q8 gas-probing attackers, corrected Oesterheld citations, and exact symmetric 2-player metrics).

## Repository Layout

```text
open_source_pe/
├── verify_all.sh                     # Single clean-room zero-trust verification entrypoint
├── verified_results.json             # Machine-generated verified output bundle
├── REPORT.md                         # Concise verification report & tables
├── CITATION.cff                      # Machine-readable citation metadata (CFF 1.2.0)
├── LICENSE                           # MIT License
├── requirements.txt                  # Python verification dependencies (cvc5, z3-solver, hypothesis)
├── paper/
│   ├── ospe_paper.tex                # 6-page pure-ASCII LaTeX monograph (arXiv-ready)
│   └── ospe_paper.pdf                # Compiled monograph PDF (Tectonic)
├── lean/
│   ├── lean-toolchain                # leanprover/lean4:v4.36.0
│   ├── Main.lean                     # CLI binary (`ospe summary`, `ospe eval-batch`)
│   └── OSPE/
│       ├── GLModal.lean              # General GLFrame Kripke semantics & Barasz (2014) matrix (16 thms)
│       ├── CoreIR.lean               # 11-constructor Core IR, ProofTerm ASTs, verifyProof/Def
│       ├── Soundness.lean            # Constructive soundness, completeness, unexploitability (21 thms)
│       ├── Oesterheld.lean           # Timeout dichotomy, randomized deviations, zero-plateau, DB-resist, eta-Nash (23 thms)
│       ├── GasProbe.lean             # Universal gas-probing separation & N-player scaling (12 constructive thms)
│       └── AxiomAudit.lean           # `#print axioms` audit across all 72 theorems
├── smt/                              # 8 standalone QF_LIA SMT-LIB 2.6 CEGIS certificates
├── scripts/
│   ├── verify_all.py                 # 5-gate verification driver + paper-parity check
│   ├── cegis_smt.py                  # Full-grammar SMT-LIB 2.6 encoder + Z3/cvc5 runner
│   ├── core_ir_ref.py                # Independent Python reference semantics
│   └── diff_fuzz.py                  # Deterministic 1,200-pair Hypothesis fuzzer
└── .github/workflows/verify.yml      # GitHub Actions CI running `./verify_all.sh`
```

> **Primary Literature Attribution:** Primary source papers by Barasz et al. (2014, arXiv:1401.5577), Critch (2019, *JSL* 84(4), arXiv:1602.04184), and Oesterheld (2019, *Theory and Decision* 86(1); 2022, arXiv:2211.05057) are cited directly in `paper/ospe_paper.tex` and are not redistributed in this repository.

## Citation

If you use this Lean 4 formalization, SMT-LIB 2.6 benchmarks, or paper, please cite [`CITATION.cff`](CITATION.cff) or use:

```bibtex
@misc{rosero2026ospe,
  author       = {Rosero, Edwin},
  title        = {Kernel-Verified Proof-Carrying Open-Source Program Equilibrium Under Finite Compute and Proof Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/walkthroughwonder/open-source-program-equilibrium}},
  note         = {Version 1.0.0; Lean 4.36.0 formalization, SMT-LIB 2.6 CEGIS suite, and reproducible artifact}
}
```

## Release Artifacts

Tagged releases on [GitHub Releases](https://github.com/walkthroughwonder/open-source-program-equilibrium/releases) include:
- `paper/ospe_paper.pdf` — compiled 6-page monograph
- `ospe-arxiv-submission.tar.gz` — standalone pure-ASCII LaTeX source bundle for arXiv
- `open-source-program-equilibrium-v1.0.0.tar.gz` — clean reproducible source archive (Zenodo / ITP-POPL artifact)
- `SHA256SUMS.txt` — cryptographic checksums for all release files

## License

Released under the [MIT License](LICENSE).
