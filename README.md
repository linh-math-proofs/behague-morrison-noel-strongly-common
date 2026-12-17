# Non-Bipartite Strongly Common Graphs Beyond Odd Cycles

[![Palomar Verified (PALOMAR-2026-12-05-000002)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-05-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24813720](https://doi.org/10.5281/zenodo.24813720)  
**Source Problem:** [arXiv:2307.03788](https://arxiv.org/abs/2307.03788)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24813720)

Behague, Morrison, and Noel (SIAM J. Discrete Math. 38(3), 2024, Question 8.2) asked whether there exists a non-bipartite strongly common graph not isomorphic to an odd cycle. We answer this question affirmatively by characterizing all strongly common disjoint unions of an even cycle and an odd cycle: for every integer k >= 2 and every odd integer m >= 3, the graph C_{2k} ⊔ C_m is strongly common if and only if 2k < m. Together with Sidorenko's inequality for even cycles and Versteegen's odd-girth theorem, this classifies all strongly common disjoint unions of two cycles, yielding C_4 ⊔ C_5 as the minimal two-cycle witness beyond single odd cycles. We also record a short spectral-interpolation proof of the Kim-Lee odd-cycle inequality used in the argument.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 7 Lean modules (1,251 lines total), including the 127-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (127 lines, SHA-256 `2b6aa71bea9737bb…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `BehagueMorrisonNoel230703788.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `BehagueMorrisonNoel230703788.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `BehagueMorrisonNoel230703788.StepGraphon` | Uniform N-step graphon: symmetric matrix W in [0, 1]^{N x N} (diagonal entries allowed) |
| `BehagueMorrisonNoel230703788.StepGraphon.compl` | Complementary step graphon 1 - W |
| `BehagueMorrisonNoel230703788.homDensity` | Homomorphism density t(H, W) = N^{-v(H)} sum_{f : V(H) -> [N]} prod_{uv in E(H)} W(f(u), f(v)) |
| `BehagueMorrisonNoel230703788.StronglyCommon` | Strongly common graph (Definition 1.3 of Behague-Morrison-Noel): e(H) > 0 and t(H, W) + t(H, 1-W) >= t(K_2, W)^{e(H)} + t(K_2, 1-W)^{e(H)} |
| `BehagueMorrisonNoel230703788.Question82` | Question 8.2 of Behague-Morrison-Noel: existence of a non-bipartite strongly common graph without isolated vertices that is not an odd cycle |
| `BehagueMorrisonNoel230703788.nmat` | Normalized symmetric matrix A = (1/N) W (and B = nmat W.compl = J - A) |
| `BehagueMorrisonNoel230703788.edens` | Edge density p = t(K_2, W) = N^{-2} sum_{i,j} W_{ij} = u^T A u |
| `BehagueMorrisonNoel230703788.odd_cycle_ineq` | Lemma 2 (Kim-Lee odd-cycle inequality) instantiated at m = 9: tr(A^9) + tr((J - A)^9) >= p^9 + (1 - p)^9 |
| `BehagueMorrisonNoel230703788.spec_bounds` | Static specialization (mu >= -1/2) of Lemma 3 at k = 2, m = 9: tr(B^4) >= q^4, tr(B^9) + tr(B^4)/32 >= q^9 + q^4/32, and tr(B^9) + tr(B^2)/128 >= q^9 + q^2/128 |
| `BehagueMorrisonNoel230703788.main_ineq` | Theorem 1 in matrix form for k = 2, m = 9: tr(A^4) tr(A^9) + tr(B^4) tr(B^9) >= p^{13} + q^{13} |
| `BehagueMorrisonNoel230703788.witness` | Explicit witness graph H = C_4 ⊔ C_9 on Fin 13 (k = 2, m = 9 instance of Theorem 1) |
| `BehagueMorrisonNoel230703788.answer` | Boolean witness true (affirmative answer to Question 8.2) |
| `BehagueMorrisonNoel230703788.main_target` | Affirmative resolution of Question 8.2 (Question82) |

**Scope:** Proves Question82 (with answer := true): there exists a finite simple graph H on Fin n with no isolated vertices that is non-bipartite, not isomorphic to any odd cycle C_{2m+3}, and strongly common over all uniform N-step graphons StepGraphon N (N >= 1), realized by the explicit 13-vertex, 13-edge witness C_4 ⊔ C_9. Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The affirmative resolution of Question 8.2 (Question82, with answer := true) over uniform step graphons is formally verified in Lean using only standard axioms via the explicit 13-vertex witness C_4 ⊔ C_9 (Defs.lean, Common.lean, CycleTrace.lean, Witness.lean, Analytic.lean, Solution.lean), covering the cycle-trace and disjoint-union density identities, the m = 9 Kim-Lee odd-cycle inequality via trace differentiation and Cauchy-Schwarz, the static eigenvalue bound mu >= -1/2, the spectral deficit bounds, the scalar polynomial closure, and all graph side conditions (no isolated vertices, non-bipartiteness, non-isomorphism to any odd cycle). The L^1-density / Counting Lemma equivalence between uniform step graphons and measurable graphons, the generalized dynamic Weyl-coupling proof of sufficiency for all 2k < m (including the minimal two-cycle witness C_4 ⊔ C_5), and the 2-step counterexample proving necessity for 3 <= m < 2k are proved analytically in prose in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-05-000002`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=7 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `2b6aa71bea9737bb…`, `Defs.lean` `d85ae1775f67b3a3…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py), [`scripts/verify_strongly_common.py`](scripts/verify_strongly_common.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install numpy scipy sympy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install numpy scipy sympy`.

```bash
git clone https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82
cd behague-morrison-noel-2307-03788-q82
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms BehagueMorrisonNoel230703788.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install numpy scipy sympy
python3 scripts/verify_alt.py
python3 scripts/verify_strongly_common.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Analytic.lean`](Analytic.lean), [`Common.lean`](Common.lean), [`CycleTrace.lean`](CycleTrace.lean), [`Witness.lean`](Witness.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py), [`scripts/verify_strongly_common.py`](scripts/verify_strongly_common.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_behague_morrison_noel_2307_03788_q82,
  author       = {Linh V. H. Le},
  title        = {Non-Bipartite Strongly Common Graphs Beyond Odd Cycles},
  year         = {2026},
  doi          = {10.5281/zenodo.24813720},
  url          = {https://doi.org/10.5281/zenodo.24813720}
}
```
