# Non-Bipartite Strongly Common Graphs Beyond Odd Cycles (Behague, Morrison, and Noel Question 8.2)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2307.03788](https://arxiv.org/abs/2307.03788)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Complete, sorry-free Lean 4 / Mathlib formalization resolving Question 8.2 of Behague, Morrison, and Noel ("Off-Diagonal Commonality of Graphs via Entropy", SIAM J. Discrete Math. 38(3), 2024, 2335–2360; arXiv:2307.03788) affirmatively: the disjoint union C_4 ⊔ C_9 (and more generally C_4 ⊔ C_m for odd m >= 9) is a non-bipartite graph with no isolated vertices, not isomorphic to an odd cycle, that is strongly common over uniform step graphons.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 7 Lean modules (1,251 lines total), including the 127-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (127 lines, SHA-256 `2b6aa71bea9737bb…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `BehagueMorrisonNoel230703788.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `BehagueMorrisonNoel230703788.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Scope:** Complete, sorry-free Lean 4 proof over Mathlib alone (axioms propext, Classical.choice, Quot.sound) settling BehagueMorrisonNoel230703788.main_target with answer = true via C_4 ⊔ C_9.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=7 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `2b6aa71bea9737bb…`, `Defs.lean` `d85ae1775f67b3a3…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_strongly_common.py`](scripts/verify_strongly_common.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install numpy scipy sympy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install numpy scipy sympy`.

```bash
git clone https://github.com/linh-math-proofs/behague-morrison-noel-strongly-common
cd behague-morrison-noel-strongly-common
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms BehagueMorrisonNoel230703788.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install numpy scipy sympy
python3 scripts/verify_strongly_common.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Analytic.lean`](Analytic.lean), [`Common.lean`](Common.lean), [`CycleTrace.lean`](CycleTrace.lean), [`Witness.lean`](Witness.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_strongly_common.py`](scripts/verify_strongly_common.py) | Independent standalone verification script(s) |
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
@misc{le_2026_behague_morrison_noel_strongly_common,
  author       = {Linh V. H. Le},
  title        = {Non-Bipartite Strongly Common Graphs Beyond Odd Cycles (Behague, Morrison, and Noel Question 8.2)},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/behague-morrison-noel-strongly-common}
}
```
