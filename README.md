# Non-Bipartite Strongly Common Graphs Beyond Odd Cycles: An Answer to a Question of Behague, Morrison, and Noel

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We answer Question 8.2 of Behague, Morrison, and Noel (*SIAM J. Discrete Math.* 38(3), 2024, 2335–2360; `arXiv:2307.03788`) affirmatively by proving that the disjoint union $C_4 \sqcup C_m$ is *strongly common* for every odd integer $m \ge 9$ — that is, $t(C_4 \sqcup C_m, W) + t(C_4 \sqcup C_m, 1 - W) \ge p^{m+4} + (1 - p)^{m+4}$ for every graphon $W$ of density $p = t(K_2, W)$, providing the first non-bipartite strongly common graphs without isolated vertices beyond single odd cycles (along with a 3-line trace-derivative Jensen proof of the Kim–Lee odd-cycle inequality).

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
lake env leanchecker
python3 scripts/verify_strongly_common.py
```

All Lean modules compile with zero `sorry`s outside the challenge statement placeholder in `Challenge.lean` and depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
