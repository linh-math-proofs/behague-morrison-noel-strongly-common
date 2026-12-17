# Non-Bipartite Strongly Common Graphs Beyond Odd Cycles

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/behague-morrison-noel-2307-03788-q82>
- **Source problem:** arXiv:2307.03788
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24813720>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-05-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Behague, Morrison, and Noel (*SIAM J.\ Discrete Math.*\ **38**(3), 2024, Question~8.2) asked whether there exists a non-bipartite strongly common graph not isomorphic to an odd cycle. We answer this question affirmatively by characterizing all strongly common disjoint unions of an even cycle and an odd cycle: for every integer $k \ge 2$ and every odd integer $m \ge 3$, the graph $C_{2k} \sqcup C_m$ is strongly common if and only if $2k < m$. Together with Sidorenko's inequality for even cycles and Versteegen's odd-girth theorem, this classifies all strongly common disjoint unions of two cycles, yielding $C_4 \sqcup C_5$ as the minimal two-cycle witness beyond single odd cycles. We also record a short spectral-interpolation proof of the Kim--Lee odd-cycle inequality used in the argument.

## Introduction and Main Result

Recall from Behague, Morrison, and Noel~\cite[Definition~1.3]{BMN24} that a non-empty finite simple graph $H$ with $e(H) = |E(H)| \ge 1$ edges is *strongly common* if
\[
  t(H, W) + t(H, 1 - W) \;\ge\; t(K_2, W)^{e(H)} + t(K_2, 1 - W)^{e(H)}
\]
for every graphon $W \colon [0, 1]^2 \to [0, 1]$, where $t(F, W) = \int_{[0, 1]^{V(F)}} \prod_{uv \in E(F)} W(x_u, x_v) \prod_{v \in V(F)} dx_v$ is the homomorphism density. Since isolated vertices affect neither $t(H, W)$, $e(H)$, nor bipartiteness, all graphs below are assumed to have no isolated vertices. In~\cite[Section~8, Question~8.2]{BMN24}, Behague, Morrison, and Noel asked:
\begin{quote}
*Does there exist a non-bipartite strongly common graph $H$ such that $H$ is not isomorphic to an odd cycle?*
\end{quote}

On the bipartite side, every Sidorenko graph is strongly common. On the non-bipartite side, Kim and Lee~\cite[Theorem~1.1]{KL24} proved that all odd cycles are strongly common, extending Goodman's triangle theorem~\cite{Goodman59} and the $5$-cycle theorem of Behague, Morrison, and Noel~\cite[Theorem~1.4]{BMN24}. Conversely, Chen and Ma~\cite[Theorem~1]{CM24} proved that no graph properly containing $K_3$ is strongly common, and Versteegen~\cite[Corollary~1.2]{Ver23} showed that every strongly common graph of odd girth is an odd cycle; see also Lee and Noel~\cite{LN26}, who noted that no non-bipartite examples beyond odd cycles were known. Any new non-bipartite strongly common graph must therefore have even girth.

Because homomorphism densities factor across connected components and cycle densities are spectral power sums of the graphon operator, the natural spectral family of even-girth non-bipartite candidates consists of disjoint unions $C_{2k} \sqcup C_m$ of an even cycle and an odd cycle. Our main result gives a complete characterization of this family.

**Theorem.** 
Let $k \ge 2$ be an integer and let $m \ge 3$ be an odd integer. The disjoint union $C_{2k} \sqcup C_m$ is strongly common if and only if $2k < m$.

Combined with the fact that even cycles are Sidorenko (so $C_{2k} \sqcup C_{2\ell}$ is Sidorenko and hence strongly common for all $k, \ell \ge 2$) and Versteegen's odd-girth theorem~\cite[Corollary~1.2]{Ver23} (so $C_{m_1} \sqcup C_{m_2}$ has odd girth $\min(m_1, m_2)$ and is never strongly common for odd $m_1, m_2 \ge 3$), Theorem~(thm:main) classifies all strongly common disjoint unions of two cycles. In particular, taking $k = 2$ and $m = 5$ produces the minimal witness $C_4 \sqcup C_5$ in this family ($9$ vertices, $9$ edges), which is $2$-regular (no isolated vertices), non-bipartite (contains $C_5$), disconnected (not isomorphic to any odd cycle), and strongly common, answering~\cite[Question~8.2]{BMN24} in the affirmative.

## Matrix Formulation and Coupled Spectral Lemmas

By the $L^1$-density of uniform step graphons and the $L^1$ Counting Lemma $|t(H, U) - t(H, V)| \le e(H)\|U - V\|_{L^1}$ (see~\cite[Chapter~10]{Lov12} and~\cite[Lemma~4.2]{BMN24}), a non-strict polynomial inequality in homomorphism densities of $W$ and $1 - W$ holds for all graphons if and only if it holds for all uniform $N$-step graphons ($N \ge 1$). Fix $N \ge 1$ and a symmetric matrix $W \in [0, 1]^{N \times N}$ (diagonal entries allowed), and put
\[
  A = \frac{1}{N} W, \qquad
  u = N^{-1/2}(1, \dots, 1)^{\mathsf T}, \qquad
  J = u u^{\mathsf T} = \frac{1}{N}\mathbf{1}\mathbf{1}^{\mathsf T}, \qquad
  B = J - A = \frac{1}{N}(\mathbf{1}\mathbf{1}^{\mathsf T} - W).
\]
Then $u \in \mathbb{R}^N$ is a unit vector, $A$ and $B$ are real symmetric $N \times N$ matrices with entries in $[0, \frac{1}{N}]$, and the edge densities are
\[
  p = t(K_2, W) = N^{-2}\sum_{i, j = 1}^N W_{ij} = u^{\mathsf T} A u \in [0, 1], \qquad
  q = t(K_2, 1 - W) = 1 - p = u^{\mathsf T} B u \in [0, 1].
\]
Set $a_r = \operatorname{tr}(A^r)$ and $b_r = \operatorname{tr}(B^r)$ for integers $r \ge 1$. Since $A$ and $B$ have non-negative entries, $a_r \ge 0$ and $b_r \ge 0$; in addition, $0 \le 1 - W_{ij} \le 1$ gives $(1 - W_{ij})^2 \le 1 - W_{ij}$ and so
\[
  b_2 = \operatorname{tr}(B^2) = N^{-2}\sum_{i, j = 1}^N (1 - W_{ij})^2 \le N^{-2}\sum_{i, j = 1}^N (1 - W_{ij}) = q.
\]
For every cycle $C_r$ ($r \ge 3$), summing over all maps $V(C_r) \to \{1, \dots, N\}$ yields $t(C_r, W) = a_r$ and $t(C_r, 1 - W) = b_r$. Since homomorphism densities factor over disjoint unions and $e(C_{2k} \sqcup C_m) = 2k + m$, strong commonality of $C_{2k} \sqcup C_m$ is equivalent to $a_{2k} a_m + b_{2k} b_m \ge p^{2k+m} + q^{2k+m}$ for all $N \ge 1$ and $W \in [0, 1]^{N \times N}$.

Our first ingredient is the odd-cycle inequality of Kim and Lee~\cite[Theorem~1.1]{KL24} (quoted as~\cite[Theorem~2.8]{BMN24}). Differentiating along the linear interpolation $t J - A$ replaces the Schur-convexity proof of~\cite{KL24} with a direct one-variable integral.

**Lemma (Kim--Lee odd-cycle inequality~\cite{KL24}).** 
Let $m \ge 3$ be an odd integer. For every real symmetric $N \times N$ matrix $A$ and unit vector $u \in \mathbb{R}^N$, with $J = u u^{\mathsf T}$, $B = J - A$, $p = u^{\mathsf T} A u$, and $q = 1 - p$,
\[
  \operatorname{tr}(A^m) + \operatorname{tr}(B^m) \;\ge\; p^m + q^m.
\]

**Proof.** 
For $t \in [0, 1]$, set $M_t = t J - A$ and $g(t) = \operatorname{tr}(M_t^m)$. Because $m$ is odd, $g(0) = \operatorname{tr}((-A)^m) = -\operatorname{tr}(A^m)$ and $g(1) = \operatorname{tr}(B^m)$. Differentiating and applying cyclicity of the trace with $J = u u^{\mathsf T}$ gives
\[
  g'(t) = \sum_{i = 0}^{m - 1} \operatorname{tr}\bigl(M_t^i J M_t^{m - 1 - i}\bigr)
  = m \operatorname{tr}\bigl(J M_t^{m - 1}\bigr)
  = m\, u^{\mathsf T} M_t^{m - 1} u.
\]
Let $M_t = \sum_{j = 1}^N \theta_j v_j v_j^{\mathsf T}$ be an orthonormal spectral decomposition. The weights $w_j = (u^{\mathsf T} v_j)^2 \ge 0$ sum to $\|u\|_2^2 = 1$, and $x \mapsto x^{m - 1}$ is convex because $m - 1$ is even; hence Jensen's inequality gives
\[
  u^{\mathsf T} M_t^{m - 1} u = \sum_{j = 1}^N w_j \theta_j^{m - 1}
  \ge \left(\sum_{j = 1}^N w_j \theta_j\right)^{m - 1}
  = \bigl(u^{\mathsf T} M_t u\bigr)^{m - 1}
  = (t - p)^{m - 1}.
\]
Integrating over $[0, 1]$ yields $\operatorname{tr}(B^m) + \operatorname{tr}(A^m) = g(1) - g(0) = \int_0^1 g'(t)\,dt \ge \int_0^1 m(t - p)^{m - 1}\,dt = (1 - p)^m - (-p)^m = q^m + p^m$.

The crux of Theorem~(thm:main) is how an even cycle compensates for an odd-cycle deficit in the denser colour. Because $A + B = u u^{\mathsf T} \succeq 0$, every negative eigenvalue of $B$ is bounded in magnitude not merely by a static constant, but dynamically by the largest eigenvalue $\lambda = \lambda_{\max}(A)$ of $A$, which simultaneously controls $a_{2k} \ge \lambda^{2k}$.

**Lemma (Weyl coupling and odd-cycle deficit bounds).** 
For the step-graphon matrices $A, B$ associated with $W \in [0, 1]^{N \times N}$ above, let $\lambda = \lambda_{\max}(A)$ be the largest eigenvalue of $A$. Then $\lambda \ge p \ge 0$, every eigenvalue $\mu$ of $B$ satisfies $\mu \ge -\lambda$, and for every integer $k \ge 2$ and odd integer $m > 2k$,
\begin{align}
  a_{2k} &\ge \lambda^{2k} \ge p^{2k}, & b_{2k} &\ge q^{2k},  \\
  q^m - b_m &\le \lambda^{m - 2k}\bigl(b_{2k} - q^{2k}\bigr), & b_m &\ge q^m - \lambda^{m - 2} p q. 
\end{align}

**Proof.** 
Since $\|u\|_2 = 1$, Rayleigh's variational principle gives $\lambda = \max_{\|f\|_2 = 1} f^{\mathsf T} A f \ge u^{\mathsf T} A u = p \ge 0$. Because $2k$ is even, $a_{2k}$ is the sum of the $2k$-th powers of the eigenvalues of $A$, so $a_{2k} \ge \lambda^{2k} \ge p^{2k}$. For any unit eigenvector $v$ of $B$ with $B v = \mu v$, the identity $B = u u^{\mathsf T} - A$ gives
\[
  \mu = v^{\mathsf T} B v = (u^{\mathsf T} v)^2 - v^{\mathsf T} A v \ge -v^{\mathsf T} A v \ge -\lambda.
\]
Let $B = \sum_{j = 1}^N \mu_j v_j v_j^{\mathsf T}$ be an orthonormal spectral decomposition. Since $\sum_{j = 1}^N (u^{\mathsf T} v_j)^2 = 1$ and $\sum_{j = 1}^N (u^{\mathsf T} v_j)^2 \mu_j = u^{\mathsf T} B u = q$, some index $j^*$ satisfies $\mu_{j^*} \ge q \ge 0$; thus $b_{2k} = \sum_{j = 1}^N \mu_j^{2k} \ge \mu_{j^*}^{2k} \ge q^{2k}$, establishing~(eq:S).

Fix an even integer $r \in \{2, 2k\}$ and set $\phi_r(x) = x^m + \lambda^{m - r} x^r = x^r(x^{m - r} + \lambda^{m - r})$. Because $m - r \ge 1$ is odd and $r$ is even, every $x \ge -\lambda$ satisfies $x^{m - r} \ge (-\lambda)^{m - r} = -\lambda^{m - r}$ and $x^r \ge 0$, so $\phi_r(x) \ge 0$ on $[-\lambda, \infty)$. Since $\lambda \ge 0$, $\phi_r$ is also non-decreasing on $[0, \infty)$. Dropping the non-negative terms $j \ne j^*$ yields
\[
  b_m + \lambda^{m - r} b_r = \sum_{j = 1}^N \phi_r(\mu_j) \ge \phi_r(\mu_{j^*}) \ge \phi_r(q) = q^m + \lambda^{m - r} q^r.
\]
Taking $r = 2k$ gives the first inequality in~(eq:D). Taking $r = 2$ and using $b_2 \le q$ (so $b_2 - q^2 \le q(1 - q) = pq$, multiplied by $\lambda^{m - 2} \ge 0$) gives $b_m \ge q^m - \lambda^{m - 2}(b_2 - q^2) \ge q^m - \lambda^{m - 2} p q$.

## Proof of Theorem~(thm:main
)

**Proof (Proof of Theorem~(thm:main)).** 
Let $k \ge 2$ be an integer and let $m \ge 3$ be an odd integer.

First suppose $2k < m$, and fix $N \ge 1$ and a symmetric matrix $W \in [0, 1]^{N \times N}$. If $a_m \ge p^m$ and $b_m \ge q^m$, then~(eq:S) immediately gives $a_{2k} a_m + b_{2k} b_m \ge p^{2k+m} + q^{2k+m}$. Otherwise, by Lemma~(lem:oddcycle), $a_m \ge p^m$ and $b_m \ge q^m$ cannot both fail; by the symmetry $W \leftrightarrow 1 - W$ (which exchanges $(A, p, a_r)$ and $(B, q, b_r)$), we may assume $b_m < q^m$. Let $\lambda = \lambda_{\max}(A)$, $\varepsilon = q^m - b_m > 0$, and $\beta = b_{2k} - q^{2k} \ge 0$. Since $0 < \varepsilon \le \lambda^{m - 2k}\beta$ by~(eq:D) and $m - 2k \ge 1$, we have $\lambda > 0$. By Lemma~(lem:oddcycle), $a_m \ge p^m + \varepsilon > 0$. Combining this with $a_{2k} \ge \lambda^{2k} \ge p^{2k}$ from~(eq:S) and $b_m = q^m - \varepsilon$ gives
\begin{equation}
  a_{2k} a_m + b_{2k} b_m
  \ge \lambda^{2k}(p^m + \varepsilon) + (q^{2k} + \beta)(q^m - \varepsilon)
  \ge p^{2k+m} + q^{2k+m} + \varepsilon\bigl(\lambda^{2k} - q^{2k}\bigr) + \beta b_m.
\end{equation}
If $\lambda \ge q$, then $\varepsilon(\lambda^{2k} - q^{2k}) \ge 0$ and $\beta b_m \ge 0$, so~(eq:decomp) yields $a_{2k} a_m + b_{2k} b_m \ge p^{2k+m} + q^{2k+m}$.

Suppose now that $\lambda < q$. Then $0 \le p \le \lambda < q$, so $p q - \lambda^2 \le \lambda q - \lambda^2 = \lambda(q - \lambda)$. Because $0 < \lambda < q$ and $m - 2k - 1 \ge 0$, we also have $q^{m - 2k} = q \cdot q^{m - 2k - 1} \ge q \lambda^{m - 2k - 1}$, whence $q^{m - 2k} - \lambda^{m - 2k} \ge (q - \lambda)\lambda^{m - 2k - 1}$. Applying the second inequality in~(eq:D) gives
\begin{align*}
  b_m - \lambda^{m - 2k}\bigl(q^{2k} - \lambda^{2k}\bigr)
  = b_m + \lambda^m - \lambda^{m - 2k} q^{2k}
  &\ge q^{2k}\bigl(q^{m - 2k} - \lambda^{m - 2k}\bigr) - \lambda^{m - 2}\bigl(p q - \lambda^2\bigr) \\
  &\ge q^{2k}\lambda^{m - 2k - 1}(q - \lambda) - \lambda^{m - 1}(q - \lambda) \\
  &= \lambda^{m - 2k - 1}(q - \lambda)\bigl(q^{2k} - \lambda^{2k}\bigr) \ge 0.
\end{align*}
Thus $b_m \ge \lambda^{m - 2k}(q^{2k} - \lambda^{2k})$. Multiplying by $\beta \ge 0$ and invoking $\lambda^{m - 2k}\beta \ge \varepsilon$ from~(eq:D) together with $q^{2k} - \lambda^{2k} > 0$ yields
\[
  \beta b_m \ge \bigl(\lambda^{m - 2k}\beta\bigr)\bigl(q^{2k} - \lambda^{2k}\bigr) \ge \varepsilon\bigl(q^{2k} - \lambda^{2k}\bigr).
\]
Substituting into~(eq:decomp) gives $a_{2k} a_m + b_{2k} b_m \ge p^{2k+m} + q^{2k+m}$, proving sufficiency.

Conversely, suppose $3 \le m < 2k$ with $m$ odd. (Necessity already follows from Versteegen's odd-girth theorem~\cite[Corollary~1.2]{Ver23}, since $C_{2k} \sqcup C_m$ has odd girth $m$; we give a direct $2$-step witness.) Set $p = \frac{1}{4}$, $q = \frac{3}{4}$, and $\delta = \frac{1}{4}(q^{2k} - p^{2k}) = \frac{3^{2k} - 1}{4^{2k + 1}}$. Because $0 < 3^{2k} - 1 < 4^{2k}$, we have $0 < \delta < \frac{1}{4}$, so $p \pm \delta \in (0, \frac{1}{2})$ and $q \pm \delta \in (\frac{1}{2}, 1)$. Consider the symmetric $2$-step graphon
\[
  W = \begin{pmatrix} p + \delta & p - \delta \\ p - \delta & p + \delta \end{pmatrix}, \qquad
  1 - W = \begin{pmatrix} q - \delta & q + \delta \\ q + \delta & q - \delta \end{pmatrix}.
\]
In the orthonormal basis $\frac{1}{\sqrt{2}}(1, 1)^{\mathsf T}, \frac{1}{\sqrt{2}}(1, -1)^{\mathsf T}$, the matrices $A = \frac{1}{2} W$ and $B = \frac{1}{2}(\mathbf{1}\mathbf{1}^{\mathsf T} - W)$ have eigenvalues $(p, \delta)$ and $(q, -\delta)$, respectively. Thus $t(K_2, W) = p$, $t(K_2, 1 - W) = q$, $a_r = p^r + \delta^r$, and $b_r = q^r + (-\delta)^r$. Since $2k$ is even and $m$ is odd,
\begin{align*}
  t(C_{2k} \sqcup C_m, W) + t(C_{2k} \sqcup C_m, 1 - W)
  &= (p^{2k} + \delta^{2k})(p^m + \delta^m) + (q^{2k} + \delta^{2k})(q^m - \delta^m) \\
  &= p^{2k+m} + q^{2k+m} - \delta^m\Bigl(\bigl(q^{2k} - p^{2k}\bigr) - \delta^{2k - m}\bigl(p^m + q^m\bigr)\Bigr).
\end{align*}
Since $0 < \delta < 1$, $2k - m \ge 1$, and $p^m + q^m < (p + q)^m = 1$, we obtain $\delta^{2k - m}(p^m + q^m) < \delta = \frac{1}{4}(q^{2k} - p^{2k}) < q^{2k} - p^{2k}$. Hence $t(C_{2k} \sqcup C_m, W) + t(C_{2k} \sqcup C_m, 1 - W) < p^{2k+m} + q^{2k+m}$, so $C_{2k} \sqcup C_m$ is not strongly common.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.24878076>. Specifically, the archived formalization verifies the affirmative resolution of Question~8.2 via the explicit witness $C_4 \sqcup C_9$ (using the static least-eigenvalue specialization $\mu \ge -1/2$), while the full characterization of $C_{2k} \sqcup C_m$ for all $k \ge 2$ and odd $m \ge 3$ in Theorem~(thm:main) is proved analytically above. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-05-000002`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000002&version=1>).

## References

- **[BMN24]** N.~Behague, N.~Morrison, and J.~A. Noel, *Off-diagonal commonality of graphs via entropy*, SIAM J.\ Discrete Math.\ **38**(3) (2024), 2335--2360, [doi:10.1137/23M1625342](https://doi.org/10.1137/23M1625342), arXiv:2307.03788.

- **[CM24]** H.~Chen and J.~Ma, *A property on monochromatic copies of graphs containing a triangle*, SIAM J.\ Discrete Math.\ **38**(1) (2024), 316--326, [doi:10.1137/23M1564894](https://doi.org/10.1137/23M1564894), arXiv:2304.04601.

- **[Goodman59]** A.~W. Goodman, *On sets of acquaintances and strangers at any party*, Amer.\ Math.\ Monthly **66**(9) (1959), 778--783, [doi:10.2307/2310464](https://doi.org/10.2307/2310464).

- **[KL24]** J.~S. Kim and J.~Lee, *Extended commonality of paths and cycles via Schur convexity*, J.\ Combin.\ Theory Ser.\ B **166** (2024), 109--122, [doi:10.1016/j.jctb.2023.12.001](https://doi.org/10.1016/j.jctb.2023.12.001), arXiv:2210.00977.

- **[LN26]** J.~Lee and J.~A. Noel, *Disconnected common graphs via supersaturation*, Electron.\ J.\ Combin.\ **33**(2) (2026), Paper No.~P2.1, [doi:10.37236/12664](https://doi.org/10.37236/12664), arXiv:2303.09296.

- **[Lov12]** L.~Lov\'asz, *Large Networks and Graph Limits*, Amer.\ Math.\ Soc.\ Colloq.\ Publ., vol.~60, American Mathematical Society, Providence, RI, 2012.

- **[Ver23]** L.~Versteegen, *Strongly common graphs with odd girth are cycles*, preprint, arXiv:2305.10903, 2023.
