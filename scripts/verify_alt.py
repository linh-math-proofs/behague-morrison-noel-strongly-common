"""verify_alt.py — independent check of PROOF.md (Question 8.2, witness H = C_4 ⊔ C_9).

Exits 0 iff every check passes. Exact rational arithmetic (fractions / sympy) wherever a claim is an
identity or a rational inequality; floating point only for eigenvalue and optimiser cross-checks.

Checks
  1. Witness graph: 13 vertices, 13 edges, all degrees 2, not bipartite, disconnected, has a 4-cycle,
     not isomorphic to C_13.
  2. Lemma 1 (trace formula): brute-force homomorphism density of H over all maps Fin 13 -> Fin N
     (N = 2, exact Fractions) equals tr(A^4) tr(A^9).
  3. Lemma 6: G(1/2 + s) has the stated non-negative coefficients (sympy, exact).
  4. Lemma 3: d/dt tr((tJ - A)^9) = 9 u^T (tJ - A)^8 u as polynomials in t (sympy, exact), and
     tr(A^9) + tr(B^9) >= p^9 + q^9 exactly on all test graphons.
  5. Lemma 2, Lemma 5 (D1), (D2), b_9 >= 0, tr(B^2) <= q: exact on all test graphons (both colours).
  6. Main inequality (*) for m = 9, exact, on: all 0/1 step graphons with N <= 5 (diagonal allowed),
     all {0,1/2,1} step graphons with N <= 3, 4000 random rational step graphons with N <= 7,
     and structured families (near complete bipartite, two cliques, sparse, dense, Wagner-type blocks).
  7. Lemma 4: least eigenvalue >= -1/2 (float) on random graphons; extremal example K_{N/2,N/2}.
  8. Float optimiser: minimise the m = 9 gap over weighted step graphons (2-5 parts); min >= -1e-9.
  9. Negative control: the same exact harness detects the known NON-example C_4 ⊔ K_3
     (Chen–Ma: graphs properly containing a triangle are not strongly common).
"""
import itertools
import random
import sys
from fractions import Fraction as F

import numpy as np
import sympy as sp
from scipy.optimize import minimize

random.seed(82)
rng = np.random.default_rng(82)
FAIL = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (" :: " + detail if detail else ""))
    if not ok:
        FAIL.append(name)


# ---------------------------------------------------------------- exact linear algebra helpers
def mat_mul(X, Y):
    n = len(X)
    return [[sum(X[i][l] * Y[l][j] for l in range(n)) for j in range(n)] for i in range(n)]


def traces(X, ks):
    """tr(X^k) for k in ks (exact)."""
    n = len(X)
    P = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    out = {}
    for k in range(1, max(ks) + 1):
        P = mat_mul(P, X)
        if k in ks:
            out[k] = sum(P[i][i] for i in range(n))
    return out


def AB(W):
    n = len(W)
    A = [[F(W[i][j]) / n for j in range(n)] for i in range(n)]
    B = [[(1 - F(W[i][j])) / n for j in range(n)] for i in range(n)]
    p = sum(sum(r) for r in A) / n
    return A, B, p


def exact_report(W, m=9):
    """Returns (gap, lemma_ok) with exact arithmetic."""
    A, B, p = AB(W)
    q = 1 - p
    ta = traces(A, {2, 4, m})
    tb = traces(B, {2, 4, m})
    gap = ta[4] * ta[m] + tb[4] * tb[m] - p ** (m + 4) - q ** (m + 4)
    ok = True
    ok &= ta[4] >= p ** 4 and tb[4] >= q ** 4                       # Lemma 2
    ok &= ta[m] + tb[m] >= p ** m + q ** m                           # Lemma 3
    half = F(1, 2)
    for (t, d) in ((ta, p), (tb, q)):                                # Lemma 5, both colours
        ok &= d ** m - t[m] <= half ** (m - 4) * (t[4] - d ** 4)     # (D1)
        ok &= t[m] >= d ** m - half ** (m - 2) * d * (1 - d)         # (D2)
        ok &= t[m] >= 0 and t[2] <= d
    return gap, ok


# ---------------------------------------------------------------- 1. witness graph
C4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
C9 = [(4 + i, 4 + (i + 1) % 9) for i in range(9)]
EDGES = C4 + C9
NV = 13
adj = {v: set() for v in range(NV)}
for a, b in EDGES:
    adj[a].add(b)
    adj[b].add(a)


def components():
    seen, comps = set(), []
    for s in range(NV):
        if s in seen:
            continue
        comp, stack = {s}, [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in comp:
                    comp.add(y)
                    stack.append(y)
        seen |= comp
        comps.append(comp)
    return comps


def bipartite():
    col = {}
    for s in range(NV):
        if s in col:
            continue
        col[s] = 0
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in col:
                    col[y] = 1 - col[x]
                    stack.append(y)
                elif col[y] == col[x]:
                    return False
    return True


comps = components()
check("1a |V| = 13, |E| = 13, simple", len(set(map(frozenset, EDGES))) == 13 and all(a != b for a, b in EDGES))
check("1b no isolated vertices (all degrees 2)", all(len(adj[v]) == 2 for v in range(NV)))
check("1c not bipartite", not bipartite())
check("1d disconnected with components of sizes 4 and 9 (so not a cycle C_13)",
      sorted(len(c) for c in comps) == [4, 9])
check("1e contains a 4-cycle 0-1-2-3 (girth 4, even)",
      all(b in adj[a] for a, b in [(0, 1), (1, 2), (2, 3), (3, 0)]))

# ---------------------------------------------------------------- 2. brute-force hom density (N = 2)
def brute_density(W):
    n = len(W)
    tot = F(0)
    for f in itertools.product(range(n), repeat=NV):
        pr = F(1)
        for a, b in EDGES:
            pr *= W[f[a]][f[b]]
            if pr == 0:
                break
        tot += pr
    return tot / F(n) ** NV


ok2 = True
for W in ([[F(1, 3), F(3, 4)], [F(3, 4), F(1, 5)]], [[F(0), F(1)], [F(1), F(1, 2)]], [[F(2, 7), F(2, 7)], [F(2, 7), F(1)]]):
    A, B, p = AB(W)
    ta, tb = traces(A, {4, 9}), traces(B, {4, 9})
    Wc = [[1 - x for x in row] for row in W]
    d1, d2 = brute_density(W), brute_density(Wc)
    ok2 &= d1 == ta[4] * ta[9] and d2 == tb[4] * tb[9]
    ok2 &= d1 + d2 >= p ** 13 + (1 - p) ** 13
check("2 brute-force t(H,W) over all 2^13 maps equals tr(A^4) tr(A^9), and (*) holds (exact)", ok2)

# ---------------------------------------------------------------- 3. Lemma 6
s = sp.symbols("s")
q = sp.Rational(1, 2) + s
G = sp.expand(32 * q ** 9 - q ** 4 + (1 - q) ** 4 - sp.Rational(1, 4) * q * (1 - q))
coeffs = sp.Poly(G, s).all_coeffs()[::-1]
expected = [0, sp.Rational(1, 8), sp.Rational(37, 4), 38, 126, 252, 336, 288, 144, 32]
check("3 Lemma 6: G(1/2+s) = s/8 + 37 s^2/4 + 38 s^3 + ... + 32 s^9 (all coefficients >= 0)",
      coeffs == expected and all(c >= 0 for c in coeffs), str(coeffs))

# ---------------------------------------------------------------- 4. Lemma 3 derivative identity
t = sp.symbols("t")
ok4 = True
for n in (2, 3, 4):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(i, n):
            M[i, j] = M[j, i] = sp.Rational(random.randint(-5, 7), random.randint(1, 6))
    A_ = M / n                      # arbitrary real symmetric (Lemma 3 needs no sign condition)
    J_ = sp.ones(n, n) / n
    Mt = t * J_ - A_
    g = sp.expand((Mt ** 9).trace())
    h = sp.expand((sp.ones(1, n) * (Mt ** 8) * sp.ones(n, 1))[0, 0] / n)   # u^T Mt^8 u
    ok4 &= sp.expand(sp.diff(g, t) - 9 * h) == 0
    p_ = (sp.ones(1, n) * A_ * sp.ones(n, 1))[0, 0] / n
    # pointwise Jensen bound on a grid, and the integrated inequality, exactly
    ok4 &= all(h.subs(t, sp.Rational(k, 20)) >= (sp.Rational(k, 20) - p_) ** 8 for k in range(21))
    ok4 &= (g.subs(t, 1) - g.subs(t, 0)) >= (1 - p_) ** 9 + p_ ** 9
    ok4 &= sp.expand(g.subs(t, 0) + (A_ ** 9).trace()) == 0
check("4 Lemma 3: g'(t) = 9 u^T (tJ-A)^8 u exactly; g(0) = -tr(A^9); Jensen bound; integrated inequality", ok4)

# ---------------------------------------------------------------- 5/6. exact sweeps
min_gap = None
n_tested = 0
lemmas_ok = True
gap_ok = True


def run(W):
    global min_gap, n_tested, lemmas_ok, gap_ok
    gap, ok = exact_report(W)
    n_tested += 1
    lemmas_ok &= ok
    gap_ok &= gap >= 0
    if min_gap is None or gap < min_gap:
        min_gap = gap


def sym_from(vals, n):
    W = [[None] * n for _ in range(n)]
    it = iter(vals)
    for i in range(n):
        for j in range(i, n):
            W[i][j] = W[j][i] = next(it)
    return W


# all 0/1 graphons, N <= 5 (N = 5 up to nothing: 2^15 = 32768 matrices)
for n in range(1, 6):
    for vals in itertools.product((F(0), F(1)), repeat=n * (n + 1) // 2):
        run(sym_from(vals, n))
# all {0, 1/2, 1} graphons, N <= 3
for n in range(1, 4):
    for vals in itertools.product((F(0), F(1, 2), F(1)), repeat=n * (n + 1) // 2):
        run(sym_from(vals, n))
# random rational graphons
for _ in range(4000):
    n = random.randint(2, 7)
    den = random.choice([2, 3, 5, 8, 10])
    style = random.randint(0, 4)
    vals = []
    side = [random.randint(0, 1) for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            r = F(random.randint(0, den), den)
            if style == 1:      # near complete bipartite
                r = F(1) - r / 4 if side[i] != side[j] else r / 4
            elif style == 2:    # near two cliques
                r = F(1) - r / 4 if side[i] == side[j] else r / 4
            elif style == 3:    # sparse
                r = r * r * r
            elif style == 4:    # dense
                r = 1 - r * r * r
            vals.append(r)
    run(sym_from(vals, n))
# structured: block graphons (k of N vertices in block 1), all value triples on a grid
grid = [F(i, 4) for i in range(5)]
for n in (4, 6, 8, 10):
    for k in range(1, n):
        for x, y, z in itertools.product(grid, repeat=3):
            run([[(x if (i < k and j < k) else z if (i >= k and j >= k) else y) for j in range(n)] for i in range(n)])
# the Wagner-graph violator from the spec (masses 13/20, 7/20; 3/5 | 0 | 1) must NOT violate here
run([[(F(3, 5) if (i < 13 and j < 13) else F(1) if (i >= 13 and j >= 13) else F(0)) for j in range(20)] for i in range(20)])

check(f"5 Lemmas 2, 3, 5 (D1, D2), b_9 >= 0, tr(B^2) <= q exact on {n_tested} step graphons", lemmas_ok)
check(f"6 main inequality (*) m = 9 exact on {n_tested} step graphons", gap_ok,
      f"min gap = {min_gap} ~ {float(min_gap):.3e}")

# ---------------------------------------------------------------- 7. Lemma 4 (float)
worst = 0.0
for _ in range(3000):
    n = int(rng.integers(2, 12))
    M = rng.random((n, n)) ** rng.choice([0.2, 1, 4])
    if rng.random() < 0.4:
        M = (M < rng.random()).astype(float)
    M = np.triu(M) + np.triu(M, 1).T
    worst = min(worst, np.linalg.eigvalsh(M / n).min())
Kb = np.zeros((6, 6))
Kb[:3, 3:] = 1
Kb[3:, :3] = 1
check("7 Lemma 4: least eigenvalue >= -1/2 (float); K_{3,3} attains -1/2",
      worst >= -0.5 - 1e-12 and abs(np.linalg.eigvalsh(Kb / 6).min() + 0.5) < 1e-12, f"worst = {worst:.6f}")

# ---------------------------------------------------------------- 8. float optimiser
def fgap(x, k, m=9):
    w = np.exp(x[:k] - x[:k].max())
    w /= w.sum()
    M = np.zeros((k, k))
    M[np.triu_indices(k)] = 1 / (1 + np.exp(-x[k:]))
    M = M + np.triu(M, 1).T
    sq = np.sqrt(w)
    A = sq[:, None] * M * sq[None, :]
    B = np.outer(sq, sq) - A
    la, mu = np.linalg.eigvalsh(A), np.linalg.eigvalsh(B)
    p = float(sq @ A @ sq)
    return (la ** 4).sum() * (la ** m).sum() + (mu ** 4).sum() * (mu ** m).sum() - p ** (m + 4) - (1 - p) ** (m + 4)


best = 1.0
for k in (2, 3, 4, 5):
    for _ in range(25):
        res = minimize(fgap, rng.normal(0, 2.5, k + k * (k + 1) // 2), args=(k,), method="L-BFGS-B")
        best = min(best, res.fun)
check("8 optimiser: min gap for C_4 ⊔ C_9 over weighted step graphons >= -1e-9", best >= -1e-9, f"min = {best:.3e}")

# ---------------------------------------------------------------- 9. negative control
Wc3 = [[(F(1, 4) if (i < 2 and j < 2) else F(1, 2) if (i >= 2 and j >= 2) else F(1)) for j in range(5)] for i in range(5)]
A, B, p = AB(Wc3)
ta, tb = traces(A, {3, 4}), traces(B, {3, 4})
ctrl = ta[4] * ta[3] + tb[4] * tb[3] - p ** 7 - (1 - p) ** 7
check("9 negative control: C_4 ⊔ K_3 violates its inequality (exact gap -3267/1000000)", ctrl == F(-3267, 1000000), str(ctrl))

print()
if FAIL:
    print("VERIFY_ALT: FAILED ->", FAIL)
    sys.exit(1)
print("VERIFY_ALT: ALL CHECKS PASSED")
sys.exit(0)
