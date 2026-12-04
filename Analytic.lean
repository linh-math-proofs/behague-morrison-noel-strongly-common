module
public import Defs
public import Common
@[expose] public section

/-!
# Analytic side of `PROOF.md`: Lemmas 2–6 and Theorem 1 (`m = 9`)

Main result: `main_ineq`, i.e. `tr A⁴ · tr A⁹ + tr B⁴ · tr B⁹ ≥ p¹³ + q¹³` for `A = W / N`,
`B = (1 - W) / N`, `p = t(K₂, W)`, `q = t(K₂, 1 - W)`.
-/

namespace BehagueMorrisonNoel230703788
open Matrix

/-! ## 1. Scalar lemmas (`PROOF.md`, Lemma 6 and Section 2) -/

/-- `PROOF.md`, Lemma 6 with `m = 9`. -/
lemma lemma6 (q : ℝ) (hq : 1/2 ≤ q) :
    q^4 - (1-q)^4 + (1-q)*q/4 ≤ 32 * q^9 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ q = 1/2 + s := ⟨q - 1/2, by linarith, by ring⟩
  have h : 32 * (1/2 + s)^9 - ((1/2 + s)^4 - (1-(1/2 + s))^4 + (1-(1/2 + s))*(1/2 + s)/4)
      = 1/8 * s + 37/4 * s^2 + 38 * s^3 + 126 * s^4 + 252 * s^5 + 336 * s^6 + 288 * s^7
        + 144 * s^8 + 32 * s^9 := by ring
  have h2 : 0 ≤ 1/8 * s + 37/4 * s^2 + 38 * s^3 + 126 * s^4 + 252 * s^5 + 336 * s^6 + 288 * s^7
        + 144 * s^8 + 32 * s^9 := by positivity
  linarith

/-- `PROOF.md`, Section 2, Case 2 (the case `b₉ < q⁹`). -/
lemma scalar_case2 (p q a4 a9 b4 b9 : ℝ) (hpq : p + q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha4 : p^4 ≤ a4) (hb9 : 0 ≤ b9)
    (hsum : p^9 + q^9 ≤ a9 + b9)
    (hD1 : q^9 - b9 ≤ (b4 - q^4)/32) (hD2 : q^9 - p*q/128 ≤ b9)
    (hlt : b9 < q^9) : p^13 + q^13 ≤ a4*a9 + b4*b9 := by
  have hεpos : 0 < q^9 - b9 := by linarith
  have hβ0 : 0 ≤ b4 - q^4 := by linarith
  have ha9 : p^9 + (q^9 - b9) ≤ a9 := by linarith
  have h1 : p^4 * (p^9 + (q^9 - b9)) ≤ a4 * a9 :=
    mul_le_mul ha4 ha9 (by positivity) (le_trans (by positivity) ha4)
  have key : 0 ≤ (q^9 - b9) * (p^4 - q^4) + (b4 - q^4) * b9 := by
    rcases le_total q p with hqp | hpq'
    · have h4 : q^4 ≤ p^4 := pow_le_pow_left₀ hq hqp 4
      have := mul_nonneg hεpos.le (sub_nonneg.mpr h4)
      have := mul_nonneg hβ0 hb9
      linarith
    · have hq2 : 1/2 ≤ q := by linarith
      have hL6 := lemma6 q hq2
      have hp' : 1 - q = p := by linarith
      rw [hp'] at hL6
      have hb9' : (q^4 - p^4)/32 ≤ b9 := by linarith
      have hqp4 : 0 ≤ q^4 - p^4 := sub_nonneg.mpr (pow_le_pow_left₀ hp hpq' 4)
      have e1 : (q^9 - b9) * (q^4 - p^4) ≤ (b4 - q^4)/32 * (q^4 - p^4) :=
        mul_le_mul_of_nonneg_right hD1 hqp4
      have e2 : (b4 - q^4) * ((q^4 - p^4)/32) ≤ (b4 - q^4) * b9 :=
        mul_le_mul_of_nonneg_left hb9' hβ0
      linarith
  linarith [h1, key]

/-- `PROOF.md`, Section 2: the scalar form of Theorem 1 for `m = 9`. -/
lemma scalar_main (p q a4 a9 b4 b9 : ℝ) (hpq : p + q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha4 : p^4 ≤ a4) (hb4 : q^4 ≤ b4) (ha9 : 0 ≤ a9) (hb9 : 0 ≤ b9)
    (hsum : p^9 + q^9 ≤ a9 + b9)
    (hD1a : p^9 - a9 ≤ (a4 - p^4)/32) (hD2a : p^9 - p*q/128 ≤ a9)
    (hD1b : q^9 - b9 ≤ (b4 - q^4)/32) (hD2b : q^9 - p*q/128 ≤ b9) :
    p^13 + q^13 ≤ a4*a9 + b4*b9 := by
  by_cases hb : b9 < q^9
  · exact scalar_case2 p q a4 a9 b4 b9 hpq hp hq ha4 hb9 hsum hD1b hD2b hb
  · by_cases ha : a9 < p^9
    · have := scalar_case2 q p b4 b9 a4 a9 (by linarith) hq hp hb4 ha9 (by linarith) hD1a
        (by linarith [mul_comm p q]) ha
      linarith
    · rw [not_lt] at hb ha
      have h1 : p^4 * p^9 ≤ a4 * a9 :=
        mul_le_mul ha4 ha (by positivity) (le_trans (by positivity) ha4)
      have h2 : q^4 * q^9 ≤ b4 * b9 :=
        mul_le_mul hb4 hb (by positivity) (le_trans (by positivity) hb4)
      have e1 : p^13 = p^4 * p^9 := by ring
      have e2 : q^13 = q^4 * q^9 := by ring
      linarith

/-! ## 2. Spectral consequences (`PROOF.md`, Lemmas 2 and 5) -/

section spectral
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral theorem for a real symmetric matrix, in matrix form. -/
lemma spectral_pkg (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    ∃ (μ : n → ℝ) (U : Matrix n n ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ B = U * diagonal μ * Uᵀ := by
  refine ⟨hB.eigenvalues, hB.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h2 := Matrix.mem_unitaryGroup_iff.mp (hB.eigenvectorUnitary).2
    simpa [Matrix.star_eq_conjTranspose] using h2
  · have h2 := Matrix.mem_unitaryGroup_iff'.mp (hB.eigenvectorUnitary).2
    simpa [Matrix.star_eq_conjTranspose] using h2
  · have h := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose] using h

lemma trace_conj_pow (U : Matrix n n ℝ) (μ : n → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (k : ℕ) : trace ((U * diagonal μ * Uᵀ)^k) = ∑ j, μ j ^ k := by
  have h : (U * diagonal μ * Uᵀ)^k = U * diagonal (fun j => μ j ^ k) * Uᵀ := by
    induction k with
    | zero => simp [hU']
    | succ k ih =>
      rw [pow_succ, ih]
      have e : U * diagonal (fun j => μ j ^ k) * Uᵀ * (U * diagonal μ * Uᵀ)
          = U * (diagonal (fun j => μ j ^ k) * (Uᵀ * U) * diagonal μ) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      rw [e, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp only [pow_succ]
  rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma quad_conj (U : Matrix n n ℝ) (μ : n → ℝ) (x : n → ℝ) :
    x ⬝ᵥ (U * diagonal μ * Uᵀ) *ᵥ x = ∑ j, μ j * (Uᵀ *ᵥ x) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma quad_one (U : Matrix n n ℝ) (hU' : U * Uᵀ = 1) (x : n → ℝ) :
    x ⬝ᵥ x = ∑ j, (Uᵀ *ᵥ x) j ^ 2 := by
  have e : x ⬝ᵥ x = x ⬝ᵥ (U * Uᵀ) *ᵥ x := by rw [hU', Matrix.one_mulVec]
  rw [e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- `PROOF.md`, Lemma 2 and the "equivalent packaging" of Lemma 5: if all Rayleigh quotients of the
symmetric matrix `B` are `≥ -1/2` and some Rayleigh quotient is `≥ q ≥ 0`, then
`tr B⁴ ≥ q⁴`, `tr B⁹ + tr B⁴ / 32 ≥ q⁹ + q⁴ / 32` and `tr B⁹ + tr B² / 128 ≥ q⁹ + q² / 128`. -/
theorem spec_bounds (B : Matrix n n ℝ) (hB : B.IsHermitian) (q : ℝ) (hq : 0 ≤ q) (x : n → ℝ)
    (hx : 0 < x ⬝ᵥ x) (hxq : q * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    (hlow : ∀ y : n → ℝ, -(1/2) * (y ⬝ᵥ y) ≤ y ⬝ᵥ B *ᵥ y) :
    q^4 ≤ trace (B^4) ∧ q^9 + q^4/32 ≤ trace (B^9) + trace (B^4)/32 ∧
      q^9 + q^2/128 ≤ trace (B^9) + trace (B^2)/128 := by
  obtain ⟨μ, U, hU', hU, rfl⟩ := spectral_pkg B hB
  have hμ : ∀ j, -(1/2) ≤ μ j := by
    intro j
    have h := hlow (U *ᵥ Pi.single j 1)
    rw [quad_conj, quad_one U hU'] at h
    have hy : Uᵀ *ᵥ (U *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    simp only [hy] at h
    simp [Pi.single_apply] at h
    linarith
  have htop : ∃ j, q ≤ μ j := by
    by_contra hcon
    push Not at hcon
    rw [quad_conj, quad_one U hU' x] at hxq
    rw [quad_one U hU' x] at hx
    have h1 : ∑ j, (q - μ j) * (Uᵀ *ᵥ x) j ^ 2 ≤ 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    have h2 : ∀ j ∈ Finset.univ, 0 ≤ (q - μ j) * (Uᵀ *ᵥ x) j ^ 2 :=
      fun j _ => mul_nonneg (by linarith [hcon j]) (sq_nonneg _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).mp (le_antisymm h1 (Finset.sum_nonneg h2))
    have h4 : ∑ j, (Uᵀ *ᵥ x) j ^ 2 = 0 := Finset.sum_eq_zero (fun j hj => by
      rcases mul_eq_zero.mp (h3 j hj) with h | h
      · linarith [hcon j]
      · exact h)
    linarith
  obtain ⟨j0, hj0⟩ := htop
  have hμ0 : 0 ≤ μ j0 := le_trans hq hj0
  simp only [trace_conj_pow U μ hU hU']
  have h5 : ∀ j, -(1/32) ≤ μ j ^ 5 := by
    intro j
    have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 5)).monotone (hμ j)
    norm_num at this ⊢
    linarith
  have h7 : ∀ j, -(1/128) ≤ μ j ^ 7 := by
    intro j
    have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 7)).monotone (hμ j)
    norm_num at this ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc q^4 ≤ μ j0 ^ 4 := pow_le_pow_left₀ hq hj0 4
      _ ≤ ∑ j, μ j ^ 4 := Finset.single_le_sum (f := fun j => μ j ^ 4)
          (fun j _ => by positivity) (Finset.mem_univ j0)
  · have hterm : ∀ j, 0 ≤ μ j ^ 9 + μ j ^ 4 / 32 := by
      intro j
      have e : μ j ^ 9 + μ j ^ 4 / 32 = μ j ^ 4 * (μ j ^ 5 + 1/32) := by ring
      rw [e]; exact mul_nonneg (by positivity) (by linarith [h5 j])
    calc q^9 + q^4/32 ≤ μ j0 ^ 9 + μ j0 ^ 4 / 32 := by gcongr
      _ ≤ ∑ j, (μ j ^ 9 + μ j ^ 4 / 32) := Finset.single_le_sum
          (f := fun j => μ j ^ 9 + μ j ^ 4 / 32) (fun j _ => hterm j) (Finset.mem_univ j0)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]
  · have hterm : ∀ j, 0 ≤ μ j ^ 9 + μ j ^ 2 / 128 := by
      intro j
      have e : μ j ^ 9 + μ j ^ 2 / 128 = μ j ^ 2 * (μ j ^ 7 + 1/128) := by ring
      rw [e]; exact mul_nonneg (by positivity) (by linarith [h7 j])
    calc q^9 + q^2/128 ≤ μ j0 ^ 9 + μ j0 ^ 2 / 128 := by gcongr
      _ ≤ ∑ j, (μ j ^ 9 + μ j ^ 2 / 128) := Finset.single_le_sum
          (f := fun j => μ j ^ 9 + μ j ^ 2 / 128) (fun j _ => hterm j) (Finset.mem_univ j0)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]

end spectral

/-! ## 3. The least-eigenvalue bound (`PROOF.md`, Lemma 4) -/

section quad
variable {n : Type*} [Fintype n]

/-- `PROOF.md`, Lemma 4: `fᵀ U f ≥ -(N/2) |f|²` for a matrix `U` with entries in `[0, 1]`. -/
lemma quad_lower (U : Matrix n n ℝ) (h0 : ∀ i j, 0 ≤ U i j) (h1 : ∀ i j, U i j ≤ 1)
    (f : n → ℝ) :
    -((Fintype.card n : ℝ) / 2) * ∑ i, f i ^ 2 ≤ ∑ i, ∑ j, U i j * (f i * f j) := by
  have hpt : ∀ i j, (f i * f j - |f i| * |f j|) / 2 ≤ U i j * (f i * f j) := by
    intro i j
    rw [← abs_mul]
    rcases le_total 0 (f i * f j) with h | h
    · rw [abs_of_nonneg h]; have := mul_nonneg (h0 i j) h; linarith
    · rw [abs_of_nonpos h]
      have : 1 * (f i * f j) ≤ U i j * (f i * f j) := mul_le_mul_of_nonpos_right (h1 i j) h
      linarith
  have hsum : ∑ i, ∑ j, (f i * f j - |f i| * |f j|) / 2
      = ((∑ i, f i)^2 - (∑ i, |f i|)^2)/2 := by
    simp only [sq, Finset.sum_mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hcs : (∑ i, |f i|)^2 ≤ (Fintype.card n : ℝ) * ∑ i, |f i|^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
    simpa using this
  have habs2 : ∑ i, |f i|^2 = ∑ i, f i^2 := by simp [sq_abs]
  calc -((Fintype.card n : ℝ) / 2) * ∑ i, f i ^ 2
      ≤ ((∑ i, f i)^2 - (∑ i, |f i|)^2)/2 := by nlinarith [sq_nonneg (∑ i, f i)]
    _ = ∑ i, ∑ j, (f i * f j - |f i| * |f j|) / 2 := hsum.symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))

end quad

/-! ## 4. The odd-cycle inequality (`PROOF.md`, Lemma 3 with `m = 9`) -/

section oddcycle
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative matrix of `s ↦ (s • J - A) ^ k` at `t`. -/
noncomputable def Dk (J A : Matrix n n ℝ) (t : ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k+1 => Dk J A t k * (t • J - A) + (t • J - A)^k * J

lemma hasDerivAt_pow_entry (J A : Matrix n n ℝ) (t : ℝ) (k : ℕ) (i j : n) :
    HasDerivAt (fun s : ℝ => ((s • J - A)^k) i j) (Dk J A t k i j) t := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Dk, Matrix.zero_apply]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have h1 : ∀ c j, HasDerivAt (fun s : ℝ => (s • J - A) c j) (J c j) t := by
      intro c j
      have := ((hasDerivAt_id t).mul_const (J c j)).sub_const (A c j)
      simpa using this
    have e : (fun s : ℝ => ((s • J - A)^(k+1)) i j)
        = fun s => ∑ c, ((s • J - A)^k) i c * (s • J - A) c j := by
      funext s; rw [pow_succ, Matrix.mul_apply]
    rw [e]
    have h2 : HasDerivAt (fun s : ℝ => ∑ c, ((s • J - A)^k) i c * (s • J - A) c j)
        (∑ c, (Dk J A t k i c * (t • J - A) c j + ((t • J - A)^k) i c * J c j)) t :=
      HasDerivAt.fun_sum (fun c _ => (ih i c).mul (h1 c j))
    convert h2 using 1
    simp only [Dk, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

lemma trace_Dk (J A : Matrix n n ℝ) (t : ℝ) (k l : ℕ) :
    trace (Dk J A t (k+1) * (t • J - A)^l) = (k+1 : ℝ) * trace (J * (t • J - A)^(k+l)) := by
  induction k generalizing l with
  | zero => simp [Dk]
  | succ k ih =>
    have e : Dk J A t (k+1+1) * (t • J - A)^l
        = Dk J A t (k+1) * (t • J - A)^(l+1) + (t • J - A)^(k+1) * (J * (t • J - A)^l) := by
      rw [show Dk J A t (k+1+1) = Dk J A t (k+1) * (t • J - A) + (t • J - A)^(k+1) * J from rfl,
        Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ']
    rw [e, Matrix.trace_add, ih,
      Matrix.trace_mul_comm ((t • J - A)^(k+1)) (J * (t • J - A)^l), Matrix.mul_assoc, ← pow_add]
    have e2 : k + (l + 1) = k + 1 + l := by ring
    have e3 : l + (k + 1) = k + 1 + l := by ring
    rw [e2, e3]
    push_cast
    ring

/-- `d/dt tr((tJ - A)^(k+1)) = (k+1) tr(J (tJ - A)^k)` (`PROOF.md`, proof of Lemma 3). -/
lemma hasDerivAt_trace_pow (J A : Matrix n n ℝ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s : ℝ => trace ((s • J - A)^(k+1)))
      ((k+1 : ℝ) * trace (J * (t • J - A)^k)) t := by
  have h := trace_Dk J A t k 0
  rw [pow_zero, Matrix.mul_one, add_zero] at h
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum (fun i _ => hasDerivAt_pow_entry J A t (k+1) i i)

/-- Normalised total sum `uᵀ X u`, with `u` the constant unit vector. -/
noncomputable def rho (X : Matrix n n ℝ) : ℝ := (∑ i, ∑ j, X i j) / (Fintype.card n : ℝ)

/-- `J = u uᵀ`: all entries are `1 / card n`. -/
noncomputable def Jm (n : Type*) [Fintype n] : Matrix n n ℝ :=
  Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹

omit [DecidableEq n] in
lemma trace_Jm_mul (X : Matrix n n ℝ) : trace (Jm n * X) = rho X := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Jm, Matrix.of_apply, rho]
  rw [Finset.sum_comm, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]

omit [DecidableEq n] in
/-- Cauchy–Schwarz: `uᵀ X² u ≥ (uᵀ X u)²` for symmetric `X`. -/
lemma rho_sq_le [Nonempty n] (X : Matrix n n ℝ) (hX : X.IsSymm) : rho X ^ 2 ≤ rho (X * X) := by
  have hc : (0:ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ i, ∑ j, (X * X) i j = ∑ k, (∑ j, X k j) ^ 2 := by
    calc ∑ i, ∑ j, (X * X) i j = ∑ i, ∑ k, X i k * (∑ j, X k j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ k, ∑ i, X i k * (∑ j, X k j) := Finset.sum_comm
      _ = ∑ k, (∑ j, X k j) ^ 2 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.sum_mul, sq]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => hX.apply k i)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ∑ j, X k j)
  rw [Finset.card_univ] at hcs
  rw [rho, rho, h2, div_pow, div_le_div_iff₀ (by positivity) hc]
  calc (∑ i, ∑ j, X i j) ^ 2 * (Fintype.card n : ℝ)
      ≤ ((Fintype.card n : ℝ) * ∑ k, (∑ j, X k j) ^ 2) * (Fintype.card n : ℝ) :=
        mul_le_mul_of_nonneg_right hcs hc.le
    _ = _ := by ring

/-- Inequality (J) of `PROOF.md` for `2k = 8`: three applications of Cauchy–Schwarz. -/
lemma rho_pow8 [Nonempty n] (X : Matrix n n ℝ) (hX : X.IsSymm) : rho X ^ 8 ≤ rho (X^8) := by
  have h2 : rho X ^ 2 ≤ rho (X^2) := by rw [pow_two X]; exact rho_sq_le X hX
  have h4 : rho (X^2) ^ 2 ≤ rho (X^4) := by
    have := rho_sq_le (X^2) (hX.pow 2)
    rwa [← pow_add] at this
  have h8 : rho (X^4) ^ 2 ≤ rho (X^8) := by
    have := rho_sq_le (X^4) (hX.pow 4)
    rwa [← pow_add] at this
  have e0 : 0 ≤ rho X ^ 2 := sq_nonneg _
  have e1 : 0 ≤ rho (X^2) := le_trans e0 h2
  have e2 : 0 ≤ rho (X^4) := le_trans (sq_nonneg _) h4
  calc rho X ^ 8 = ((rho X ^ 2)^2)^2 := by ring
    _ ≤ ((rho (X^2))^2)^2 := by gcongr
    _ ≤ (rho (X^4))^2 := by gcongr
    _ ≤ rho (X^8) := h8

omit [DecidableEq n] in
lemma rho_smul_Jm_sub [Nonempty n] (A : Matrix n n ℝ) (t : ℝ) :
    rho (t • Jm n - A) = t - rho A := by
  have hc : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [rho, Matrix.sub_apply, Matrix.smul_apply, Jm, Matrix.of_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `PROOF.md`, Lemma 3 (Kim–Lee odd-cycle inequality) for `m = 9`:
`tr A⁹ + tr (J - A)⁹ ≥ p⁹ + (1 - p)⁹` for every real symmetric `A`, where `p = uᵀ A u`. -/
theorem odd_cycle_ineq [Nonempty n] (A : Matrix n n ℝ) (hA : A.IsSymm) :
    rho A ^ 9 + (1 - rho A) ^ 9 ≤ trace (A^9) + trace ((Jm n - A)^9) := by
  have hJ : (Jm n).IsSymm := by ext i j; simp [Jm]
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => trace ((s • Jm n - A)^9) - (s - rho A)^9)
      (9 * rho ((t • Jm n - A)^8) - 9 * (t - rho A)^8) t := by
    intro t
    have h1 := hasDerivAt_trace_pow (Jm n) A t 8
    rw [trace_Jm_mul] at h1
    have h2 : HasDerivAt (fun s : ℝ => (s - rho A)^9) (9 * (t - rho A)^8) t := by
      have := ((hasDerivAt_id' t).sub_const (rho A)).fun_pow 9
      simpa using this
    exact (h1.fun_sub h2).congr_deriv (by norm_num)
  have hmono : Monotone (fun s : ℝ => trace ((s • Jm n - A)^9) - (s - rho A)^9) := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have hsymm : (t • Jm n - A).IsSymm := (hJ.smul t).sub hA
    have := rho_pow8 (t • Jm n - A) hsymm
    rw [rho_smul_Jm_sub] at this
    linarith
  have h01 := hmono (zero_le_one : (0:ℝ) ≤ 1)
  simp only [zero_smul, zero_sub, one_smul] at h01
  rw [Odd.neg_pow (by decide), Matrix.trace_neg, Odd.neg_pow (by decide)] at h01
  linarith

end oddcycle

/-! ## 5. Assembly for step graphons (`PROOF.md`, Theorem 1 with `m = 9`) -/

section assembly
variable {N : ℕ}

lemma nmat_symm (W : StepGraphon N) : (nmat W).IsSymm := by
  ext i j
  simp [nmat, W.symm i j]

lemma nmat_hermitian (W : StepGraphon N) : (nmat W).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [nmat, W.symm i j]

lemma nmat_compl (W : StepGraphon N) : nmat W.compl = Jm (Fin N) - nmat W := by
  ext i j
  simp only [nmat, Jm, StepGraphon.compl, Matrix.of_apply, Matrix.sub_apply, Fintype.card_fin]
  ring

lemma rho_nmat (W : StepGraphon N) : rho (nmat W) = edens W := by
  simp only [rho, nmat, Matrix.of_apply, edens, Fintype.card_fin, ← Finset.sum_div]
  rw [div_div, sq]

lemma edens_nonneg (W : StepGraphon N) : 0 ≤ edens W :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => W.nonneg i j)
    (by positivity)

lemma edens_compl (hN : 0 < N) (W : StepGraphon N) : edens W + edens W.compl = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [← rho_nmat, ← rho_nmat, nmat_compl]
  have := rho_smul_Jm_sub (nmat W) 1
  rw [one_smul] at this
  rw [this]; ring

lemma pow_entry_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : ∀ i j, 0 ≤ (A^k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih i c) (hA c j)

lemma trace_nmat_pow_nonneg (W : StepGraphon N) (k : ℕ) : 0 ≤ trace (nmat W ^ k) :=
  Finset.sum_nonneg fun i _ =>
    pow_entry_nonneg _ (fun i j => div_nonneg (W.nonneg i j) (Nat.cast_nonneg N)) k i i

/-- `tr A² ≤ p` (`PROOF.md`, proof of Lemma 5). -/
lemma trace_sq_le (W : StepGraphon N) : trace (nmat W ^ 2) ≤ edens W := by
  rw [pow_two, Matrix.trace, edens]
  simp only [Matrix.diag_apply, Matrix.mul_apply, nmat, Matrix.of_apply]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [W.symm j i]
  have h0 := W.nonneg i j
  have h1 := W.le_one i j
  rw [div_mul_div_comm, ← sq (N:ℝ)]
  gcongr
  nlinarith

/-- `PROOF.md`, Lemma 4 for `A = W / N`. -/
lemma nmat_quad_lower (hN : 0 < N) (W : StepGraphon N) (y : Fin N → ℝ) :
    -(1/2) * (y ⬝ᵥ y) ≤ y ⬝ᵥ nmat W *ᵥ y := by
  have h := quad_lower (Matrix.of W.val) (fun i j => W.nonneg i j) (fun i j => W.le_one i j) y
  have e : y ⬝ᵥ nmat W *ᵥ y = (∑ i, ∑ j, W.val i j * (y i * y j)) / N := by
    simp only [dotProduct, Matrix.mulVec, nmat, Matrix.of_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
  rw [e, e2]
  simp only [Fintype.card_fin, Matrix.of_apply] at h
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN']
  linarith

lemma nmat_ones (hN : 0 < N) (W : StepGraphon N) :
    0 < (fun _ : Fin N => (1:ℝ)) ⬝ᵥ (fun _ : Fin N => (1:ℝ)) ∧
      edens W * ((fun _ : Fin N => (1:ℝ)) ⬝ᵥ (fun _ : Fin N => (1:ℝ)))
        ≤ (fun _ : Fin N => (1:ℝ)) ⬝ᵥ nmat W *ᵥ (fun _ : Fin N => (1:ℝ)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e1 : (fun _ : Fin N => (1:ℝ)) ⬝ᵥ (fun _ : Fin N => (1:ℝ)) = N := by
    simp [dotProduct]
  have e2 : (fun _ : Fin N => (1:ℝ)) ⬝ᵥ nmat W *ᵥ (fun _ : Fin N => (1:ℝ))
      = edens W * N := by
    simp only [dotProduct, Matrix.mulVec, nmat, Matrix.of_apply, mul_one, one_mul, edens,
      ← Finset.sum_div]
    field_simp
  rw [e1, e2]
  exact ⟨hN', le_refl _⟩

/-- Lemma 2, (D1) and (D2) of `PROOF.md` for `A = W / N` and `p = t(K₂, W)`. -/
lemma nmat_facts (hN : 0 < N) (W : StepGraphon N) :
    edens W ^ 4 ≤ trace (nmat W ^ 4) ∧
    edens W ^ 9 - trace (nmat W ^ 9) ≤ (trace (nmat W ^ 4) - edens W ^ 4)/32 ∧
    edens W ^ 9 - edens W * (1 - edens W)/128 ≤ trace (nmat W ^ 9) := by
  obtain ⟨hx, hxq⟩ := nmat_ones hN W
  obtain ⟨h1, h2, h3⟩ := spec_bounds (nmat W) (nmat_hermitian W) (edens W) (edens_nonneg W)
    (fun _ => 1) hx hxq (nmat_quad_lower hN W)
  have h4 := trace_sq_le W
  refine ⟨h1, by linarith, by linarith⟩

/-- **Theorem 1 of `PROOF.md` for `m = 9`**, in matrix form:
`tr A⁴ · tr A⁹ + tr B⁴ · tr B⁹ ≥ p¹³ + q¹³`. -/
theorem main_ineq (hN : 0 < N) (W : StepGraphon N) :
    Matrix.trace (nmat W ^ 4) * Matrix.trace (nmat W ^ 9)
      + Matrix.trace (nmat W.compl ^ 4) * Matrix.trace (nmat W.compl ^ 9)
      ≥ edens W ^ 13 + edens W.compl ^ 13 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨a1, a2, a3⟩ := nmat_facts hN W
  obtain ⟨b1, b2, b3⟩ := nmat_facts hN W.compl
  have hpq := edens_compl hN W
  have hsum := odd_cycle_ineq (nmat W) (nmat_symm W)
  rw [← nmat_compl, rho_nmat] at hsum
  have hq : 1 - edens W = edens W.compl := by linarith
  have hp : 1 - edens W.compl = edens W := by linarith
  rw [hq] at hsum a3
  rw [hp] at b3
  exact scalar_main (edens W) (edens W.compl) _ _ _ _ hpq (edens_nonneg W)
    (edens_nonneg W.compl) a1 b1 (trace_nmat_pow_nonneg W 9) (trace_nmat_pow_nonneg W.compl 9)
    hsum a2 a3 b2 (by linarith [mul_comm (edens W) (edens W.compl)])

end assembly

end BehagueMorrisonNoel230703788
