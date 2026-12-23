module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Gaussian functions of trait vectors

The one Gaussian of the library, `exp(-xᵀ Q x / 2)` for a vector `x` and a matrix `Q`, whatever
it describes: the viability of individuals that deviate from an optimum, the competition between
individuals whose traits differ, the numbers that an environment can sustain, or the distribution
of traits. Its exponent `xᵀ Q x / 2` is a `mismatch`: a deviation costs what it does along each
trait and, through the entries of `Q` off the diagonal, along combinations of traits.

Where a matrix of variances `V` describes the width of the function, `Q = V⁻¹`. The wider, the
smaller the mismatch (`mismatch_inv_le`), and any two widths have axes in common, along which
combinations of traits can be compared one by one (`exists_common_axes`).

**Normal traits.** Traits that depend linearly on independent standard normal factors, as `M u`,
are normally distributed with covariance matrix `M Mᵀ` (`normalTraits`), which determines their
distribution (`normalTraits_eq_of_covariance_eq`). The factors can be loci or environments. Traits
may then vary along some directions only, or not at all. Widths add when a
Gaussian is averaged over them (`integral_gaussian_normalTraits`; Lande 1979): the average of a
Gaussian of width `A` is a Gaussian of width `A + M Mᵀ`, times `√(det A / det (A + M Mᵀ))`.

## References

* Lande, R. (1979). Quantitative genetic analysis of multivariate evolution, applied to brain:body
  size allometry. *Evolution* 33, 402–416.
-/

open Matrix MeasureTheory ProbabilityTheory

variable {D : Type*} [Fintype D]

/-! ## The mismatch of a deviation -/

/-- The mismatch of a deviation `x`: half the quadratic form of `Q`, `xᵀ Q x / 2`. -/
noncomputable def mismatch (Q : Matrix D D ℝ) (x : D → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x) / 2

/-- A mismatch is never negative when `Q` is positive semidefinite. -/
theorem mismatch_nonneg {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) (x : D → ℝ) : 0 ≤ mismatch Q x := by
  have h := hQ.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  exact div_nonneg h zero_le_two

/-- Every deviation costs something when `Q` is positive definite. -/
theorem mismatch_pos {Q : Matrix D D ℝ} (hQ : Q.PosDef) {x : D → ℝ} (hx : x ≠ 0) :
    0 < mismatch Q x := by
  have h := hQ.dotProduct_mulVec_pos hx
  rw [star_trivial] at h
  exact div_pos h two_pos

/-- No deviation, no mismatch. -/
@[simp] theorem mismatch_zero (Q : Matrix D D ℝ) : mismatch Q 0 = 0 := by simp [mismatch]

/-- Multiplying a deviation by `t` multiplies its mismatch by `t²`. -/
theorem mismatch_smul (Q : Matrix D D ℝ) (t : ℝ) (x : D → ℝ) :
    mismatch Q (t • x) = t ^ 2 * mismatch Q x := by
  simp only [mismatch, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Opposite deviations cost the same. -/
@[simp] theorem mismatch_neg (Q : Matrix D D ℝ) (x : D → ℝ) : mismatch Q (-x) = mismatch Q x := by
  simp [mismatch, mulVec_neg]

/-- Mismatches add over matrices. -/
theorem mismatch_add_matrix (Q R : Matrix D D ℝ) (x : D → ℝ) :
    mismatch (Q + R) x = mismatch Q x + mismatch R x := by
  simp only [mismatch, add_mulVec, dotProduct_add, add_div]

/-- The mismatch of a sum of deviations: for a symmetric `Q`, the two mismatches plus
    `xᵀ Q y`. -/
theorem mismatch_add {Q : Matrix D D ℝ} (hQ : Q.IsSymm) (x y : D → ℝ) :
    mismatch Q (x + y) = mismatch Q x + x ⬝ᵥ (Q *ᵥ y) + mismatch Q y := by
  have hsymm : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]
  simp only [mismatch, mulVec_add, dotProduct_add, add_dotProduct, hsymm]
  ring

/-- **Traits selected one by one**: with a diagonal matrix, mismatches add over the traits. -/
theorem mismatch_diagonal [DecidableEq D] (q x : D → ℝ) :
    mismatch (diagonal q) x = ∑ d, q d * x d ^ 2 / 2 := by
  simp only [mismatch, dotProduct, mulVec_diagonal, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The mismatch of a transformed deviation `M x` is that of `x` for the matrix `Mᵀ Q M`. -/
theorem mismatch_mulVec {K : Type*} [Fintype K] (Q : Matrix D D ℝ) (M : Matrix D K ℝ) (x : K → ℝ) :
    mismatch Q (M *ᵥ x) = mismatch (Mᵀ * Q * M) x := by
  simp only [mismatch]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

/-! ## The Gaussian -/

/-- The Gaussian function of a deviation `x`: `exp(-xᵀ Q x / 2)`. -/
noncomputable def gaussian (Q : Matrix D D ℝ) (x : D → ℝ) : ℝ := Real.exp (-mismatch Q x)

/-- A Gaussian is positive. -/
theorem gaussian_pos (Q : Matrix D D ℝ) (x : D → ℝ) : 0 < gaussian Q x := Real.exp_pos _

/-- A Gaussian is `1` when nothing deviates. -/
@[simp] theorem gaussian_zero (Q : Matrix D D ℝ) : gaussian Q 0 = 1 := by simp [gaussian]

/-- A Gaussian is at most `1` when `Q` is positive semidefinite. -/
theorem gaussian_le_one {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) (x : D → ℝ) : gaussian Q x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mismatch_nonneg hQ x))

/-- A Gaussian is below `1` for every deviation when `Q` is positive definite. -/
theorem gaussian_lt_one {Q : Matrix D D ℝ} (hQ : Q.PosDef) {x : D → ℝ} (hx : x ≠ 0) :
    gaussian Q x < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mismatch_pos hQ hx))

/-- A Gaussian is symmetric. -/
@[simp] theorem gaussian_neg (Q : Matrix D D ℝ) (x : D → ℝ) : gaussian Q (-x) = gaussian Q x := by
  rw [gaussian, mismatch_neg, gaussian]

/-- The product of two Gaussians of the same deviation is a Gaussian. -/
theorem gaussian_mul (Q R : Matrix D D ℝ) (x : D → ℝ) :
    gaussian Q x * gaussian R x = gaussian (Q + R) x := by
  rw [gaussian, gaussian, gaussian, ← Real.exp_add, mismatch_add_matrix, neg_add]

/-- The ratio of two Gaussians of the same deviation. -/
theorem gaussian_div (Q R : Matrix D D ℝ) (x : D → ℝ) :
    gaussian Q x / gaussian R x = gaussian (Q - R) x := by
  rw [div_eq_iff (gaussian_pos R x).ne', gaussian_mul, sub_add_cancel]

/-- A Gaussian is a continuous function. -/
theorem continuous_gaussian (Q : Matrix D D ℝ) : Continuous (gaussian Q) := by
  unfold gaussian mismatch
  fun_prop

/-! ## Widths -/

section Width

variable [DecidableEq D]

/-- The scalar product of `Q v` and `Q⁻¹ w` is that of `v` and `w`. -/
theorem mulVec_dotProduct_inv_mulVec {Q : Matrix D D ℝ} (hQ : Q.PosDef) (v w : D → ℝ) :
    (Q *ᵥ v) ⬝ᵥ (Q⁻¹ *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hQ.isHermitian.isSymm,
    mulVec_mulVec, nonsing_inv_mul _ hQ.det_pos.ne'.isUnit, one_mulVec]

/-- The mismatch of `Q v` for the width `Q` is that of `v` for the matrix `Q`. -/
theorem mismatch_inv_mulVec {Q : Matrix D D ℝ} (hQ : Q.PosDef) (v : D → ℝ) :
    mismatch Q⁻¹ (Q *ᵥ v) = mismatch Q v := by
  rw [mismatch, mulVec_dotProduct_inv_mulVec hQ, mismatch]

/-- Changing the width from `A` to `B` lowers the mismatch of `x` by at least the mismatch of
    `B⁻¹ x` for the difference `B - A`. -/
theorem mismatch_inv_add_le {A B : Matrix D D ℝ} (hA : A.PosDef) (hB : B.PosDef) (x : D → ℝ) :
    mismatch B⁻¹ x + mismatch (B - A) (B⁻¹ *ᵥ x) ≤ mismatch A⁻¹ x := by
  obtain ⟨p, rfl⟩ : ∃ p, x = B *ᵥ p := ⟨B⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ hB.det_pos.ne'.isUnit, one_mulVec]⟩
  have hp : B⁻¹ *ᵥ (B *ᵥ p) = p := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hB.det_pos.ne'.isUnit, one_mulVec]
  have hsplit : B *ᵥ p = A *ᵥ p + (B - A) *ᵥ p := by rw [← add_mulVec, add_sub_cancel]
  have h₁ := mismatch_nonneg hA.inv.posSemidef ((B - A) *ᵥ p)
  have h₂ : mismatch B p = mismatch A p + mismatch (B - A) p := by
    rw [← mismatch_add_matrix, add_sub_cancel]
  have h₃ : p ⬝ᵥ ((B - A) *ᵥ p) = 2 * mismatch (B - A) p := by rw [mismatch]; ring
  rw [hp, mismatch_inv_mulVec hB, hsplit, mismatch_add hA.inv.isHermitian.isSymm,
    mismatch_inv_mulVec hA, mulVec_dotProduct_inv_mulVec hA, h₂, h₃]
  linarith

/-- **The wider, the smaller the mismatch.** -/
theorem mismatch_inv_le {A B : Matrix D D ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (B - A).PosSemidef) (x : D → ℝ) : mismatch B⁻¹ x ≤ mismatch A⁻¹ x := by
  linarith [mismatch_inv_add_le hA hB x, mismatch_nonneg h (B⁻¹ *ᵥ x)]

/-- A width that is larger in every direction has a smaller mismatch for every deviation. -/
theorem mismatch_inv_lt {A B : Matrix D D ℝ} (hA : A.PosDef) (hB : B.PosDef) (h : (B - A).PosDef)
    {x : D → ℝ} (hx : x ≠ 0) : mismatch B⁻¹ x < mismatch A⁻¹ x := by
  have hne : B⁻¹ *ᵥ x ≠ 0 := fun h0 => hx <| by
    rw [← one_mulVec x, ← mul_nonsing_inv _ hB.det_pos.ne'.isUnit, ← mulVec_mulVec, h0, mulVec_zero]
  linarith [mismatch_inv_add_le hA hB x, mismatch_pos h hne]

open scoped MatrixOrder in
/-- A positive definite matrix is the square of a symmetric invertible one. -/
theorem exists_symm_mul_self {Q : Matrix D D ℝ} (hQ : Q.PosDef) :
    ∃ S : Matrix D D ℝ, S.det ≠ 0 ∧ Sᵀ = S ∧ S * S = Q := by
  have hS : CFC.sqrt Q * CFC.sqrt Q = Q :=
    CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef)
  exact ⟨CFC.sqrt Q, fun h => hQ.det_pos.ne' (by rw [← hS, det_mul, h, zero_mul]),
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm, hS⟩

/-- **Two widths have axes in common**: combinations of traits, the columns of `T`, along which the
    width `A` is `1` and the width `B` is `b d`. -/
theorem exists_common_axes {A B : Matrix D D ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix D D ℝ) (b : D → ℝ), T.det ≠ 0 ∧ (∀ d, 0 < b d) ∧ A = T * Tᵀ ∧
      B = T * diagonal b * Tᵀ := by
  obtain ⟨S, hS, hsymm, hSS⟩ := exists_symm_mul_self hA
  have hU := hS.isUnit
  -- The width `B` in the coordinates in which `A` is the identity.
  obtain ⟨C, hCdef⟩ : ∃ C, C = S⁻¹ * B * S⁻¹ := ⟨_, rfl⟩
  have hC : C.PosDef := by
    have hinj : Function.Injective S⁻¹.mulVec := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_nonsing_inv]; exact hU.ringInverse))
    have h := hB.conjTranspose_mul_mul_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hsymm, ← hCdef] at h
  have hBC : B = S * C * S := by
    rw [hCdef, Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc S, mul_nonsing_inv _ hU, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.mul_one]
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix D D ℝ, U = hC.isHermitian.eigenvectorUnitary := ⟨_, rfl⟩
  have hstar : (star hC.isHermitian.eigenvectorUnitary : Matrix D D ℝ) = Uᵀ := by
    rw [← hUdef, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    rw [← hstar, hUdef]
    exact Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hspec : C = U * diagonal hC.isHermitian.eigenvalues * Uᵀ := by
    have h := hC.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, hstar, ← hUdef] at h
  refine ⟨S * U, hC.isHermitian.eigenvalues, ?_, fun d => hC.eigenvalues_pos d, ?_, ?_⟩
  · rw [det_mul]
    refine mul_ne_zero hS fun h => ?_
    have := congrArg Matrix.det hUU
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  · rw [transpose_mul, hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hSS]
  · rw [hBC, transpose_mul, hsymm]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]

/-- The mismatch along axes: a sum of squares, each divided by the width along its axis. -/
theorem mismatch_inv_axes (T : Matrix D D ℝ) {b : D → ℝ} (hb : ∀ d, 0 < b d) (x : D → ℝ) :
    mismatch (T * diagonal b * Tᵀ)⁻¹ x = (∑ d, (T⁻¹ *ᵥ x) d ^ 2 / b d) / 2 := by
  have hinv : (diagonal b)⁻¹ = diagonal fun d => (b d)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun d => mul_inv_cancel₀ (hb d).ne')
  rw [mismatch, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv, ← mulVec_mulVec, ← mulVec_mulVec,
    ← transpose_nonsing_inv, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

end Width

/-! ## Normally distributed traits -/

section Normal

variable [DecidableEq D]

/-- **The integral of a Gaussian** over all the trait vectors: `√(2π)ⁿ / √(det Q)`, for `n`
    traits. -/
theorem integral_gaussian_eq {Q : Matrix D D ℝ} (hQ : Q.PosDef) :
    ∫ x : D → ℝ, gaussian Q x = √(2 * Real.pi) ^ Fintype.card D / √Q.det := by
  obtain ⟨S, hdet0, hsymm, hSS⟩ := exists_symm_mul_self hQ
  have habs : |S.det| = √Q.det := by rw [← hSS, det_mul, Real.sqrt_mul_self_eq_abs]
  -- In the coordinates `y = S x`, the Gaussian is a product of standard ones.
  have hform : ∀ x : D → ℝ, gaussian Q x =
      ∏ d, Real.exp (-(1 / 2) * (S.mulVecLin x) d ^ 2) := fun x => by
    rw [← Real.exp_sum, gaussian, mismatch, ← hSS, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hsymm]
    congr 1
    simp only [dotProduct, mulVecLin_apply, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0
  have hmeas : Measurable fun y : D → ℝ => ∏ d, Real.exp (-(1 / 2) * y d ^ 2) := by fun_prop
  have h1 := integral_map (μ := (volume : Measure (D → ℝ))) (φ := S.mulVecLin)
    (S.mulVecLin.continuous_of_finiteDimensional.aemeasurable) hmeas.aestronglyMeasurable
  simp only [hform]
  rw [← h1, hmap, integral_smul_measure,
    integral_fintype_prod_volume_eq_prod (f := fun (_ : D) y => Real.exp (-(1 / 2) * y ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, habs, smul_eq_mul,
    show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  ring

/-- The normal density of trait vectors, with mean `0` and covariance matrix `V`. -/
noncomputable def normalDensity (V : Matrix D D ℝ) (y : D → ℝ) : ℝ :=
  (√(2 * Real.pi) ^ Fintype.card D * √V.det)⁻¹ * gaussian V⁻¹ y

/-- A normal density is never negative. -/
theorem normalDensity_nonneg (V : Matrix D D ℝ) (y : D → ℝ) : 0 ≤ normalDensity V y :=
  mul_nonneg (by positivity) (gaussian_pos _ _).le

/-- A normal density is continuous. -/
theorem continuous_normalDensity (V : Matrix D D ℝ) : Continuous (normalDensity V) :=
  continuous_const.mul (continuous_gaussian _)

/-- The normal density integrates to `1`. -/
theorem integral_normalDensity {V : Matrix D D ℝ} (hV : V.PosDef) :
    ∫ y : D → ℝ, normalDensity V y = 1 := by
  have hdet := hV.det_pos
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  simp only [normalDensity]
  rw [integral_const_mul, integral_gaussian_eq hV.inv, det_nonsing_inv, Ring.inverse_eq_inv',
    Real.sqrt_inv]
  have : √V.det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  field_simp

/-- With a diagonal covariance matrix, the normal density of a trait vector is the product of the
    normal densities of its traits. -/
theorem normalDensity_diagonal {v : D → NNReal} (hv : ∀ d, v d ≠ 0) (y : D → ℝ) :
    normalDensity (diagonal fun d => (v d : ℝ)) y = ∏ d, gaussianPDFReal 0 (v d) (y d) := by
  have hinv : (diagonal fun d => (v d : ℝ))⁻¹ = diagonal fun d => (v d : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun d => mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (hv d)))
  simp only [normalDensity, gaussian, hinv, mismatch_diagonal, det_diagonal,
    gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    have hsqrt : √(∏ d, (v d : ℝ)) = ∏ d, √(v d : ℝ) := by
      simp only [Real.sqrt_eq_rpow]
      exact (Real.finsetProd_rpow _ _ (fun d _ => (v d).2) _).symm
    simp only [hsqrt, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have := NNReal.coe_ne_zero.mpr (hv d)
    field_simp

/-- The standard normal density is the product of the standard normal densities of the
    factors. -/
theorem normalDensity_one (u : D → ℝ) : normalDensity 1 u = ∏ d, gaussianPDFReal 0 1 (u d) := by
  simpa using normalDensity_diagonal (v := fun _ : D => 1) (fun _ => one_ne_zero) u

/-- Normal traits of covariance matrix `S Sᵀ` are `S u`, for independent standard normal factors
    `u`. -/
theorem integral_mul_normalDensity {S : Matrix D D ℝ} (hS : S.det ≠ 0) {f : (D → ℝ) → ℝ}
    (hf : Measurable f) :
    ∫ y : D → ℝ, f y * normalDensity (S * Sᵀ) y =
      ∫ u : D → ℝ, f (S *ᵥ u) * normalDensity 1 u := by
  have hU := hS.isUnit
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hS
  have h1 := integral_map (μ := (volume : Measure (D → ℝ))) (φ := S.mulVecLin)
    (S.mulVecLin.continuous_of_finiteDimensional.aemeasurable)
    (hf.mul (continuous_normalDensity (S * Sᵀ)).measurable).aestronglyMeasurable
  have hpt : ∀ u : D → ℝ,
      normalDensity (S * Sᵀ) (S *ᵥ u) = |S.det|⁻¹ * normalDensity 1 u := fun u => by
    have hmis : mismatch (S * Sᵀ)⁻¹ (S *ᵥ u) = mismatch 1 u := by
      rw [mismatch_mulVec, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (by rwa [det_transpose]), Matrix.one_mul, nonsing_inv_mul _ hU]
    simp only [normalDensity, gaussian, hmis, det_mul, det_transpose, Real.sqrt_mul_self_eq_abs,
      det_one, Real.sqrt_one, mul_one, mul_inv, inv_one]
    ring
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    smul_eq_mul] at h1
  have h2 : ∀ u, f (S.mulVecLin u) * normalDensity (S * Sᵀ) (S.mulVecLin u) =
      |S.det|⁻¹ * (f (S *ᵥ u) * normalDensity 1 u) := fun u => by
    rw [mulVecLin_apply, hpt]
    ring
  refine mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr hS)) ?_
  rw [← integral_const_mul |S.det|⁻¹ fun u => f (S *ᵥ u) * normalDensity 1 u]
  exact h1.trans (integral_congr_ae (ae_of_all _ h2))

variable {F : Type*} [Fintype F]

omit [Fintype D] [DecidableEq D] in
/-- Variation widens a positive definite matrix. -/
theorem posDef_add_mul_transpose {A : Matrix D D ℝ} (hA : A.PosDef) (M : Matrix D F ℝ) :
    (A + M * Mᵀ).PosDef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact hA.add_posSemidef h

variable [DecidableEq F]

/-- **Completing the square**: the mismatch of `x - M u` for the width `A`, plus that of the
    factors `u`, is the mismatch of `x` for the width `A + M Mᵀ`, plus that of the distance from
    `u` to a point that depends on `x`. -/
theorem mismatch_sub_mulVec_add_mismatch {A : Matrix D D ℝ} (hA : A.PosDef) (M : Matrix D F ℝ)
    (x : D → ℝ) (u : F → ℝ) :
    mismatch A⁻¹ (x - M *ᵥ u) + mismatch 1 u =
      mismatch (A + M * Mᵀ)⁻¹ x +
        mismatch (1 + Mᵀ * A⁻¹ * M) (u - Mᵀ *ᵥ ((A + M * Mᵀ)⁻¹ *ᵥ x)) := by
  have hC := posDef_add_mul_transpose hA M
  obtain ⟨p, hp⟩ : ∃ p, p = (A + M * Mᵀ)⁻¹ *ᵥ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u - Mᵀ *ᵥ p := ⟨_, rfl⟩
  have hx : x = (A + M * Mᵀ) *ᵥ p := by
    rw [hp, mulVec_mulVec, mul_nonsing_inv _ hC.det_pos.ne'.isUnit, one_mulVec]
  have hu : u = Mᵀ *ᵥ p + w := by rw [hw]; abel
  have hxu : x - M *ᵥ u = A *ᵥ p + -(M *ᵥ w) := by
    rw [hx, hu, add_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have hcross : p ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ p) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
  have hself : mismatch (M * Mᵀ) p = mismatch 1 (Mᵀ *ᵥ p) := by
    rw [mismatch_mulVec, transpose_transpose, Matrix.mul_one]
  rw [← hp, ← hw, hxu, mismatch_add hA.inv.isHermitian.isSymm, mismatch_inv_mulVec hA,
    mulVec_dotProduct_inv_mulVec hA, mismatch_neg, dotProduct_neg, hcross, mismatch_mulVec]
  conv_lhs => rw [hu]
  conv_rhs => rw [hx]
  rw [mismatch_add (Matrix.transpose_one : (1 : Matrix F F ℝ)ᵀ = 1), mismatch_inv_mulVec hC,
    mismatch_add_matrix, mismatch_add_matrix, hself, one_mulVec]
  ring

/-- The average of a Gaussian of width `A` around `x`, over the traits `M u` for independent
    standard normal factors `u`. -/
theorem integral_gaussian_mulVec {A : Matrix D D ℝ} (hA : A.PosDef) (M : Matrix D F ℝ)
    (x : D → ℝ) :
    ∫ u : F → ℝ, gaussian A⁻¹ (x - M *ᵥ u) * normalDensity 1 u =
      √(A.det / (A + M * Mᵀ).det) * gaussian (A + M * Mᵀ)⁻¹ x := by
  have hC := posDef_add_mul_transpose hA M
  have hdA := hA.det_pos
  have hB : (1 + Mᵀ * A⁻¹ * M).PosDef := by
    have h := hA.inv.posSemidef.conjTranspose_mul_mul_same M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.PosDef.one.add_posSemidef h
  have hdet : (1 + Mᵀ * A⁻¹ * M).det = (A + M * Mᵀ).det / A.det := by
    have h : A + M * Mᵀ = A * (1 + A⁻¹ * M * Mᵀ) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hdA.ne'.isUnit, Matrix.one_mul]
    rw [h, det_mul, mul_div_cancel_left₀ _ hdA.ne', Matrix.mul_assoc, det_one_add_mul_comm]
  have hprod : ∀ u : F → ℝ, gaussian A⁻¹ (x - M *ᵥ u) * normalDensity 1 u =
      (√(2 * Real.pi) ^ Fintype.card F)⁻¹ * gaussian (A + M * Mᵀ)⁻¹ x *
        gaussian (1 + Mᵀ * A⁻¹ * M) (u - Mᵀ *ᵥ ((A + M * Mᵀ)⁻¹ *ᵥ x)) := fun u => by
    have h := mismatch_sub_mulVec_add_mismatch hA M x u
    simp only [normalDensity, gaussian, inv_one, det_one, Real.sqrt_one, mul_one]
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    linarith
  simp only [hprod]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u => gaussian (1 + Mᵀ * A⁻¹ * M) u)
      (Mᵀ *ᵥ ((A + M * Mᵀ)⁻¹ *ᵥ x)),
    integral_gaussian_eq hB, hdet, Real.sqrt_div hC.det_pos.le, Real.sqrt_div hdA.le]
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h2 : √(A + M * Mᵀ).det ≠ 0 := (Real.sqrt_pos.mpr hC.det_pos).ne'
  field_simp

/-- **Widths add** (Lande 1979). The average of a Gaussian of width `A` around `x`, over normally
    distributed traits with mean `0` and covariance matrix `V`, is `√(det A / det (A + V))` times
    the Gaussian of width `A + V`. Read as selection of width `A` around the optimum `x`, it is
    the mean fitness of the population: variance widens the fitness function that the mean sees,
    and lowers its peak. -/
theorem integral_gaussian_normal {A V : Matrix D D ℝ} (hA : A.PosDef) (hV : V.PosDef)
    (x : D → ℝ) :
    ∫ y : D → ℝ, gaussian A⁻¹ (x - y) * normalDensity V y =
      √(A.det / (A + V).det) * gaussian (A + V)⁻¹ x := by
  obtain ⟨S, hS, hsymm, rfl⟩ := exists_symm_mul_self hV
  have h := integral_mul_normalDensity hS (f := fun y => gaussian A⁻¹ (x - y))
    ((continuous_gaussian _).comp (continuous_const.sub continuous_id)).measurable
  rw [hsymm] at h
  rw [h, integral_gaussian_mulVec hA, hsymm]

/-- The distribution of traits that depend linearly on independent standard normal factors `u`, as
    `M u`: normal, with mean `0` and covariance matrix `M Mᵀ`. Without variation, `M = 0`. -/
noncomputable def normalTraits (M : Matrix D F ℝ) : Measure (D → ℝ) :=
  (volume.withDensity fun u : F → ℝ => ENNReal.ofReal (normalDensity 1 u)).map (M *ᵥ ·)

omit [DecidableEq D] [DecidableEq F] in
private theorem measurable_mulVec (M : Matrix D F ℝ) : Measurable (M *ᵥ ·) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

omit [DecidableEq D] in
/-- An average over normal traits is an average over their factors. -/
theorem integral_normalTraits {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : Matrix D F ℝ) {f : (D → ℝ) → G} (hf : Continuous f) :
    ∫ y, f y ∂(normalTraits M) = ∫ u : F → ℝ, normalDensity 1 u • f (M *ᵥ u) := by
  rw [normalTraits, integral_map (measurable_mulVec M).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_normalDensity 1).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (normalDensity_nonneg _ _)]

omit [DecidableEq D] in
/-- The distribution of normal traits has mass `1`. -/
instance isProbabilityMeasure_normalTraits (M : Matrix D F ℝ) :
    IsProbabilityMeasure (normalTraits M) := by
  have h : ∫⁻ u : F → ℝ, ENNReal.ofReal (normalDensity 1 u) = 1 := by
    have hint : Integrable (normalDensity (1 : Matrix F F ℝ)) := by
      by_contra hne
      have := integral_normalDensity (Matrix.PosDef.one (n := F) (R := ℝ))
      rw [integral_undef hne] at this
      exact zero_ne_one this
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (normalDensity_nonneg 1)),
      integral_normalDensity Matrix.PosDef.one, ENNReal.ofReal_one]
  constructor
  rw [normalTraits, Measure.map_apply (measurable_mulVec M) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h]

/-- **Widths add over any variation.** The average of a Gaussian of width `A` over normal traits
    with covariance matrix `M Mᵀ`, which may be missing along some directions. -/
theorem integral_gaussian_normalTraits {A : Matrix D D ℝ} (hA : A.PosDef) (M : Matrix D F ℝ)
    (x : D → ℝ) :
    ∫ y, gaussian A⁻¹ (x - y) ∂(normalTraits M) =
      √(A.det / (A + M * Mᵀ).det) * gaussian (A + M * Mᵀ)⁻¹ x := by
  rw [integral_normalTraits M (f := fun y => gaussian A⁻¹ (x - y))
    ((continuous_gaussian _).comp (continuous_const.sub continuous_id)),
    ← integral_gaussian_mulVec hA M x]
  simp only [smul_eq_mul, mul_comm]

/-- The characteristic function of independent standard normal factors. -/
private theorem integral_normalDensity_smul_cexp (b : F → ℝ) :
    ∫ u : F → ℝ, normalDensity 1 u • Complex.exp ((b ⬝ᵥ u : ℝ) * Complex.I) =
      Complex.exp (-(b ⬝ᵥ b : ℝ) / 2) := by
  have hpt : ∀ u : F → ℝ, normalDensity 1 u • Complex.exp ((b ⬝ᵥ u : ℝ) * Complex.I) =
      ∏ d, gaussianPDFReal 0 1 (u d) • Complex.exp (b d * u d * Complex.I) := fun u => by
    simp only [normalDensity_one, dotProduct, Complex.real_smul, Finset.prod_mul_distrib,
      ← Complex.exp_sum, ← Finset.sum_mul]
    push_cast
    rfl
  have hone : ∀ d, ∫ x : ℝ, gaussianPDFReal 0 1 x • Complex.exp (b d * x * Complex.I) =
      Complex.exp (-(b d : ℂ) ^ 2 / 2) := fun d => by
    rw [← integral_gaussianReal_eq_integral_smul one_ne_zero, ← charFun_apply_real,
      charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp only [hpt]
  rw [integral_fintype_prod_volume_eq_prod (f := fun (d : F) (x : ℝ) =>
    gaussianPDFReal 0 1 x • Complex.exp (b d * x * Complex.I))]
  simp only [hone, ← Complex.exp_sum, dotProduct]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The characteristic function of normal traits depends on their covariance matrix alone. -/
private theorem charFunDual_normalTraits (M : Matrix D F ℝ) (L : StrongDual ℝ (D → ℝ)) :
    charFunDual (normalTraits M) L = Complex.exp (-(((fun d => L (Pi.single d 1)) ⬝ᵥ
      ((M * Mᵀ) *ᵥ fun d => L (Pi.single d 1)) : ℝ) : ℂ) / 2) := by
  obtain ⟨a, ha⟩ : ∃ a : D → ℝ, a = fun d => L (Pi.single d 1) := ⟨_, rfl⟩
  have hL : ∀ x, L x = a ⬝ᵥ x := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ha, show Pi.single d (x d) = x d • (Pi.single d 1 : D → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hdot : ∀ u, L (M *ᵥ u) = (Mᵀ *ᵥ a) ⬝ᵥ u := fun u => by
    rw [hL, dotProduct_mulVec, ← mulVec_transpose]
  rw [charFunDual_apply, integral_normalTraits M
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)), ← ha]
  simp only [hdot]
  rw [integral_normalDensity_smul_cexp, ← mulVec_mulVec, dotProduct_mulVec a, ← mulVec_transpose]

/-- **Normal traits are determined by their covariance matrix**, whatever the factors that they
    depend on. -/
theorem normalTraits_eq_of_covariance_eq {E : Type*} [Fintype E] [DecidableEq E]
    {M : Matrix D F ℝ} {M' : Matrix D E ℝ} (h : M * Mᵀ = M' * M'ᵀ) :
    normalTraits M = normalTraits M' :=
  Measure.ext_of_charFunDual (funext fun L => by
    rw [charFunDual_normalTraits, charFunDual_normalTraits, h])

end Normal
