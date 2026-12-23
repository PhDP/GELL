module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import GELL.Genetics.Quantitative.Robertson

@[expose] public section

/-!
# Multivariate quantitative genetics: the `P` and `G` matrices

Phenotypic (`P`) and additive genetic (`G`) variance–covariance matrices, the multivariate selection
differential `S_d = Cov[w, z_d] / W̄`, Lande's (1979) and Lande & Arnold's (1983) multivariate
response equation `Δz̄ = G β` (for the relative-fitness selection gradient `β` solving `P β = S`,
alongside the unnormalized absolute-fitness selection covariance `Cov[w, g] = G β_abs`), and
genetic constraints along `ker G` (Blows & Hoffmann 2005).

Selection also changes the variances and covariances of the traits within a generation, by
`P* - P = C - S Sᵀ` in any population, where `C` holds the selection differentials of the products
of deviations (`selectedPhenotypicMatrix_sub`; Lande & Arnold 1983). Between and within classes,
such as families or environments, `P` is a sum of two covariance matrices
(`phenotypicMatrix_between_add_within`).

## References

* Blows, M. W. & Hoffmann, A. A. (2005). A reassessment of genetic limits to evolutionary
  change. *Ecology* 86, 1371–1384.
* Lande, R. (1979). Quantitative genetic analysis of multivariate evolution, applied to brain:body
  size allometry. *Evolution* 33, 402–416.
* Lande, R. & Arnold, S. J. (1983). The measurement of selection on correlated characters.
  *Evolution* 37, 1210–1226.
-/

open Matrix

section General

variable {ι D : Type*} [Fintype ι] [Fintype D]

/-- Population mean vector `z̄_d = E[z_d]`. -/
noncomputable def meanVec (z : ι → D → ℝ) : D → ℝ :=
  fun d => 𝔼[fun i => z i d]

/-- Cross-covariance matrix between two trait vectors `x` and `y`. -/
noncomputable def covMatrix (x y : ι → D → ℝ) : Matrix D D ℝ :=
  fun d₁ d₂ => Cov[fun i => x i d₁, fun i => y i d₂]

/-- Phenotypic variance–covariance matrix `P`. -/
noncomputable abbrev phenotypicMatrix (z : ι → D → ℝ) : Matrix D D ℝ :=
  covMatrix z z

/-- Additive genetic variance–covariance matrix `G` for breeding-value vector `g`. -/
noncomputable abbrev geneticMatrix (g : ι → D → ℝ) : Matrix D D ℝ :=
  covMatrix g g

/-- Multivariate phenotypic selection differential vector `S_d = Cov[w, z_d] / W̄`
    (Lande 1979; Lande & Arnold 1983). -/
noncomputable def selectionDifferentialVec (w : ι → ℝ) (z : ι → D → ℝ) : D → ℝ :=
  fun d => selectionDifferential w (fun i => z i d)

omit [Fintype D] in
/-- Swapping the two sets of traits transposes their covariance matrix. -/
theorem covMatrix_transpose (x y : ι → D → ℝ) : (covMatrix x y)ᵀ = covMatrix y x := by
  ext d₁ d₂
  simp [covMatrix, Cov_comm]

omit [Fintype D] in
/-- `P` is symmetric. -/
theorem phenotypicMatrix_isSymm (z : ι → D → ℝ) : (phenotypicMatrix z).IsSymm :=
  covMatrix_transpose z z

/-- Covariance of any scalar trait `f` with a linear combination `∑ v_d y_d`. -/
theorem Cov_linearCombination (f : ι → ℝ) (v : D → ℝ) (y : ι → D → ℝ) :
    Cov[f, fun i => ∑ d, v d * y i d] = ∑ d, v d * Cov[f, fun i => y i d] := by
  rw [Cov_finsetSum_right]
  exact Finset.sum_congr rfl fun d _ => Cov_const_mul_right f (v d) (fun i => y i d)

/-- Quadratic form `vᵀ P v = Var[∑ v_d z_d]`. -/
theorem dotProduct_mulVec_phenotypicMatrix (z : ι → D → ℝ) (v : D → ℝ) :
    dotProduct v ((phenotypicMatrix z).mulVec v) = Var[fun i => ∑ d, v d * z i d] := by
  rw [← Cov_self, Cov_linearCombination]
  simp only [dotProduct, mulVec, phenotypicMatrix, covMatrix]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Cov_comm, Cov_linearCombination]
  congr 1
  exact Finset.sum_congr rfl fun d₂ _ => by rw [Cov_comm]; ring

/-- `P` (and `G`) are positive semidefinite. -/
theorem phenotypicMatrix_posSemidef (z : ι → D → ℝ) : (phenotypicMatrix z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact phenotypicMatrix_isSymm z
  · rw [star_trivial, dotProduct_mulVec_phenotypicMatrix]
    exact Var_nonneg _

/-- `G v = 0` iff the composite trait `∑ v_d g_d` has zero additive genetic variance
    (Blows & Hoffmann 2005). -/
theorem mulVec_geneticMatrix_eq_zero_iff (g : ι → D → ℝ) (v : D → ℝ) :
    (geneticMatrix g).mulVec v = 0 ↔ Var[fun i => ∑ d, v d * g i d] = 0 := by
  constructor
  · intro h0
    rw [← dotProduct_mulVec_phenotypicMatrix, h0, dotProduct_zero]
  · intro hVar
    funext d₁
    simp only [Pi.zero_apply, mulVec, dotProduct, geneticMatrix, covMatrix]
    have hlin : (∑ d₂, Cov[fun i => g i d₁, fun i => g i d₂] * v d₂) =
        Cov[fun i => g i d₁, fun i => ∑ d₂, v d₂ * g i d₂] := by
      rw [Cov_linearCombination]
      exact Finset.sum_congr rfl fun d₂ _ => mul_comm _ _
    rw [hlin]
    exact Cov_eq_zero_of_Var_eq_zero _ hVar

omit [Fintype D] in
/-- For a shared genetic predictor `x`, every trait's breeding residual is uncorrelated with every
    trait's breeding value: `Cov[z_{d₁} - g_{d₁}, g_{d₂}] = 0`. -/
theorem Cov_breedingResidual_breedingValue_cross (x : ι → ℝ) (z : ι → D → ℝ) (d₁ d₂ : D) :
    Cov[breedingResidual x (fun i => z i d₁), breedingValue x (fun i => z i d₂)] = 0 := by
  rw [Cov_regressionFit_right, Cov_comm, Cov_breedingResidual, mul_zero]

omit [Fintype D] in
/-- The same for the breeding values of several traits on several predictors together. -/
theorem Cov_jointBreedingResidual_jointBreedingValue_cross {κ : Type*} [Fintype κ]
    (x : κ → ι → ℝ) (z : ι → D → ℝ) (d₁ d₂ : D) :
    Cov[jointBreedingResidual x (fun i => z i d₁), jointBreedingValue x (fun i => z i d₂)] = 0 :=
  Cov_multipleRegressionResidual_linearFit x _ _ _

/-- Unnormalized selection covariance `Cov[w, g] = G β_abs` for arbitrary fitness `w`
    (Lande & Arnold 1983), where `β_abs` is the absolute-fitness regression gradient
    (`P β_abs = Cov[w, z]`), `B * P = G` is the linear regression of `g` on `z` (which equals
    `Cov[g, z]` when `Cov[z - g, g] = 0`), and the regression residuals `g - B z` are uncorrelated
    with `w` (requiring linear `E[g | z]` and no unmeasured genetically correlated traits under
    selection). -/
theorem lande_arnold_nonlinear_cov (w : ι → ℝ) (β_abs : D → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ)
    (hβ : (phenotypicMatrix z).mulVec β_abs = fun k => Cov[w, fun i => z i k])
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) (d : D) :
    Cov[w, fun i => g i d] = ((geneticMatrix g).mulVec β_abs) d := by
  have hg_split : (fun i => g i d) =
      fun i => (g i d - ∑ k, B d k * z i k) + ∑ k, B d k * z i k := by
    funext i; ring
  rw [hg_split, Cov_add_right', hres d, zero_add, Cov_linearCombination]
  have hS : ∀ k, Cov[w, fun i => z i k] = ((phenotypicMatrix z).mulVec β_abs) k :=
    fun k => (congrFun hβ k).symm
  simp_rw [hS]
  change (B.mulVec ((phenotypicMatrix z).mulVec β_abs)) d = _
  rw [mulVec_mulVec, hBP]

/-- Lande & Arnold's (1983) multivariate breeder's equation: the selection differential of the
    breeding values is `Δz̄ = Cov[w, g] / W̄ = G β` for arbitrary fitness `w`, where `β` is the
    standard relative-fitness selection gradient solving `P β = S` (`S_k = Cov[w, z_k] / W̄`), `B *
    P = G` (the linear regression of `g` on `z` when `Cov[z - g, g] = 0`), and `Cov[w, g - B z] = 0`
    (requiring linear `E[g | z]` and no unmeasured genetically correlated traits under selection).
    Biologically requires `0 < E[w]`. -/
theorem lande_arnold_nonlinear_response (w : ι → ℝ) (β : D → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ)
    (hβ : (phenotypicMatrix z).mulVec β = selectionDifferentialVec w z)
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) :
    selectionDifferentialVec w g = (geneticMatrix g).mulVec β := by
  funext d
  change (1 / 𝔼[w]) * Cov[w, fun i => g i d] = _
  rcases eq_or_ne 𝔼[w] 0 with h0 | hw
  · -- No descendants: the selection differential is `0`, and so is `G β = B (P β)`.
    have hS : (phenotypicMatrix z).mulVec β = 0 := by
      rw [hβ]
      funext k
      simp [selectionDifferentialVec, selectionDifferential, h0]
    rw [h0, div_zero, zero_mul, ← hBP, ← mulVec_mulVec, hS, mulVec_zero]
    rfl
  · -- The absolute-fitness gradient is mean fitness times the relative-fitness gradient.
    have habs : (phenotypicMatrix z).mulVec (𝔼[w] • β) = fun k => Cov[w, fun i => z i k] := by
      rw [mulVec_smul, hβ]
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, selectionDifferentialVec, selectionDifferential]
      field_simp
    rw [lande_arnold_nonlinear_cov w (𝔼[w] • β) z g B habs hBP hres d, mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
    field_simp

/-- Unnormalized selection covariance `Cov[w, g_d] = (G β_abs)_d` under linear absolute fitness
    `w = w₀ + ∑ β_abs_k z_k` when cross-trait residuals `z - g` are uncorrelated with `g`
    (Lande 1979). -/
theorem multivariate_lande_cov (w₀ : ℝ) (β_abs : D → ℝ) (z g : ι → D → ℝ)
    (horth : ∀ d₁ d₂, Cov[fun i => z i d₁ - g i d₁, fun i => g i d₂] = 0) (d : D) :
    Cov[fun i => w₀ + ∑ k, β_abs k * z i k, fun i => g i d] =
      ((geneticMatrix g).mulVec β_abs) d := by
  rw [Cov_add_left', Cov_const_left, zero_add, Cov_comm, Cov_linearCombination]
  simp only [mulVec, dotProduct, geneticMatrix, covMatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hzg : Cov[fun i => g i d, fun i => z i k] = Cov[fun i => g i d, fun i => g i k] := by
    have hz : (fun i => z i k) = fun i => (z i k - g i k) + g i k := by funext i; ring
    rw [hz, Cov_add_right', Cov_comm _ (fun i => z i k - g i k), horth k d, zero_add]
  rw [hzg]
  ring

/-- Linear absolute fitness on a vector of traits: `w = w₀ + ∑ β_abs_k z_k`. -/
def linearFitness (w₀ : ℝ) (β_abs : D → ℝ) (z : ι → D → ℝ) : ι → ℝ :=
  fun i => w₀ + ∑ k, β_abs k * z i k

/-- The breeding values of every trait on a shared genetic predictor `x`. -/
noncomputable def breedingValues (x : ι → ℝ) (z : ι → D → ℝ) : ι → D → ℝ :=
  fun i d => breedingValue x (fun j => z j d) i

/-- The breeding values of every trait on several predictors together, such as the dosages of every
    allele at every locus (`genomeDosages`). -/
noncomputable def jointBreedingValues {κ : Type*} [Fintype κ] (x : κ → ι → ℝ) (z : ι → D → ℝ) :
    ι → D → ℝ :=
  fun i d => jointBreedingValue x (fun j => z j d) i

/-- Lande's (1979) multivariate response equation `Δz̄ = Cov[w, g] / W̄ = G β` under linear
    absolute fitness `w = w₀ + ∑ β_abs_k z_k`, where `β = β_abs / W̄` is the relative-fitness
    selection gradient and cross-trait residuals `z - g` are uncorrelated with `g`. Biologically
    requires `0 < E[w]`. -/
theorem multivariate_lande_response (w₀ : ℝ) (β_abs : D → ℝ) (z g : ι → D → ℝ)
    (horth : ∀ d₁ d₂, Cov[fun i => z i d₁ - g i d₁, fun i => g i d₂] = 0) :
    selectionDifferentialVec (linearFitness w₀ β_abs z) g =
      (geneticMatrix g).mulVec (fun k => β_abs k / 𝔼[linearFitness w₀ β_abs z]) := by
  funext d
  unfold selectionDifferentialVec selectionDifferential linearFitness
  rw [multivariate_lande_cov w₀ β_abs z g horth d]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Connecting `robertsonTheorem` directly to Lande's (1979) multivariate response `G β`: for a
    shared genetic predictor `x` and linear absolute fitness `w = w₀ + ∑ β_abs_k z_k`, the
    per-trait Robertson response equals `(G β)_d` with relative-fitness gradient
    `β = β_abs / W̄`, where `G` is the covariance matrix of the breeding values on `x`. -/
theorem robertsonTheorem_multivariate_lande (w₀ : ℝ) (β_abs : D → ℝ) (x : ι → ℝ) (z : ι → D → ℝ)
    (d : D) :
    robertsonTheorem (linearFitness w₀ β_abs z) x (fun i => z i d) =
      ((geneticMatrix (breedingValues x z)).mulVec
        (fun k => β_abs k / 𝔼[linearFitness w₀ β_abs z])) d :=
  congrFun (multivariate_lande_response w₀ β_abs z (breedingValues x z)
    fun d₁ d₂ => Cov_breedingResidual_breedingValue_cross x z d₁ d₂) d

/-- The same with the breeding values on several predictors together: the response `G β` of any
    number of traits that share any number of loci, linked or not. -/
theorem robertsonTheoremMulti_multivariate_lande {κ : Type*} [Fintype κ] (w₀ : ℝ) (β_abs : D → ℝ)
    (x : κ → ι → ℝ) (z : ι → D → ℝ) (d : D) :
    robertsonTheoremMulti (linearFitness w₀ β_abs z) x (fun i => z i d) =
      ((geneticMatrix (jointBreedingValues x z)).mulVec
        (fun k => β_abs k / 𝔼[linearFitness w₀ β_abs z])) d :=
  congrFun (multivariate_lande_response w₀ β_abs z (jointBreedingValues x z)
    fun d₁ d₂ => Cov_jointBreedingResidual_jointBreedingValue_cross x z d₁ d₂) d

omit [Fintype D] in
/-- **One predictor gives a `G` of rank one**: when a single pleiotropic locus affects all the
    traits, with the average effects `α`, `G = Var[x] α αᵀ`. Traits can then respond to selection
    only along `α`. -/
theorem geneticMatrix_breedingValues (x : ι → ℝ) (z : ι → D → ℝ) :
    geneticMatrix (breedingValues x z) =
      Var[x] • vecMulVec (fun d => regressionSlope x fun i => z i d)
        fun d => regressionSlope x fun i => z i d := by
  ext d₁ d₂
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp only [covMatrix, breedingValues]
  rw [Cov_regressionFit_right, Cov_comm, Cov_regressionFit_right, Cov_self]
  ring

/-- `βᵀ (G β) ≥ 0`: the evolutionary response `G β` never makes an obtuse angle with the
    relative-fitness selection gradient `β` (and likewise for the absolute-fitness gradient
    `β_abs` and selection covariance `G β_abs`), so selection does not decrease mean fitness to
    first order (Lande 1979). -/
theorem selection_dot_response_nonneg (g : ι → D → ℝ) (β : D → ℝ) :
    0 ≤ dotProduct β ((geneticMatrix g).mulVec β) := by
  simpa using (phenotypicMatrix_posSemidef g).dotProduct_mulVec_nonneg β

end General

/-! ## The structure of `P` and `G`, and selection on any set of traits -/

section Structure

variable {ι D : Type*} [Fintype ι] [Fintype D]

omit [Fintype D] in
/-- The trait variances lie on the diagonal of `P`. -/
theorem phenotypicMatrix_diag (z : ι → D → ℝ) (d : D) :
    phenotypicMatrix z d d = Var[fun i => z i d] :=
  Cov_self _

omit [Fintype D] in
/-- `G` is symmetric. -/
theorem geneticMatrix_isSymm (g : ι → D → ℝ) : (geneticMatrix g).IsSymm :=
  covMatrix_transpose g g

omit [Fintype D] in
/-- Covariance matrices are additive in the first set of traits. -/
theorem covMatrix_add_left (x x' y : ι → D → ℝ) :
    covMatrix (x + x') y = covMatrix x y + covMatrix x' y := by
  ext d₁ d₂
  exact Cov_add_left' _ _ _

omit [Fintype D] in
/-- Covariance matrices are additive in the second set of traits. -/
theorem covMatrix_add_right (x y y' : ι → D → ℝ) :
    covMatrix x (y + y') = covMatrix x y + covMatrix x y' := by
  ext d₁ d₂
  exact Cov_add_right' _ _ _

omit [Fintype D] in
/-- For phenotypes `z = g + e`, `P = G + E + C + Cᵀ`, where `E = Cov[e, e]` is the environmental
    matrix and `C = Cov[g, e]` the genotype–environment covariance matrix. -/
theorem phenotypicMatrix_add (g e : ι → D → ℝ) :
    phenotypicMatrix (g + e) =
      geneticMatrix g + covMatrix e e + covMatrix g e + (covMatrix g e)ᵀ := by
  simp only [phenotypicMatrix, geneticMatrix, covMatrix_add_left, covMatrix_add_right,
    covMatrix_transpose]
  abel

omit [Fintype D] in
/-- Without genotype–environment covariance, `P = G + E`. -/
theorem phenotypicMatrix_add_of_uncorrelated (g e : ι → D → ℝ)
    (h : ∀ d₁ d₂, Cov[fun i => g i d₁, fun i => e i d₂] = 0) :
    phenotypicMatrix (g + e) = geneticMatrix g + covMatrix e e := by
  have hC : covMatrix g e = 0 := by
    ext d₁ d₂
    exact h d₁ d₂
  rw [phenotypicMatrix_add, hC, transpose_zero, add_zero, add_zero]

/-- `G ≤ P` in the Loewner order: when `z = g + e` with no genotype–environment covariance,
    `P - G` is positive semidefinite, so that no composite trait `∑ v_d z_d` has more additive
    genetic variance than phenotypic variance. -/
theorem phenotypicMatrix_sub_geneticMatrix_posSemidef (g e : ι → D → ℝ)
    (h : ∀ d₁ d₂, Cov[fun i => g i d₁, fun i => e i d₂] = 0) :
    (phenotypicMatrix (g + e) - geneticMatrix g).PosSemidef := by
  rw [phenotypicMatrix_add_of_uncorrelated g e h, add_sub_cancel_left]
  exact phenotypicMatrix_posSemidef e

omit [Fintype D] in
/-- **Between and within classes, for every trait at once.** `P` is the covariance matrix of the
    class means plus that of the deviations from them, whatever the classes: families, genotypes,
    or the general environments that some individuals share. -/
theorem phenotypicMatrix_between_add_within {κ : Type*} [DecidableEq κ] (c : ι → κ)
    (z : ι → D → ℝ) :
    phenotypicMatrix z =
      phenotypicMatrix (fun i d => classMean c (fun j => z j d) i) +
        phenotypicMatrix (fun i d => z i d - classMean c (fun j => z j d) i) := by
  ext d₁ d₂
  exact Cov_eq_Cov_classMean_add c (fun i => z i d₁) fun i => z i d₂

/-- The mean of a composite trait `∑ v_d z_d` is the same combination of the trait means. -/
theorem 𝔼_linearCombination (v : D → ℝ) (z : ι → D → ℝ) :
    𝔼[fun i => ∑ d, v d * z i d] = ∑ d, v d * meanVec z d := by
  rw [𝔼_finsetSum]
  exact Finset.sum_congr rfl fun d _ => 𝔼_const_mul _ _

omit [Fintype D] in
/-- The mean vector of a sum is the sum of the mean vectors. -/
theorem meanVec_add (x y : ι → D → ℝ) : meanVec (fun i => x i + y i) = meanVec x + meanVec y := by
  funext d
  simp only [meanVec, Pi.add_apply]
  exact 𝔼_add' (fun i => x i d) (fun i => y i d)

omit [Fintype D] in
/-- The mean vector of a difference is the difference of the mean vectors. -/
theorem meanVec_sub (x y : ι → D → ℝ) : meanVec (fun i => x i - y i) = meanVec x - meanVec y := by
  funext d
  simp only [meanVec, Pi.sub_apply]
  exact 𝔼_sub' (fun i => x i d) (fun i => y i d)

omit [Fintype D] in
/-- The mean vector of individuals that all carry the same trait vector is that vector. -/
theorem meanVec_const [Nonempty ι] (v : D → ℝ) : meanVec (fun _ : ι => v) = v := by
  funext d
  exact 𝔼_const (v d)

omit [Fintype D] in
/-- The mean of linearly transformed traits is the transformed mean: `mean(M a) = M ā`. -/
theorem meanVec_mulVec {K : Type*} [Fintype K] (M : Matrix D K ℝ) (a : ι → K → ℝ) :
    meanVec (fun i => M.mulVec (a i)) = M.mulVec (meanVec a) := by
  funext d
  exact 𝔼_linearCombination (M d) a

/-- **The mean of a quadratic form** is that of the mean vector plus what the variances and
    covariances add: `𝔼[xᵀ Q x] = x̄ᵀ Q x̄ + tr(Q P)`. -/
theorem 𝔼_dotProduct_mulVec (Q : Matrix D D ℝ) (x : ι → D → ℝ) :
    𝔼[fun i => x i ⬝ᵥ (Q *ᵥ x i)] =
      meanVec x ⬝ᵥ (Q *ᵥ meanVec x) + trace (Q * phenotypicMatrix x) := by
  have hterm : ∀ d e, 𝔼[fun i => Q d e * (x i d * x i e)] =
      Q d e * (meanVec x d * meanVec x e) + Q d e * phenotypicMatrix x e d := fun d e => by
    rw [𝔼_const_mul]
    simp only [covMatrix, Cov_eq_sub, meanVec]
    rw [show (fun i => x i e * x i d) = fun i => x i d * x i e from
      funext fun i => mul_comm _ _]
    ring
  have hform : ∀ v : D → ℝ, v ⬝ᵥ (Q *ᵥ v) = ∑ d, ∑ e, Q d e * (v d * v e) := fun v => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  have htrace : trace (Q * phenotypicMatrix x) = ∑ d, ∑ e, Q d e * phenotypicMatrix x e d :=
    Finset.sum_congr rfl fun d _ => by rw [diag_apply, Matrix.mul_apply]
  simp only [hform, htrace, ← Finset.sum_add_distrib, ← hterm]
  rw [𝔼_finsetSum]
  exact Finset.sum_congr rfl fun d _ => 𝔼_finsetSum _ _

/-- The total phenotypic variance, `tr P`, is the mean squared distance of the trait vectors to
    their mean. -/
theorem trace_phenotypicMatrix (z : ι → D → ℝ) :
    trace (phenotypicMatrix z) = 𝔼[fun i => ∑ d, (z i d - meanVec z d) ^ 2] := by
  rw [𝔼_finsetSum]
  exact Finset.sum_congr rfl fun d _ => phenotypicMatrix_diag z d

/-- Cross-covariances of linearly transformed traits: `Cov[M x + c, N y + c'] = M Cov[x, y] Nᵀ`.
    Changing the measurement of the traits (units, or new composite traits) changes `P` and `G`
    to `M P Mᵀ` and `M G Mᵀ`. -/
theorem covMatrix_linear {D' : Type*} (M N : Matrix D' D ℝ) (c c' : D' → ℝ) (x y : ι → D → ℝ) :
    covMatrix (fun i => M.mulVec (x i) + c) (fun i => N.mulVec (y i) + c') =
      M * covMatrix x y * Nᵀ := by
  ext a b
  have hl : (fun i => (M.mulVec (x i) + c) a) = fun i => (∑ k, M a k * x i k) + c a := by
    funext i
    rfl
  have hr : (fun i => (N.mulVec (y i) + c') b) = fun i => (∑ l, N b l * y i l) + c' b := by
    funext i
    rfl
  change Cov[fun i => (M.mulVec (x i) + c) a, fun i => (N.mulVec (y i) + c') b] = _
  rw [hl, hr, Cov_add_left', Cov_const_left, add_zero, Cov_add_right', Cov_const_right, add_zero,
    Cov_linearCombination, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Cov_comm, Cov_linearCombination, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [covMatrix]
  rw [Cov_comm (fun i => y i l)]
  ring

/-- Cross-covariances of linearly transformed traits, without offsets:
    `Cov[M x, N y] = M Cov[x, y] Nᵀ`. -/
theorem covMatrix_mulVec {D' : Type*} (M N : Matrix D' D ℝ) (x y : ι → D → ℝ) :
    covMatrix (fun i => M.mulVec (x i)) (fun i => N.mulVec (y i)) = M * covMatrix x y * Nᵀ := by
  have h := covMatrix_linear M N 0 0 x y
  simpa only [add_zero] using h

/-- `P` of linearly transformed traits: `P(M z + c) = M P Mᵀ`. -/
theorem phenotypicMatrix_linear {D' : Type*} (M : Matrix D' D ℝ) (c : D' → ℝ)
    (z : ι → D → ℝ) :
    phenotypicMatrix (fun i => M.mulVec (z i) + c) = M * phenotypicMatrix z * Mᵀ :=
  covMatrix_linear M M c c z z

omit [Fintype D] in
/-- The vector of selection differentials depends on relative fitness only. -/
theorem selectionDifferentialVec_const_mul {k : ℝ} (hk : k ≠ 0) (w : ι → ℝ) (z : ι → D → ℝ) :
    selectionDifferentialVec (fun i => k * w i) z = selectionDifferentialVec w z :=
  funext fun _ => selectionDifferential_const_mul hk w _

/-- Selection on a composite trait `∑ v_d z_d` is the same combination of the selection
    differentials: `S(vᵀ z) = vᵀ S`. -/
theorem selectionDifferential_linearCombination (w : ι → ℝ) (v : D → ℝ) (z : ι → D → ℝ) :
    selectionDifferential w (fun i => ∑ d, v d * z i d) =
      dotProduct v (selectionDifferentialVec w z) := by
  simp only [selectionDifferential, Cov_linearCombination, Finset.mul_sum, dotProduct,
    selectionDifferentialVec]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- Selection differentials transform with the traits: `S(M z + c) = M S(z)`. -/
theorem selectionDifferentialVec_linear {D' : Type*} (M : Matrix D' D ℝ) (c : D' → ℝ)
    (w : ι → ℝ) (z : ι → D → ℝ) :
    selectionDifferentialVec w (fun i => M.mulVec (z i) + c) =
      M.mulVec (selectionDifferentialVec w z) := by
  funext a
  have h : (fun i => (M.mulVec (z i) + c) a) = fun i => (∑ d, M a d * z i d) + c a := by
    funext i
    rfl
  simp only [selectionDifferentialVec, selectionDifferential, h, Cov_add_right', Cov_const_right,
    add_zero]
  have := selectionDifferential_linearCombination w (fun d => M a d) z
  simp only [selectionDifferential] at this
  rw [this]
  rfl

variable [DecidableEq D]

/-- The selection gradient `β = P⁻¹ S` (Lande & Arnold 1983): direct selection on each trait,
    with selection on the correlated traits removed. When `P` is singular, some combination of
    the traits does not vary and the gradient is not defined; `P⁻¹` is then `0` in Lean, so that
    the gradient reads `0`, a junk value. The results below ask for an invertible `P`. -/
noncomputable def selectionGradient (w : ι → ℝ) (z : ι → D → ℝ) : D → ℝ :=
  (phenotypicMatrix z)⁻¹.mulVec (selectionDifferentialVec w z)

/-- When `P` is invertible, the selection gradient solves `P β = S`... -/
theorem phenotypicMatrix_mulVec_selectionGradient (w : ι → ℝ) (z : ι → D → ℝ)
    (h : IsUnit (phenotypicMatrix z).det) :
    (phenotypicMatrix z).mulVec (selectionGradient w z) = selectionDifferentialVec w z := by
  rw [selectionGradient, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

/-- ...and it is the only solution. -/
theorem eq_selectionGradient (w : ι → ℝ) (z : ι → D → ℝ) (h : IsUnit (phenotypicMatrix z).det)
    {β : D → ℝ} (hβ : (phenotypicMatrix z).mulVec β = selectionDifferentialVec w z) :
    β = selectionGradient w z := by
  rw [selectionGradient, ← hβ, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

/-- Lande & Arnold's response `Δz̄ = G P⁻¹ S`, with the gradient computed from `P` and `S`. -/
theorem lande_arnold_response_selectionGradient (w : ι → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ) (hP : IsUnit (phenotypicMatrix z).det)
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) :
    selectionDifferentialVec w g = (geneticMatrix g).mulVec (selectionGradient w z) :=
  lande_arnold_nonlinear_response w _ z g B (phenotypicMatrix_mulVec_selectionGradient w z hP)
    hBP hres

end Structure

/-! ## What selection does to variances and covariances -/

section SelectedMatrix

variable {ι D : Type*} [Fintype ι]

/-- The mean trait vector among selected parents, each counted in proportion to its fitness. -/
noncomputable def selectedMeanVec (w : ι → ℝ) (z : ι → D → ℝ) : D → ℝ :=
  fun d => selectedMean w fun i => z i d

/-- Selection moves the mean trait vector by the vector of selection differentials. -/
theorem selectedMeanVec_eq {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → D → ℝ) :
    selectedMeanVec w z = meanVec z + selectionDifferentialVec w z :=
  funext fun d => selectedMean_eq hW fun i => z i d

/-- The phenotypic matrix among selected parents, each counted in proportion to its fitness. -/
noncomputable def selectedPhenotypicMatrix (w : ι → ℝ) (z : ι → D → ℝ) : Matrix D D ℝ :=
  fun d e => selectedMean w fun i =>
    (z i d - selectedMeanVec w z d) * (z i e - selectedMeanVec w z e)

/-- The selection differentials of the products of deviations from the means, `C` in Lande &
    Arnold (1983): what selection does to variances and covariances before the shift of the mean
    is taken out. -/
noncomputable def quadraticSelectionDifferential (w : ι → ℝ) (z : ι → D → ℝ) : Matrix D D ℝ :=
  fun d e => selectionDifferential w fun i => (z i d - meanVec z d) * (z i e - meanVec z e)

/-- **Selection changes the phenotypic matrix by `P* - P = C - S Sᵀ`** (Lande & Arnold 1983), in any
    population and for any fitness. -/
theorem selectedPhenotypicMatrix_sub {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → D → ℝ) :
    selectedPhenotypicMatrix w z - phenotypicMatrix z =
      quadraticSelectionDifferential w z -
        vecMulVec (selectionDifferentialVec w z) (selectionDifferentialVec w z) := by
  ext d e
  obtain ⟨S, hS⟩ : ∃ S, S = selectionDifferentialVec w z := ⟨_, rfl⟩
  have hmean : ∀ d, selectedMean w (fun i => z i d - meanVec z d) = S d := fun d => by
    have h0 : 𝔼[fun i => z i d - meanVec z d] = 0 := 𝔼_sub_self _
    rw [selectedMean_eq hW, h0, zero_add, hS]
    simp only [selectionDifferential, selectionDifferentialVec, Cov_sub_const_right]
  have hprod : selectedMean w (fun i => (z i d - meanVec z d) * (z i e - meanVec z e)) =
      phenotypicMatrix z d e + quadraticSelectionDifferential w z d e :=
    selectedMean_eq hW _
  have hexp : selectedPhenotypicMatrix w z d e =
      selectedMean w (fun i => (z i d - meanVec z d) * (z i e - meanVec z e)) - S d * S e := by
    simp only [selectedPhenotypicMatrix, selectedMeanVec_eq hW, ← hS, Pi.add_apply]
    have h : (fun i => w i * ((z i d - (meanVec z d + S d)) * (z i e - (meanVec z e + S e)))) =
        fun i => w i * ((z i d - meanVec z d) * (z i e - meanVec z e)) +
          (-S e) * (w i * (z i d - meanVec z d)) + (-S d) * (w i * (z i e - meanVec z e)) +
            (S d * S e) * w i := by
      funext i; ring
    have hd := hmean d
    have he := hmean e
    simp only [selectedMean] at hd he ⊢
    rw [div_eq_iff hW] at hd he
    simp only [h, 𝔼_add', 𝔼_const_mul, hd, he]
    field_simp
    ring
  rw [Matrix.sub_apply, Matrix.sub_apply, vecMulVec_apply, hexp, hprod, ← hS]
  ring

end SelectedMatrix
