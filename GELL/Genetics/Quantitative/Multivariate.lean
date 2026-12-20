module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import GELL.Genetics.Quantitative.Robertson
public import GELL.Genetics.Quantitative.SelectionDifferential

@[expose] public section

/-!
# Multivariate quantitative genetics: the `P` and `G` matrices

Phenotypic (`P`) and additive genetic (`G`) variance–covariance matrices, the multivariate selection
differential `S_d = Cov[w, z_d] / W̄`, Lande's (1979) and Lande & Arnold's (1983) multivariate
response equation `Δz̄ = G β` (for the relative-fitness selection gradient `β` solving `P β = S`,
alongside the unnormalized absolute-fitness selection covariance `Cov[w, g] = G β_abs`), and
genetic constraints along `ker G` (Blows & Hoffmann 2005).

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

variable {ι D : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype D]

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

omit [Nonempty ι] [DiscreteMeasurableSpace ι] [Fintype D] in
theorem covMatrix_transpose (x y : ι → D → ℝ) : (covMatrix x y)ᵀ = covMatrix y x := by
  ext d₁ d₂
  simp [covMatrix, Cov_comm]

omit [Nonempty ι] [DiscreteMeasurableSpace ι] [Fintype D] in
theorem phenotypicMatrix_isSymm (z : ι → D → ℝ) : (phenotypicMatrix z).IsSymm :=
  covMatrix_transpose z z

omit [Nonempty ι] in
/-- Covariance of any scalar trait `f` with a linear combination `∑ v_d y_d`. -/
theorem Cov_linearCombination (f : ι → ℝ) (v : D → ℝ) (y : ι → D → ℝ) :
    Cov[f, fun i => ∑ d, v d * y i d] = ∑ d, v d * Cov[f, fun i => y i d] := by
  rw [Cov_finsetSum_right]
  exact Finset.sum_congr rfl fun d _ => Cov_const_mul_right f (v d) (fun i => y i d)

omit [Nonempty ι] in
/-- Quadratic form `vᵀ P v = Var[∑ v_d z_d]`. -/
theorem dotProduct_mulVec_phenotypicMatrix (z : ι → D → ℝ) (v : D → ℝ) :
    dotProduct v ((phenotypicMatrix z).mulVec v) = Var[fun i => ∑ d, v d * z i d] := by
  rw [← Cov_self, Cov_linearCombination]
  simp only [dotProduct, mulVec, phenotypicMatrix, covMatrix]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Cov_comm, Cov_linearCombination]
  congr 1
  exact Finset.sum_congr rfl fun d₂ _ => by rw [Cov_comm]; ring

omit [Nonempty ι] in
/-- `P` (and `G`) are positive semidefinite. -/
theorem phenotypicMatrix_posSemidef (z : ι → D → ℝ) (v : D → ℝ) :
    0 ≤ dotProduct v ((phenotypicMatrix z).mulVec v) := by
  rw [dotProduct_mulVec_phenotypicMatrix]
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
  unfold breedingValue
  rw [Cov_affine_right, Cov_sub_const_right, Cov_comm, Cov_breedingResidual x _, mul_zero]

omit [Nonempty ι] in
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

omit [Nonempty ι] in
/-- Lande & Arnold's (1983) multivariate breeder's equation `Δz̄ = Cov[w, g] / W̄ = G β` for
    arbitrary fitness `w`, where `β` is the standard relative-fitness selection gradient solving
    `P β = S` (`S_k = Cov[w, z_k] / W̄`), `B * P = G` (the linear regression of `g` on `z` when
    `Cov[z - g, g] = 0`), and `Cov[w, g - B z] = 0` (requiring linear `E[g | z]` and no unmeasured
    genetically correlated traits under selection). Biologically requires `0 < E[w]`. -/
theorem lande_arnold_nonlinear_response (w : ι → ℝ) (β : D → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ)
    (hβ : (phenotypicMatrix z).mulVec β = selectionDifferentialVec w z)
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) (d : D) :
    (1 / 𝔼[w]) * Cov[w, fun i => g i d] = ((geneticMatrix g).mulVec β) d := by
  have hg_split : (fun i => g i d) =
      fun i => (g i d - ∑ k, B d k * z i k) + ∑ k, B d k * z i k := by
    funext i; ring
  rw [hg_split, Cov_add_right', hres d, zero_add, Cov_linearCombination, Finset.mul_sum]
  have hS : ∀ k, (1 / 𝔼[w]) * (B d k * Cov[w, fun i => z i k]) =
      B d k * ((phenotypicMatrix z).mulVec β) k := fun k => by
    have hk : selectionDifferential w (fun i => z i k) = ((phenotypicMatrix z).mulVec β) k :=
      (congrFun hβ k).symm
    rw [← hk, selectionDifferential]
    ring
  simp_rw [hS]
  change (B.mulVec ((phenotypicMatrix z).mulVec β)) d = _
  rw [mulVec_mulVec, hBP]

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

/-- Lande's (1979) multivariate response equation `Δz̄ = Cov[w, g] / W̄ = G β` under linear
    absolute fitness `w = w₀ + ∑ β_abs_k z_k`, where `β = β_abs / W̄` is the relative-fitness
    selection gradient and cross-trait residuals `z - g` are uncorrelated with `g`. Biologically
    requires `0 < E[w]`. -/
theorem multivariate_lande_response (w₀ : ℝ) (β_abs : D → ℝ) (z g : ι → D → ℝ)
    (horth : ∀ d₁ d₂, Cov[fun i => z i d₁ - g i d₁, fun i => g i d₂] = 0) (d : D) :
    let w : ι → ℝ := fun i => w₀ + ∑ k, β_abs k * z i k
    (1 / 𝔼[w]) * Cov[w, fun i => g i d] =
      ((geneticMatrix g).mulVec (fun k => β_abs k / 𝔼[w])) d := by
  intro w
  rw [multivariate_lande_cov w₀ β_abs z g horth d]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Connecting `robertsonTheorem` directly to Lande's (1979) multivariate response `G β`: for a
    shared genetic predictor `x` and linear absolute fitness `w = w₀ + ∑ β_abs_k z_k`, the
    per-trait Robertson response equals `(G β)_d` with relative-fitness gradient `β = β_abs / W̄`. -/
theorem robertsonTheorem_multivariate_lande (w₀ : ℝ) (β_abs : D → ℝ) (x : ι → ℝ) (z : ι → D → ℝ)
    (d : D) :
    let w : ι → ℝ := fun i => w₀ + ∑ k, β_abs k * z i k
    let g : ι → D → ℝ := fun i d' => breedingValue x (fun j => z j d') i
    robertsonTheorem w x (fun i => z i d) =
      ((geneticMatrix g).mulVec (fun k => β_abs k / 𝔼[w])) d := by
  intro w g
  have horth : ∀ d₁ d₂, Cov[fun i => z i d₁ - g i d₁, fun i => g i d₂] = 0 :=
    fun d₁ d₂ => Cov_breedingResidual_breedingValue_cross x z d₁ d₂
  exact multivariate_lande_response w₀ β_abs z g horth d

omit [Nonempty ι] in
/-- `βᵀ (G β) ≥ 0`: the evolutionary response `G β` never makes an obtuse angle with the
    relative-fitness selection gradient `β` (and likewise for the absolute-fitness gradient
    `β_abs` and selection covariance `G β_abs`), so selection does not decrease mean fitness to
    first order (Lande 1979). -/
theorem selection_dot_response_nonneg (g : ι → D → ℝ) (β : D → ℝ) :
    0 ≤ dotProduct β ((geneticMatrix g).mulVec β) :=
  phenotypicMatrix_posSemidef g β

end General

/-! ## The structure of `P` and `G`, and selection on any set of traits -/

section Structure

variable {ι D : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype D]

omit [Nonempty ι] [Fintype D] in
/-- The trait variances lie on the diagonal of `P`. -/
theorem phenotypicMatrix_diag (z : ι → D → ℝ) (d : D) :
    phenotypicMatrix z d d = Var[fun i => z i d] :=
  Cov_self _

omit [Nonempty ι] [DiscreteMeasurableSpace ι] [Fintype D] in
theorem geneticMatrix_isSymm (g : ι → D → ℝ) : (geneticMatrix g).IsSymm :=
  covMatrix_transpose g g

omit [Nonempty ι] [Fintype D] in
theorem covMatrix_add_left (x x' y : ι → D → ℝ) :
    covMatrix (x + x') y = covMatrix x y + covMatrix x' y := by
  ext d₁ d₂
  exact Cov_add_left' _ _ _

omit [Nonempty ι] [Fintype D] in
theorem covMatrix_add_right (x y y' : ι → D → ℝ) :
    covMatrix x (y + y') = covMatrix x y + covMatrix x y' := by
  ext d₁ d₂
  exact Cov_add_right' _ _ _

omit [Nonempty ι] [Fintype D] in
/-- For phenotypes `z = g + e`, `P = G + E + C + Cᵀ`, where `E = Cov[e, e]` is the environmental
    matrix and `C = Cov[g, e]` the genotype–environment covariance matrix. -/
theorem phenotypicMatrix_add (g e : ι → D → ℝ) :
    phenotypicMatrix (g + e) =
      geneticMatrix g + covMatrix e e + covMatrix g e + (covMatrix g e)ᵀ := by
  simp only [phenotypicMatrix, geneticMatrix, covMatrix_add_left, covMatrix_add_right,
    covMatrix_transpose]
  abel

omit [Nonempty ι] [Fintype D] in
/-- Without genotype–environment covariance, `P = G + E`. -/
theorem phenotypicMatrix_add_of_uncorrelated (g e : ι → D → ℝ)
    (h : ∀ d₁ d₂, Cov[fun i => g i d₁, fun i => e i d₂] = 0) :
    phenotypicMatrix (g + e) = geneticMatrix g + covMatrix e e := by
  have hC : covMatrix g e = 0 := by
    ext d₁ d₂
    exact h d₁ d₂
  rw [phenotypicMatrix_add, hC, transpose_zero, add_zero, add_zero]

omit [Nonempty ι] in
/-- `G ≤ P` in the Loewner order: when `z = g + e` with no genotype–environment covariance, no
    composite trait `∑ v_d z_d` has more additive genetic variance than phenotypic variance. -/
theorem geneticMatrix_quadForm_le (g e : ι → D → ℝ)
    (h : ∀ d₁ d₂, Cov[fun i => g i d₁, fun i => e i d₂] = 0) (v : D → ℝ) :
    dotProduct v ((geneticMatrix g).mulVec v) ≤
      dotProduct v ((phenotypicMatrix (g + e)).mulVec v) := by
  rw [phenotypicMatrix_add_of_uncorrelated g e h, add_mulVec, dotProduct_add]
  have hE := phenotypicMatrix_posSemidef e v
  simp only [phenotypicMatrix] at hE
  linarith

omit [Nonempty ι] in
/-- The mean of a composite trait `∑ v_d z_d` is the same combination of the trait means. -/
theorem 𝔼_linearCombination (v : D → ℝ) (z : ι → D → ℝ) :
    𝔼[fun i => ∑ d, v d * z i d] = ∑ d, v d * meanVec z d := by
  rw [𝔼_finsetSum]
  exact Finset.sum_congr rfl fun d _ => 𝔼_const_mul _ _

omit [Nonempty ι] [Fintype D] in
theorem meanVec_add (x y : ι → D → ℝ) : meanVec (fun i => x i + y i) = meanVec x + meanVec y := by
  funext d
  simp only [meanVec, Pi.add_apply]
  exact 𝔼_add' (fun i => x i d) (fun i => y i d)

omit [Nonempty ι] [Fintype D] in
theorem meanVec_sub (x y : ι → D → ℝ) : meanVec (fun i => x i - y i) = meanVec x - meanVec y := by
  funext d
  simp only [meanVec, Pi.sub_apply]
  exact 𝔼_sub' (fun i => x i d) (fun i => y i d)

omit [DiscreteMeasurableSpace ι] [Fintype D] in
theorem meanVec_const (v : D → ℝ) : meanVec (fun _ : ι => v) = v := by
  funext d
  exact 𝔼_const (v d)

omit [Nonempty ι] [Fintype D] in
/-- The mean of linearly transformed traits is the transformed mean: `mean(M a) = M ā`. -/
theorem meanVec_mulVec {K : Type*} [Fintype K] (M : Matrix D K ℝ) (a : ι → K → ℝ) :
    meanVec (fun i => M.mulVec (a i)) = M.mulVec (meanVec a) := by
  funext d
  exact 𝔼_linearCombination (M d) a

/-- The mean weighted squared distance between the trait vectors and a target `θ` is that of the
    mean trait vector plus the weighted trait variances:
    `𝔼[∑ c_d (z_d - θ_d)²] = ∑ c_d (z̄_d - θ_d)² + ∑ c_d P_dd`. -/
theorem 𝔼_weightedSqDist (c θ : D → ℝ) (z : ι → D → ℝ) :
    𝔼[fun i => ∑ d, c d * (z i d - θ d) ^ 2] =
      ∑ d, c d * (meanVec z d - θ d) ^ 2 + ∑ d, c d * phenotypicMatrix z d d := by
  rw [𝔼_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [𝔼_const_mul, 𝔼_sq_sub_const, phenotypicMatrix_diag, meanVec]
  ring

/-- The total phenotypic variance, `tr P`, is the mean squared distance of the trait vectors to
    their mean. -/
theorem trace_phenotypicMatrix (z : ι → D → ℝ) :
    trace (phenotypicMatrix z) = 𝔼[fun i => ∑ d, (z i d - meanVec z d) ^ 2] := by
  have h := 𝔼_weightedSqDist (fun _ => 1) (meanVec z) z
  simp only [one_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add] at h
  rw [h]
  rfl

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

/-- `P` of linearly transformed traits: `P(M z + c) = M P Mᵀ`. -/
theorem phenotypicMatrix_linear {D' : Type*} (M : Matrix D' D ℝ) (c : D' → ℝ)
    (z : ι → D → ℝ) :
    phenotypicMatrix (fun i => M.mulVec (z i) + c) = M * phenotypicMatrix z * Mᵀ :=
  covMatrix_linear M M c c z z

omit [Nonempty ι] [DiscreteMeasurableSpace ι] [Fintype D] in
/-- Selection depends on relative fitness only: multiplying every fitness by the same `k ≠ 0`
    leaves the selection differential unchanged. -/
theorem selectionDifferential_const_mul {k : ℝ} (hk : k ≠ 0) (w φ : ι → ℝ) :
    selectionDifferential (fun i => k * w i) φ = selectionDifferential w φ := by
  unfold selectionDifferential
  rw [𝔼_const_mul, Cov_const_mul_left]
  rcases eq_or_ne 𝔼[w] 0 with h | h
  · simp [h]
  · field_simp

omit [Nonempty ι] [DiscreteMeasurableSpace ι] [Fintype D] in
theorem selectionDifferentialVec_const_mul {k : ℝ} (hk : k ≠ 0) (w : ι → ℝ) (z : ι → D → ℝ) :
    selectionDifferentialVec (fun i => k * w i) z = selectionDifferentialVec w z :=
  funext fun _ => selectionDifferential_const_mul hk w _

omit [Nonempty ι] in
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
    with selection on the correlated traits removed. -/
noncomputable def selectionGradient (w : ι → ℝ) (z : ι → D → ℝ) : D → ℝ :=
  (phenotypicMatrix z)⁻¹.mulVec (selectionDifferentialVec w z)

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- When `P` is invertible, the selection gradient solves `P β = S`... -/
theorem phenotypicMatrix_mulVec_selectionGradient (w : ι → ℝ) (z : ι → D → ℝ)
    (h : IsUnit (phenotypicMatrix z).det) :
    (phenotypicMatrix z).mulVec (selectionGradient w z) = selectionDifferentialVec w z := by
  rw [selectionGradient, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- ...and it is the only solution. -/
theorem eq_selectionGradient (w : ι → ℝ) (z : ι → D → ℝ) (h : IsUnit (phenotypicMatrix z).det)
    {β : D → ℝ} (hβ : (phenotypicMatrix z).mulVec β = selectionDifferentialVec w z) :
    β = selectionGradient w z := by
  rw [selectionGradient, ← hβ, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

omit [Nonempty ι] in
/-- Lande & Arnold's response `Δz̄ = G P⁻¹ S`, with the gradient computed from `P` and `S`. -/
theorem lande_arnold_response_selectionGradient (w : ι → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ) (hP : IsUnit (phenotypicMatrix z).det)
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) (d : D) :
    (1 / 𝔼[w]) * Cov[w, fun i => g i d] =
      ((geneticMatrix g).mulVec (selectionGradient w z)) d :=
  lande_arnold_nonlinear_response w _ z g B (phenotypicMatrix_mulVec_selectionGradient w z hP)
    hBP hres d

end Structure

/-! ## Genetic trade-off example -/

/-- Allelic dosage (`2, 2, 0, 0`) at a single pleiotropic locus (two `AA` and two `aa`
    homozygotes) driving antagonistic breeding values across both traits. -/
def pleiotropicDosage : Fin 4 → ℝ := ![2, 2, 0, 0]

/-- Four individuals (`N = 4 > D = 2`) with antagonistic breeding values (`g₁ = -g₀`). -/
def pleiotropicBreedingValues : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, -1]
  | 1 => ![1, -1]
  | 2 => ![-1, 1]
  | 3 => ![-1, 1]

/-- Phenotypes `z = g + e` with `e₁ = e₀` orthogonal to `g`, giving `P = 2 I` (uncorrelated,
    full rank). -/
def pleiotropicPhenotypes : Fin 4 → Fin 2 → ℝ
  | 0 => ![2, 0]
  | 1 => ![0, -2]
  | 2 => ![0, 2]
  | 3 => ![-2, 0]

/-- `pleiotropicBreedingValues` is literally the least-squares `breedingValue` of
    `pleiotropicPhenotypes` on the single pleiotropic locus `pleiotropicDosage`. -/
theorem pleiotropicBreedingValues_eq_breedingValue (d : Fin 2) :
    (fun i => pleiotropicBreedingValues i d) =
      breedingValue pleiotropicDosage (fun i => pleiotropicPhenotypes i d) := by
  have hEx : 𝔼[pleiotropicDosage] = 1 := by
    rw [𝔼_eq_sum]; simp [Fin.sum_univ_four, pleiotropicDosage]; norm_num
  have hVx : Var[pleiotropicDosage] = 1 := by
    rw [Var_eq_𝔼_sq_sub, hEx, 𝔼_eq_sum]
    simp [Fin.sum_univ_four, pleiotropicDosage]; norm_num
  funext i
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · have hEz : 𝔼[fun j => pleiotropicPhenotypes j 0] = 0 := by
      rw [𝔼_eq_sum]; simp [Fin.sum_univ_four, pleiotropicPhenotypes]
    have hC : Cov[pleiotropicDosage, fun j => pleiotropicPhenotypes j 0] = 1 := by
      rw [Cov_eq_sub, hEx, hEz, 𝔼_eq_sum]
      simp [Fin.sum_univ_four, pleiotropicDosage, pleiotropicPhenotypes]; norm_num
    unfold breedingValue regressionSlope
    rw [hEz, hEx, hVx, hC]
    fin_cases i <;> simp [pleiotropicBreedingValues, pleiotropicDosage] <;> norm_num
  · have hEz : 𝔼[fun j => pleiotropicPhenotypes j 1] = 0 := by
      rw [𝔼_eq_sum]; simp [Fin.sum_univ_four, pleiotropicPhenotypes]
    have hC : Cov[pleiotropicDosage, fun j => pleiotropicPhenotypes j 1] = -1 := by
      rw [Cov_eq_sub, hEx, hEz, 𝔼_eq_sum]
      simp [Fin.sum_univ_four, pleiotropicDosage, pleiotropicPhenotypes]; norm_num
    unfold breedingValue regressionSlope
    rw [hEz, hEx, hVx, hC]
    fin_cases i <;> simp [pleiotropicBreedingValues, pleiotropicDosage] <;> norm_num

/-- In the pleiotropic trade-off example, residuals `z - g` are orthogonal to breeding values `g`,
    following immediately from `pleiotropicBreedingValues_eq_breedingValue` and
    `Cov_breedingResidual_breedingValue_cross`. -/
theorem pleiotropic_orth :
    ∀ d₁ d₂,
      Cov[fun i => pleiotropicPhenotypes i d₁ - pleiotropicBreedingValues i d₁,
        fun i => pleiotropicBreedingValues i d₂] = 0 := by
  intro d₁ d₂
  have h1 := pleiotropicBreedingValues_eq_breedingValue d₁
  have h2 := pleiotropicBreedingValues_eq_breedingValue d₂
  have hres : (fun i => pleiotropicPhenotypes i d₁ - pleiotropicBreedingValues i d₁) =
      breedingResidual pleiotropicDosage (fun i => pleiotropicPhenotypes i d₁) := by
    funext i
    simp only [breedingResidual, Pi.sub_apply]
    rw [← congrFun h1 i]
  rw [hres, h2]
  exact Cov_breedingResidual_breedingValue_cross pleiotropicDosage pleiotropicPhenotypes d₁ d₂

/-- Even with `P = 2 I` and positive univariate genetic variance (`G₀₀ = G₁₁ = 1`), the trade-off
    gives stasis under `β = ![1, 1]` and a negative response on trait 0 under `β = ![1, 2]`. -/
theorem tradeOff_positive_univariate_variance_yet_constrained :
    phenotypicMatrix pleiotropicPhenotypes 0 0 = 2 ∧
      phenotypicMatrix pleiotropicPhenotypes 1 1 = 2 ∧
      phenotypicMatrix pleiotropicPhenotypes 0 1 = 0 ∧
      0 < geneticMatrix pleiotropicBreedingValues 0 0 ∧
      0 < geneticMatrix pleiotropicBreedingValues 1 1 ∧
      (geneticMatrix pleiotropicBreedingValues).mulVec ![1, 1] = 0 ∧
      ((geneticMatrix pleiotropicBreedingValues).mulVec ![1, 2]) 0 < 0 := by
  have hcov4 : ∀ (f : Fin 4 → Fin 2 → ℝ) (d₁ d₂ : Fin 2),
      Cov[fun i => f i d₁, fun i => f i d₂] =
        (f 0 d₁ * f 0 d₂ + f 1 d₁ * f 1 d₂ + f 2 d₁ * f 2 d₂ + f 3 d₁ * f 3 d₂) / 4 -
          ((f 0 d₁ + f 1 d₁ + f 2 d₁ + f 3 d₁) / 4) *
            ((f 0 d₂ + f 1 d₂ + f 2 d₂ + f 3 d₂) / 4) := by
    intro f d₁ d₂
    rw [Cov_eq_sub, 𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum]
    simp [Fin.sum_univ_four]
  have hp00 : phenotypicMatrix pleiotropicPhenotypes 0 0 = 2 := by
    change Cov[_, _] = 2; rw [hcov4]; simp [pleiotropicPhenotypes]; norm_num
  have hp11 : phenotypicMatrix pleiotropicPhenotypes 1 1 = 2 := by
    change Cov[_, _] = 2; rw [hcov4]; simp [pleiotropicPhenotypes]; norm_num
  have hp01 : phenotypicMatrix pleiotropicPhenotypes 0 1 = 0 := by
    change Cov[_, _] = 0; rw [hcov4]; simp [pleiotropicPhenotypes]
  have h00 : geneticMatrix pleiotropicBreedingValues 0 0 = 1 := by
    change Cov[_, _] = 1; rw [hcov4]; simp [pleiotropicBreedingValues]; norm_num
  have h11 : geneticMatrix pleiotropicBreedingValues 1 1 = 1 := by
    change Cov[_, _] = 1; rw [hcov4]; simp [pleiotropicBreedingValues]; norm_num
  have h01 : geneticMatrix pleiotropicBreedingValues 0 1 = -1 := by
    change Cov[_, _] = -1; rw [hcov4]; simp [pleiotropicBreedingValues]; norm_num
  have h10 : geneticMatrix pleiotropicBreedingValues 1 0 = -1 := by
    change Cov[_, _] = -1; rw [hcov4]; simp [pleiotropicBreedingValues]; norm_num
  refine ⟨hp00, hp11, hp01, by linarith, by linarith, ?_, ?_⟩
  · ext d
    fin_cases d <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, h00, h01]

/-- Applying `robertsonTheorem_multivariate_lande` directly to the pleiotropic example with
    positive mean fitness `W̄ = w₀ > 0` (`4 ≤ w₀` ensures non-negative Wrightian fitness on all
    four individuals): equal positive linear selection (`β_abs = ![1, 1]`) yields exact
    evolutionary stasis on both traits, while `β_abs = ![1, 2]` gives a negative evolutionary
    response on trait 0 despite positive direct selection on it (while trait 1 responds positively
    and mean fitness increases). -/
theorem tradeOff_lande_response (w₀ : ℝ) (hw₀ : 0 < w₀) :
    (∀ d, robertsonTheorem
        (fun i => w₀ + ∑ k, (![1, 1] : Fin 2 → ℝ) k * pleiotropicPhenotypes i k)
        pleiotropicDosage (fun i => pleiotropicPhenotypes i d) = 0) ∧
      robertsonTheorem
        (fun i => w₀ + ∑ k, (![1, 2] : Fin 2 → ℝ) k * pleiotropicPhenotypes i k)
        pleiotropicDosage (fun i => pleiotropicPhenotypes i 0) < 0 := by
  have h := tradeOff_positive_univariate_variance_yet_constrained
  have hG : geneticMatrix (fun i d => breedingValue pleiotropicDosage
      (fun j => pleiotropicPhenotypes j d) i) = geneticMatrix pleiotropicBreedingValues := by
    ext d₁ d₂
    simp only [geneticMatrix, covMatrix]
    rw [← pleiotropicBreedingValues_eq_breedingValue d₁,
      ← pleiotropicBreedingValues_eq_breedingValue d₂]
  have hEw : ∀ β_abs : Fin 2 → ℝ,
      𝔼[fun i => w₀ + ∑ k, β_abs k * pleiotropicPhenotypes i k] = w₀ := by
    intro β_abs
    rw [𝔼_add', 𝔼_const, 𝔼_finsetSum]
    have hzero : ∀ k : Fin 2, 𝔼[fun i => β_abs k * pleiotropicPhenotypes i k] = 0 := by
      intro k
      rw [𝔼_const_mul, 𝔼_eq_sum]
      fin_cases k <;> simp [Fin.sum_univ_four, pleiotropicPhenotypes]
    simp [hzero]
  refine ⟨fun d => ?_, ?_⟩
  · rw [robertsonTheorem_multivariate_lande w₀ ![1, 1] pleiotropicDosage pleiotropicPhenotypes d,
      hG, hEw]
    have hmul : (geneticMatrix pleiotropicBreedingValues).mulVec (fun k => (![1, 1] : Fin 2 → ℝ) k / w₀) =
        fun d' => ((geneticMatrix pleiotropicBreedingValues).mulVec ![1, 1]) d' / w₀ := by
      ext d'
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hmul, h.2.2.2.2.2.1]
    simp
  · rw [robertsonTheorem_multivariate_lande w₀ ![1, 2] pleiotropicDosage pleiotropicPhenotypes 0,
      hG, hEw]
    have hmul : ((geneticMatrix pleiotropicBreedingValues).mulVec
        (fun k => (![1, 2] : Fin 2 → ℝ) k / w₀)) 0 =
        ((geneticMatrix pleiotropicBreedingValues).mulVec ![1, 2]) 0 / w₀ := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hmul]
    exact div_neg_of_neg_of_pos h.2.2.2.2.2.2 hw₀
