module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import GELL.Genetics.Quantitative.BreedersEquation
public import GELL.Genetics.Quantitative.Multivariate

@[expose] public section

/-!
# Stabilizing selection on a quadratic fitness surface

Moments and selection responses for `W(z) = W_max - (γ/2)(z - θ)²` (Lande & Arnold 1983; Lande &
Shannon 1996; Chevin, Lande & Mace 2010; quadratic approximation to the Gaussian fitness surface
of Lande 1976). Read as a continuous-time Malthusian growth rate `r(z)`, the mean and directional-
gradient formulas hold on all of `ℝ`; read as discrete-time Wrightian fitness `W(z)` (as required
for `selectedVariance`), they are local approximations where `0 ≤ W(z_i)`. Every identity is exact
for any finite population without assuming normality.

**Several traits.** Around the mean trait vector, a quadratic fitness surface has a gradient `β`
and a matrix `Γ` of curvatures: stabilizing or disruptive selection on each trait along the
diagonal, correlational selection off it (`quadraticFitnessVec`; Lande & Arnold 1983). In a
population whose moments up to the fourth are those of a normal distribution
(`HasNormalMoments`), selection differentials recover both, as `β / W̄ = P⁻¹ S` and
`Γ / W̄ = P⁻¹ C P⁻¹` (`selectionGradient_quadraticFitnessVec`,
`quadraticSelectionGradient_quadraticFitnessVec`).

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Isserlis, L. (1918). On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables. *Biometrika* 12, 134–139.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
* Lande, R. & Arnold, S. J. (1983). The measurement of selection on correlated characters.
  *Evolution* 37, 1210–1226.
* Lande, R. & Shannon, S. (1996). The role of genetic variation in adaptation and population
  persistence in a changing environment. *Evolution* 50, 434–437.
-/

variable {ι : Type*} [Fintype ι]

/-- Quadratic fitness (or Malthusian growth rate) with optimum `θ` and strength `γ`. -/
noncomputable def quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => wmax - γ / 2 * (z i - θ) ^ 2

/-- Mean quadratic fitness (or Malthusian growth rate) as a function of mean phenotype `m` and
    variance `P` (Lande & Shannon 1996; Chevin, Lande & Mace 2010). -/
noncomputable def meanQuadraticFitness (wmax γ θ P m : ℝ) : ℝ :=
  wmax - γ / 2 * ((m - θ) ^ 2 + P)

/-- Mean fitness is lowered by the standing variance load `(γ/2) Var[z]`
    (Lande & Shannon 1996; Chevin, Lande & Mace 2010). -/
theorem 𝔼_quadraticFitness [Nonempty ι] (wmax γ θ : ℝ) (z : ι → ℝ) :
    𝔼[quadraticFitness wmax γ θ z] = meanQuadraticFitness wmax γ θ Var[z] 𝔼[z] := by
  unfold quadraticFitness meanQuadraticFitness
  rw [𝔼_sub', 𝔼_const, 𝔼_const_mul, 𝔼_sq_sub_const]
  ring

/-- Covariance of quadratic fitness with any predictor or breeding value `g`. -/
theorem Cov_quadraticFitness_predictor (wmax γ θ : ℝ) (z g : ι → ℝ) :
    Cov[quadraticFitness wmax γ θ z, g]
      = γ * Cov[z, g] * (θ - 𝔼[z]) - γ / 2 * Cov[fun i => (z i - 𝔼[z]) ^ 2, g] := by
  have hcent : quadraticFitness wmax γ θ z = fun i =>
      (wmax - γ / 2 * (𝔼[z] - θ) ^ 2) +
        (-(γ * (𝔼[z] - θ)) * (z i - 𝔼[z]) + -(γ / 2) * (z i - 𝔼[z]) ^ 2) := by
    funext i; unfold quadraticFitness; ring
  rw [hcent, Cov_add_left', Cov_const_left, zero_add, Cov_add_left',
    Cov_const_mul_left, Cov_const_mul_left, Cov_sub_const_left]
  ring

/-- Selection covariance splits into directional pull `γ Var[z] (θ - z̄)` and skewness
    `-(γ/2) μ₃`. -/
theorem Cov_quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ) :
    Cov[quadraticFitness wmax γ θ z, z]
      = γ * Var[z] * (θ - 𝔼[z]) - γ / 2 * thirdCentralMoment z := by
  rw [Cov_quadraticFitness_predictor, Cov_self, Cov_sq_sub_𝔼]

/-- Slope of the adaptive landscape: `∂W̄/∂z̄ = γ (θ - z̄)`. -/
theorem hasDerivAt_meanQuadraticFitness (wmax γ θ P m : ℝ) :
    HasDerivAt (meanQuadraticFitness wmax γ θ P) (γ * (θ - m)) m := by
  unfold meanQuadraticFitness
  have h := (((hasDerivAt_id' m).sub_const θ).pow 2 |>.add_const P).const_mul (γ / 2)
    |>.const_sub wmax
  convert h using 1
  ring

/-- Selection differential on a symmetric distribution (`μ₃ = 0`): `S = Var[z] · γ(θ - z̄) / W̄`. -/
theorem selectionDifferential_quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ)
    (hsym : thirdCentralMoment z = 0) :
    selectionDifferential (quadraticFitness wmax γ θ z) z
      = Var[z] * (γ * (θ - 𝔼[z]) / 𝔼[quadraticFitness wmax γ θ z]) := by
  rw [selectionDifferential, Cov_quadraticFitness, hsym]
  ring

/-- For `0 < E[W]` and `μ₃ = 0`, the selection gradient `S / Var[z]` equals `∂(ln W̄)/∂z̄`
    (Lande 1976; Lande & Arnold 1983). -/
theorem hasDerivAt_log_meanQuadraticFitness [Nonempty ι] (wmax γ θ : ℝ) (z : ι → ℝ)
    (hsym : thirdCentralMoment z = 0) (hVar : Var[z] ≠ 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    HasDerivAt (fun m => Real.log (meanQuadraticFitness wmax γ θ Var[z] m))
      (selectionDifferential (quadraticFitness wmax γ θ z) z / Var[z]) 𝔼[z] := by
  have h := (hasDerivAt_meanQuadraticFitness wmax γ θ Var[z] 𝔼[z]).log
    (by rw [← 𝔼_quadraticFitness]; exact hW.ne')
  convert h using 1
  rw [selectionDifferential_quadraticFitness wmax γ θ z hsym, 𝔼_quadraticFitness]
  field_simp

/-- Breeder's-equation response on a quadratic fitness surface (quadratic analogue of Lande 1976's
    Gaussian response; Lande & Arnold 1983). Holds unconditionally without `Var[z] ≠ 0`
    (`Var[z] = 0` makes both sides `0`). -/
theorem breedersEquation_quadraticFitness (wmax γ θ : ℝ) (genotype z : ι → ℝ)
    (hsym : thirdCentralMoment z = 0) :
    breedersEquation (quadraticFitness wmax γ θ z) genotype z
      = Var[breedingValue genotype z] * (γ * (θ - 𝔼[z]) / 𝔼[quadraticFitness wmax γ θ z]) := by
  rcases eq_or_ne Var[z] 0 with h0 | hVar
  · have hbz : Var[breedingValue genotype z] = 0 := by
      rw [breedingValue_of_Cov_eq_zero (Cov_eq_zero_of_Var_eq_zero genotype h0), ← Cov_self,
        Cov_const_right]
    simp [breedersEquation, heritability, h0, hbz]
  · rw [breedersEquation, selectionDifferential_quadraticFitness wmax γ θ z hsym, heritability]
    field_simp [hVar]

/-- Robertson's response matches the breeder's equation on a quadratic surface when
    `Cov[(z - z̄)², g] = 0`. -/
theorem robertsonTheorem_quadraticFitness (wmax γ θ : ℝ) (genotype z : ι → ℝ)
    (hmixed : Cov[fun i => (z i - 𝔼[z]) ^ 2, breedingValue genotype z] = 0) :
    robertsonTheorem (quadraticFitness wmax γ θ z) genotype z
      = Var[breedingValue genotype z] * (γ * (θ - 𝔼[z]) / 𝔼[quadraticFitness wmax γ θ z]) := by
  unfold robertsonTheorem
  rw [Cov_quadraticFitness_predictor, hmixed, Cov_self_breedingValue]
  ring

/-- Continuous-time selection differential on a symmetric distribution: `γ Var[z] (θ - z̄)`
    (Lande & Shannon 1996; Chevin, Lande & Mace 2010). -/
theorem continuousPriceTheorem_quadraticFitness (rmax γ θ : ℝ) (z : ι → ℝ)
    (hsym : thirdCentralMoment z = 0) :
    continuousPriceTheorem (quadraticFitness rmax γ θ z) z 0 = γ * Var[z] * (θ - 𝔼[z]) := by
  unfold continuousPriceTheorem
  rw [Cov_quadraticFitness, hsym]
  change _ + 𝔼[fun _ : ι => (0 : ℝ)] = _
  rw [𝔼_const_zero]
  ring

/-! ## Within-generation change in variance -/

/-- Quadratic stabilizing selection changes symmetric phenotypic variance within a generation by
    `-(γ/2) Var[(z - z̄)²] / W̄ - S²` (for Gaussian kurtosis `Var[(z - z̄)²] = 2 P²`, this is
    `-γ P² / W̄ - S²`, Lande & Arnold 1983; for how this within-generation variance drop reduces
    genetic variance across generations via linkage disequilibrium, see Bulmer 1971). -/
theorem selectedVariance_quadraticFitness_sub_Var {wmax γ θ : ℝ} {z : ι → ℝ}
    (hsym : thirdCentralMoment z = 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    selectedVariance (quadraticFitness wmax γ θ z) z - Var[z] =
      -(γ / 2 * Var[fun i => (z i - 𝔼[z]) ^ 2]) / 𝔼[quadraticFitness wmax γ θ z] -
        selectionDifferential (quadraticFitness wmax γ θ z) z ^ 2 := by
  rw [selectedVariance_sub_Var hW.ne',
    Cov_quadraticFitness_predictor wmax γ θ z (fun i => (z i - 𝔼[z]) ^ 2),
    Cov_comm z _, Cov_sq_sub_𝔼, hsym, Cov_self]
  ring

/-- Stabilizing quadratic selection (`γ ≥ 0`) on a symmetric distribution never raises the
    variance among selected parents. -/
theorem selectedVariance_quadraticFitness_le_Var {wmax γ θ : ℝ} (hγ : 0 ≤ γ)
    {z : ι → ℝ}
    (hsym : thirdCentralMoment z = 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    selectedVariance (quadraticFitness wmax γ θ z) z ≤ Var[z] := by
  have h := selectedVariance_quadraticFitness_sub_Var hsym hW
  rw [neg_div] at h
  have h1 : 0 ≤ (γ / 2 * Var[fun i => (z i - 𝔼[z]) ^ 2]) / 𝔼[quadraticFitness wmax γ θ z] :=
    div_nonneg (mul_nonneg (div_nonneg hγ zero_le_two) (Var_nonneg _)) hW.le
  have h2 : 0 ≤ selectionDifferential (quadraticFitness wmax γ θ z) z ^ 2 := sq_nonneg _
  linarith

/-- **Disruptive selection raises the variance.** With quadratic disruptive selection
    (`γ ≤ 0`) on a symmetric distribution whose mean sits at the bottom of the fitness surface
    (`θ = z̄`), the variance among selected parents is at least the variance before selection:
    it rises by `(|γ| / 2) Var[(z - z̄)²] / W̄`. -/
theorem Var_le_selectedVariance_quadraticFitness {wmax γ : ℝ} (hγ : γ ≤ 0) {z : ι → ℝ}
    (hsym : thirdCentralMoment z = 0) (hW : 0 < 𝔼[quadraticFitness wmax γ 𝔼[z] z]) :
    Var[z] ≤ selectedVariance (quadraticFitness wmax γ 𝔼[z] z) z := by
  have h := selectedVariance_quadraticFitness_sub_Var (θ := 𝔼[z]) hsym hW
  rw [selectionDifferential_quadraticFitness wmax γ 𝔼[z] z hsym, sub_self, mul_zero, zero_div,
    mul_zero, neg_div] at h
  have h1 : (γ / 2 * Var[fun i => (z i - 𝔼[z]) ^ 2]) / 𝔼[quadraticFitness wmax γ 𝔼[z] z] ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Var_nonneg _)) hW.le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  linarith

/-- **Selection, then random mating.** Draw two parents independently, each with a probability
    proportional to its fitness. The variance among the means of the pairs, the means of the
    families under additive inheritance (`expect_cross_additive`), is half the variance among the
    selected parents. Under disruptive selection the variance among selected parents rises
    (`Var_le_selectedVariance_quadraticFitness`), and random mating halves it: the differences
    that disruptive selection builds among families persist only if selection more than doubles
    the variance in each generation. -/
theorem var_midparent_selected {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i ≠ 0) (z : ι → ℝ) :
    ((FreqDist.normalize w h0 hw).prod (FreqDist.normalize w h0 hw)).var
        (fun p => (z p.1 + z p.2) / 2) = selectedVariance w z / 2 := by
  rw [FreqDist.var_prod_midpoint, var_normalize_eq_selectedVariance]

/-! ## Several traits -/

section Vector

open Matrix

variable {D : Type*} [Fintype D]

/-- Quadratic fitness on several traits (Lande & Arnold 1983): a gradient `β` at the mean trait
    vector and a matrix `Γ` of curvatures, `w₀ + βᵀ(z - z̄) + (z - z̄)ᵀ Γ (z - z̄) / 2`. A negative
    `Γ_dd` is stabilizing selection on trait `d`, a positive one disruptive selection, and `Γ_de`
    correlational selection on the pair. -/
noncomputable def quadraticFitnessVec (w₀ : ℝ) (β : D → ℝ) (Γ : Matrix D D ℝ) (z : ι → D → ℝ) :
    ι → ℝ :=
  fun i => w₀ + ∑ k, β k * (z i k - meanVec z k) +
    ∑ k, ∑ l, Γ k l / 2 * ((z i k - meanVec z k) * (z i l - meanVec z l))

/-- Covariance of a quadratic fitness on several traits with any variable `g`. -/
theorem Cov_quadraticFitnessVec (w₀ : ℝ) (β : D → ℝ) (Γ : Matrix D D ℝ) (z : ι → D → ℝ)
    (g : ι → ℝ) :
    Cov[quadraticFitnessVec w₀ β Γ z, g] =
      ∑ k, β k * Cov[fun i => z i k, g] +
        ∑ k, ∑ l, Γ k l / 2 *
          Cov[fun i => (z i k - meanVec z k) * (z i l - meanVec z l), g] := by
  unfold quadraticFitnessVec
  rw [Cov_add_left', Cov_add_left', Cov_const_left, zero_add]
  simp only [Cov_finsetSum_left, Cov_const_mul_left, Cov_sub_const_left]

/-- The moments of a trait distribution, up to the fourth, are those of a normal distribution with
    the same covariance matrix: products of two deviations are uncorrelated with every trait, and
    covary with each other as `P_km P_ln + P_kn P_lm` (Isserlis 1918). -/
structure HasNormalMoments (z : ι → D → ℝ) : Prop where
  /-- No skewness: products of two deviations are uncorrelated with every trait. -/
  third : ∀ k l m, Cov[fun i => (z i k - meanVec z k) * (z i l - meanVec z l), fun i => z i m] = 0
  /-- Products of deviations covary as those of a normal distribution. -/
  fourth : ∀ k l m n, Cov[fun i => (z i k - meanVec z k) * (z i l - meanVec z l),
      fun i => (z i m - meanVec z m) * (z i n - meanVec z n)] =
    phenotypicMatrix z k m * phenotypicMatrix z l n +
      phenotypicMatrix z k n * phenotypicMatrix z l m

/-- **The selection differential measures the gradient** of a quadratic fitness surface when the
    moments are those of a normal distribution: `S = P β / W̄` (Lande & Arnold 1983). -/
theorem selectionDifferentialVec_quadraticFitnessVec {z : ι → D → ℝ}
    (hz : HasNormalMoments z) (w₀ : ℝ) (β : D → ℝ) (Γ : Matrix D D ℝ) :
    selectionDifferentialVec (quadraticFitnessVec w₀ β Γ z) z =
      (𝔼[quadraticFitnessVec w₀ β Γ z])⁻¹ • (phenotypicMatrix z *ᵥ β) := by
  funext d
  rw [Pi.smul_apply, smul_eq_mul, ← one_div]
  change 1 / 𝔼[quadraticFitnessVec w₀ β Γ z] * Cov[quadraticFitnessVec w₀ β Γ z, fun i => z i d] = _
  rw [Cov_quadraticFitnessVec]
  simp only [hz.third, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  simp only [mulVec, dotProduct, covMatrix]
  exact Finset.sum_congr rfl fun k _ => by rw [Cov_comm, mul_comm]

/-- **The selection differentials of products of deviations measure the curvature**: `C = P Γ P /
    W̄` when the moments are those of a normal distribution (Lande & Arnold 1983). -/
theorem quadraticSelectionDifferential_quadraticFitnessVec {z : ι → D → ℝ}
    (hz : HasNormalMoments z) (w₀ : ℝ) (β : D → ℝ) {Γ : Matrix D D ℝ} (hΓ : Γ.IsSymm) :
    quadraticSelectionDifferential (quadraticFitnessVec w₀ β Γ z) z =
      (𝔼[quadraticFitnessVec w₀ β Γ z])⁻¹ • (phenotypicMatrix z * Γ * phenotypicMatrix z) := by
  ext m n
  rw [Matrix.smul_apply, smul_eq_mul, ← one_div]
  change 1 / 𝔼[quadraticFitnessVec w₀ β Γ z] * Cov[quadraticFitnessVec w₀ β Γ z,
    fun i => (z i m - meanVec z m) * (z i n - meanVec z n)] = _
  rw [Cov_quadraticFitnessVec]
  have h3 : ∀ k, Cov[fun i => z i k, fun i => (z i m - meanVec z m) * (z i n - meanVec z n)] = 0 :=
    fun k => by rw [Cov_comm, hz.third]
  simp only [h3, mul_zero, Finset.sum_const_zero, zero_add, hz.fourth]
  congr 1
  have hP : ∀ k l, phenotypicMatrix z k l = phenotypicMatrix z l k := fun k l => Cov_comm _ _
  have hswap : ∑ k, ∑ l, Γ k l / 2 * (phenotypicMatrix z k n * phenotypicMatrix z l m) =
      ∑ k, ∑ l, Γ k l / 2 * (phenotypicMatrix z k m * phenotypicMatrix z l n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← hΓ.apply l k]
    ring
  simp only [mul_add, Finset.sum_add_distrib, hswap, Matrix.mul_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hP m l]
  ring

variable [DecidableEq D]

/-- The quadratic selection gradients `P⁻¹ C P⁻¹` of Lande & Arnold (1983): the curvature of
    relative fitness that the selection differentials of the products of deviations measure. -/
noncomputable def quadraticSelectionGradient (w : ι → ℝ) (z : ι → D → ℝ) : Matrix D D ℝ :=
  (phenotypicMatrix z)⁻¹ * quadraticSelectionDifferential w z * (phenotypicMatrix z)⁻¹

/-- **Directional gradients, recovered**: `P⁻¹ S = β / W̄`. -/
theorem selectionGradient_quadraticFitnessVec {z : ι → D → ℝ}
    (hz : HasNormalMoments z) (hP : IsUnit (phenotypicMatrix z).det) (w₀ : ℝ) (β : D → ℝ)
    (Γ : Matrix D D ℝ) :
    selectionGradient (quadraticFitnessVec w₀ β Γ z) z =
      (𝔼[quadraticFitnessVec w₀ β Γ z])⁻¹ • β := by
  rw [selectionGradient, selectionDifferentialVec_quadraticFitnessVec hz, mulVec_smul,
    mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec]

/-- **Quadratic gradients, recovered**: `P⁻¹ C P⁻¹ = Γ / W̄`, stabilizing, disruptive and
    correlational selection together (Lande & Arnold 1983). -/
theorem quadraticSelectionGradient_quadraticFitnessVec {z : ι → D → ℝ}
    (hz : HasNormalMoments z) (hP : IsUnit (phenotypicMatrix z).det) (w₀ : ℝ) (β : D → ℝ)
    {Γ : Matrix D D ℝ} (hΓ : Γ.IsSymm) :
    quadraticSelectionGradient (quadraticFitnessVec w₀ β Γ z) z =
      (𝔼[quadraticFitnessVec w₀ β Γ z])⁻¹ • Γ := by
  rw [quadraticSelectionGradient, quadraticSelectionDifferential_quadraticFitnessVec hz w₀ β hΓ,
    Matrix.mul_smul, Matrix.smul_mul, mul_assoc (phenotypicMatrix z) Γ,
    nonsing_inv_mul_cancel_left _ _ hP, mul_nonsing_inv_cancel_right _ _ hP]

end Vector

/-- Populations with normal moments exist: six individuals, of which one lies `√3` below the mean,
    one `√3` above it, and four at the mean. -/
theorem hasNormalMoments_six :
    HasNormalMoments fun (i : Fin 6) (_ : Unit) => ![-√3, √3, 0, 0, 0, 0] i := by
  have h2 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : meanVec (fun (i : Fin 6) (_ : Unit) => ![-√3, √3, 0, 0, 0, 0] i) = 0 := by
    funext u
    simp [meanVec, 𝔼_eq_sum, Fin.sum_univ_six]
  have hP : ∀ k l, phenotypicMatrix (fun (i : Fin 6) (_ : Unit) => ![-√3, √3, 0, 0, 0, 0] i) k l =
      1 := fun k l => by
    simp only [covMatrix, Cov_eq_sub, 𝔼_eq_sum, Fin.sum_univ_six]
    simp
    linarith
  constructor
  · intro k l m
    simp only [h0, Pi.zero_apply, sub_zero, Cov_eq_sub, 𝔼_eq_sum, Fin.sum_univ_six]
    simp
  · intro k l m n
    simp only [hP, h0, Pi.zero_apply, sub_zero, Cov_eq_sub, 𝔼_eq_sum, Fin.sum_univ_six]
    simp [h2]
    norm_num
