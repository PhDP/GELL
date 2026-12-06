module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import GELL.Genetics.Quantitative.BreedersEquation

@[expose] public section

/-!
# Stabilizing selection on a quadratic fitness surface

Moments and selection responses for `W(z) = W_max - (γ/2)(z - θ)²` (Lande & Arnold 1983; Lande &
Shannon 1996; Chevin, Lande & Mace 2010; quadratic approximation to the Gaussian fitness surface
of Lande 1976). Read as a continuous-time Malthusian growth rate `r(z)`, the mean and directional-
gradient formulas hold on all of `ℝ`; read as discrete-time Wrightian fitness `W(z)` (as required
for `selectedVariance`), they are local approximations where `0 ≤ W(z_i)`. Every identity is exact
for any finite population without assuming normality.

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
* Lande, R. & Arnold, S. J. (1983). The measurement of selection on correlated characters.
  *Evolution* 37, 1210–1226.
* Lande, R. & Shannon, S. (1996). The role of genetic variation in adaptation and population
  persistence in a changing environment. *Evolution* 50, 434–437.
* Rice, S. H. (2004). *Evolutionary Theory: Mathematical and Conceptual Foundations*. Sinauer.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Quadratic fitness (or Malthusian growth rate) with optimum `θ` and strength `γ`. -/
noncomputable def quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i => wmax - γ / 2 * (z i - θ) ^ 2

/-- Third central moment `μ₃ = E[(z - z̄)³]` (zero for any symmetric distribution). -/
noncomputable def thirdCentralMoment (z : ι → ℝ) : ℝ := 𝔼[fun i => (z i - 𝔼[z]) ^ 3]

/-- Mean quadratic fitness (or Malthusian growth rate) as a function of mean phenotype `m` and
    variance `P` (Lande & Shannon 1996; Chevin, Lande & Mace 2010). -/
noncomputable def meanQuadraticFitness (wmax γ θ P m : ℝ) : ℝ :=
  wmax - γ / 2 * ((m - θ) ^ 2 + P)

/-- Mean fitness is lowered by the standing variance load `(γ/2) Var[z]`
    (Lande & Shannon 1996; Chevin, Lande & Mace 2010). -/
theorem 𝔼_quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ) :
    𝔼[quadraticFitness wmax γ θ z] = meanQuadraticFitness wmax γ θ Var[z] 𝔼[z] := by
  unfold quadraticFitness meanQuadraticFitness
  rw [𝔼_sub', 𝔼_const, 𝔼_const_mul, 𝔼_sq_sub_const]
  ring

/-- `Cov[(z - z̄)², z] = μ₃`. -/
theorem Cov_sq_sub_𝔼 (z : ι → ℝ) :
    Cov[fun i => (z i - 𝔼[z]) ^ 2, z] = thirdCentralMoment z := by
  rw [← Cov_sub_const_right _ z 𝔼[z], Cov_eq_sub, 𝔼_sub_const, sub_self, mul_zero, sub_zero]
  rfl

/-- Selection covariance splits into directional pull `γ Var[z] (θ - z̄)` and skewness `-(γ/2) μ₃`. -/
theorem Cov_quadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ) :
    Cov[quadraticFitness wmax γ θ z, z]
      = γ * Var[z] * (θ - 𝔼[z]) - γ / 2 * thirdCentralMoment z := by
  have hcent : quadraticFitness wmax γ θ z = fun i =>
      (wmax - γ / 2 * (𝔼[z] - θ) ^ 2) +
        (-(γ * (𝔼[z] - θ)) * (z i - 𝔼[z]) + -(γ / 2) * (z i - 𝔼[z]) ^ 2) := by
    funext i; unfold quadraticFitness; ring
  rw [hcent, Cov_add_left', Cov_const_left, zero_add, Cov_add_left',
    Cov_const_mul_left, Cov_const_mul_left, Cov_sub_const_left, Cov_self, Cov_sq_sub_𝔼]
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
theorem hasDerivAt_log_meanQuadraticFitness (wmax γ θ : ℝ) (z : ι → ℝ)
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
      have hc : Cov[genotype, z] = 0 := Cov_eq_zero_of_Var_eq_zero genotype h0
      have hb : breedingValue genotype z = fun _ => 𝔼[z] := by
        funext i; simp [breedingValue, regressionSlope, hc]
      rw [hb, ← Cov_self, Cov_const_right]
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

/-- Phenotypic variance among selected parents weighted by relative discrete-time Wrightian fitness
    `w / E[w]` (biologically requires `0 ≤ w i` and `0 < E[w]`). -/
noncomputable def selectedVariance (w z : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * 𝔼[fun i => w i * (z i - (𝔼[z] + selectionDifferential w z)) ^ 2]

/-- General variance change under selection: `Cov[w, (z - z̄)²] / W̄ - S²`
    (Lande & Arnold 1983; Rice 2004). -/
theorem selectedVariance_sub_Var {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → ℝ) :
    selectedVariance w z - Var[z] =
      Cov[w, fun i => (z i - 𝔼[z]) ^ 2] / 𝔼[w] - selectionDifferential w z ^ 2 := by
  set S := selectionDifferential w z
  have hS : Cov[w, z] = 𝔼[w] * S := by
    unfold S selectionDifferential; field_simp [hW]
  have hexp : (fun i => w i * (z i - (𝔼[z] + S)) ^ 2) =
      fun i => w i * (z i - 𝔼[z]) ^ 2 + (-2 * S) * (w i * (z i - 𝔼[z])) + S ^ 2 * w i := by
    funext i; ring
  have hcov1 : 𝔼[fun i => w i * (z i - 𝔼[z]) ^ 2] =
      Cov[w, fun i => (z i - 𝔼[z]) ^ 2] + 𝔼[w] * Var[z] := by
    rw [Cov_eq_sub, ← Var_eq_𝔼_sq]; ring
  have hcov2 : 𝔼[fun i => w i * (z i - 𝔼[z])] = Cov[w, z] := by
    rw [← Cov_sub_const_right w z 𝔼[z], Cov_eq_sub, 𝔼_sub_const, sub_self, mul_zero, sub_zero]
  unfold selectedVariance
  change (1 / 𝔼[w]) * 𝔼[fun i => w i * (z i - (𝔼[z] + S)) ^ 2] - Var[z] = _
  rw [hexp, 𝔼_add', 𝔼_add', 𝔼_const_mul, 𝔼_const_mul, hcov1, hcov2, hS]
  field_simp [hW]
  ring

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

theorem selectedVariance_quadraticFitness_le_Var {wmax γ θ : ℝ} (hγ : 0 ≤ γ) {z : ι → ℝ}
    (hsym : thirdCentralMoment z = 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    selectedVariance (quadraticFitness wmax γ θ z) z ≤ Var[z] := by
  have h := selectedVariance_quadraticFitness_sub_Var hsym hW
  rw [neg_div] at h
  have h1 : 0 ≤ (γ / 2 * Var[fun i => (z i - 𝔼[z]) ^ 2]) / 𝔼[quadraticFitness wmax γ θ z] :=
    div_nonneg (mul_nonneg (div_nonneg hγ zero_le_two) (Var_nonneg _)) hW.le
  have h2 : 0 ≤ selectionDifferential (quadraticFitness wmax γ θ z) z ^ 2 := sq_nonneg _
  linarith
