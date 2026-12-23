module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Least-squares regression

The best linear prediction of a variable from one predictor (`regressionFit`) or from several
together (`multipleRegressionFit`), over a finite population. What the prediction leaves out is
uncorrelated with the predictors and with the prediction itself, so that the variances of the two
parts add up (`Var_eq_Var_regressionFit_add`, `Var_eq_Var_multipleRegressionFit_add`).

The slopes on several predictors solve the normal equations (`IsNormalEquations`). These always
have a solution (`exists_isNormalEquations`), and all their solutions give the same fit
(`linearFit_eq_multipleRegressionFit`), so that the fit is defined for any predictors, collinear
or constant. One predictor is the case of a family with a single member
(`regressionFit_eq_multipleRegressionFit`), and the fits on uncorrelated predictors add up
(`multipleRegressionFit_of_uncorrelated`).

`GELL.Genetics.Quantitative.BreedingValue` reads these fits as breeding values, and
`GELL.Genetics.Quantitative.VarianceDecomposition` as what measured variables of the environment
predict.

## References

* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι]

/-! ## One predictor -/

/-- The least-squares regression slope of `y` on `x`. Returns `0` when `Var[x] = 0` (Lean's
    `c / 0 = 0`): a predictor that does not vary predicts nothing. -/
noncomputable def regressionSlope (x y : ι → ℝ) : ℝ := Cov x y / Var[x]

/-- The fit of the least-squares regression of `y` on `x`: `E[y] + β (x - E[x])`, the best linear
    prediction of `y` from `x`. -/
noncomputable def regressionFit (x y : ι → ℝ) : ι → ℝ :=
  fun i => 𝔼[y] + regressionSlope x y * (x i - 𝔼[x])

/-- The residual of the regression of `y` on `x`: whatever the linear prediction leaves out. -/
noncomputable def regressionResidual (x y : ι → ℝ) : ι → ℝ :=
  y - regressionFit x y

/-- A variable is its fit plus its residual. -/
theorem regressionFit_add_regressionResidual (x y : ι → ℝ) :
    regressionFit x y + regressionResidual x y = y :=
  add_sub_cancel _ _

/-- The slope times the variance of the predictor is the covariance, also when the predictor
    does not vary. -/
theorem regressionSlope_mul_Var (x y : ι → ℝ) : regressionSlope x y * Var[x] = Cov[x, y] := by
  rcases eq_or_ne Var[x] 0 with h0 | hVar
  · rw [h0, mul_zero, Cov_comm, Cov_eq_zero_of_Var_eq_zero y h0]
  · rw [regressionSlope, div_mul_cancel₀ _ hVar]

/-- The slope of the regression of a sum is the sum of the slopes. -/
theorem regressionSlope_add (x g e : ι → ℝ) :
    regressionSlope x (g + e) = regressionSlope x g + regressionSlope x e := by
  unfold regressionSlope
  rw [Cov_add_right, add_div]

/-- A predictor that does not vary predicts the mean for everyone. -/
theorem regressionFit_of_Var_eq_zero {x : ι → ℝ} (h0 : Var[x] = 0) (y : ι → ℝ) :
    regressionFit x y = fun _ => 𝔼[y] := by
  funext i
  simp [regressionFit, regressionSlope, h0]

/-- A predictor that does not covary with the variable predicts the mean for everyone. -/
theorem regressionFit_of_Cov_eq_zero {x y : ι → ℝ} (h0 : Cov[x, y] = 0) :
    regressionFit x y = fun _ => 𝔼[y] := by
  funext i
  simp [regressionFit, regressionSlope, h0]

/-- The mean fit is the mean of the variable. -/
theorem 𝔼_regressionFit (x y : ι → ℝ) : 𝔼[regressionFit x y] = 𝔼[y] := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [𝔼]
  · unfold regressionFit
    rw [𝔼_affine, 𝔼_sub_self, mul_zero, add_zero]

/-- The residual has mean zero. -/
theorem 𝔼_regressionResidual (x y : ι → ℝ) : 𝔼[regressionResidual x y] = 0 := by
  unfold regressionResidual
  rw [𝔼_sub, 𝔼_regressionFit, sub_self]

/-- The covariance of any variable with the fit is the slope times its covariance with the
    predictor. -/
theorem Cov_regressionFit_right (z x y : ι → ℝ) :
    Cov[z, regressionFit x y] = regressionSlope x y * Cov[z, x] := by
  unfold regressionFit
  rw [Cov_affine_right, Cov_sub_const_right]

/-- The fit has the same covariance with the predictor as the variable (including when
    `Var[x] = 0`). -/
theorem Cov_regressionFit (x y : ι → ℝ) : Cov[x, regressionFit x y] = Cov[x, y] := by
  rw [Cov_regressionFit_right, Cov_self, regressionSlope_mul_Var]

/-- The residual is uncorrelated with the predictor. -/
theorem Cov_regressionResidual (x y : ι → ℝ) : Cov[x, regressionResidual x y] = 0 := by
  unfold regressionResidual
  rw [Cov_sub_right, Cov_regressionFit x y, sub_self]

/-- The residual is uncorrelated with the fit (Queller 2017). -/
theorem Cov_regressionResidual_regressionFit (x y : ι → ℝ) :
    Cov[regressionResidual x y, regressionFit x y] = 0 := by
  rw [Cov_regressionFit_right, Cov_comm, Cov_regressionResidual x y, mul_zero]

/-- The variance explained by the predictor: `Var[fit] = Cov[x, y]² / Var[x]`. Holds
    unconditionally under Lean's `c / 0 = 0` convention (`Var[x] = 0` gives `0 = 0`). -/
theorem Var_regressionFit (x y : ι → ℝ) : Var[regressionFit x y] = Cov[x, y] ^ 2 / Var[x] := by
  unfold regressionFit
  rw [Var_affine, Var_sub_const, sq, mul_assoc, regressionSlope_mul_Var, regressionSlope]
  ring

/-- The explained variance is zero iff `Cov[x, y] = 0` (including when `Var[x] = 0`). -/
theorem Var_regressionFit_eq_zero_iff (x y : ι → ℝ) :
    Var[regressionFit x y] = 0 ↔ Cov[x, y] = 0 := by
  rcases eq_or_ne Var[x] 0 with h0 | hVarX
  · simp [regressionFit_of_Var_eq_zero h0, Var_const, Cov_comm x y,
      Cov_eq_zero_of_Var_eq_zero y h0]
  · rw [Var_regressionFit x y, div_eq_zero_iff, or_iff_left hVarX, pow_eq_zero_iff two_ne_zero]

/-- A constant predictor (`Var[x] = 0`) explains zero variance. -/
theorem Var_regressionFit_of_Var_eq_zero {x : ι → ℝ} (h0 : Var[x] = 0) (y : ι → ℝ) :
    Var[regressionFit x y] = 0 := by
  rw [regressionFit_of_Var_eq_zero h0, Var_const]

/-- `Var[y] = Var[fit] + Var[residual]`. -/
theorem Var_eq_Var_regressionFit_add (x y : ι → ℝ) :
    Var[y] = Var[regressionFit x y] + Var[regressionResidual x y] := by
  conv_lhs => rw [← regressionFit_add_regressionResidual x y]
  rw [Var_add, Cov_comm, Cov_regressionResidual_regressionFit x y]
  ring

/-- If `y = g + e` with `Cov[e, g] = 0`, then `Cov[y, g] = Var[g]`. Holds for any orthogonal
    decomposition, such as the fit of a regression on one or several predictors. -/
theorem Cov_eq_Var_of_orthogonal {y g e : ι → ℝ} (h : y = g + e) (horth : Cov[e, g] = 0) :
    Cov[y, g] = Var[g] := by
  rw [h, Cov_add_left, horth, add_zero, Cov_self]

/-- `Cov[y, fit] = Var[fit]`. -/
theorem Cov_self_regressionFit (x y : ι → ℝ) :
    Cov[y, regressionFit x y] = Var[regressionFit x y] :=
  Cov_eq_Var_of_orthogonal (regressionFit_add_regressionResidual x y).symm
    (Cov_regressionResidual_regressionFit x y)

/-- If `Cov[x, e] = 0`, regressing `g + e` on `x` shifts the fit of `g` by `E[e]`. -/
theorem regressionFit_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    regressionFit x (g + e) = fun i => regressionFit x g i + 𝔼[e] := by
  have hre : regressionSlope x e = 0 := by rw [regressionSlope, hCov, zero_div]
  funext i
  unfold regressionFit
  rw [𝔼_add, regressionSlope_add, hre, add_zero]
  ring

/-- Adding a part uncorrelated with the predictor does not change the explained variance. -/
theorem Var_regressionFit_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    Var[regressionFit x (g + e)] = Var[regressionFit x g] := by
  rw [regressionFit_add_of_Cov_eq_zero x g e hCov, Var_add_const]

/-! ## Several predictors -/

section SeveralPredictors

variable {κ : Type*} [Fintype κ]

/-- The linear prediction of `y` from the predictors `x` with slopes `β`, through the means:
    `E[y] + ∑ β_k (x_k - E[x_k])`. -/
noncomputable def linearFit (x : κ → ι → ℝ) (y : ι → ℝ) (β : κ → ℝ) : ι → ℝ :=
  fun i => 𝔼[y] + ∑ k, β k * (x k i - 𝔼[x k])

/-- The normal equations for the slopes `β` of the least-squares regression of `y` on the
    predictors `x`, correlated or not. -/
def IsNormalEquations (x : κ → ι → ℝ) (y : ι → ℝ) (β : κ → ℝ) : Prop :=
  ∀ j, ∑ k, β k * Cov[x j, x k] = Cov[x j, y]

/-- The mean of a linear prediction is the mean of the variable, whatever the slopes. -/
theorem 𝔼_linearFit (x : κ → ι → ℝ) (y : ι → ℝ) (β : κ → ℝ) : 𝔼[linearFit x y β] = 𝔼[y] := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [𝔼]
  · unfold linearFit
    simp only [𝔼_add', 𝔼_const, 𝔼_finsetSum, 𝔼_const_mul, 𝔼_sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- The covariance of any variable with a linear prediction is that with the predictors, weighted
    by the slopes. -/
theorem Cov_linearFit_right (z : ι → ℝ) (x : κ → ι → ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    Cov[z, linearFit x y β] = ∑ k, β k * Cov[z, x k] := by
  unfold linearFit
  simp only [Cov_add_right', Cov_const_right, zero_add, Cov_finsetSum_right, Cov_const_mul_right,
    Cov_sub_const_right]

/-- The variance of a linear prediction, with the covariances between its predictors:
    `∑_j ∑_k β_j β_k Cov[x_j, x_k]`. -/
theorem Var_linearFit (x : κ → ι → ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    Var[linearFit x y β] = ∑ j, ∑ k, β j * β k * Cov[x j, x k] := by
  rw [← Cov_self, Cov_linearFit_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cov_comm, Cov_linearFit_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- Under the normal equations, a linear prediction has the same covariance with each predictor
    as the variable. -/
theorem Cov_linearFit {x : κ → ι → ℝ} {y : ι → ℝ} {β : κ → ℝ} (h : IsNormalEquations x y β)
    (j : κ) : Cov[x j, linearFit x y β] = Cov[x j, y] := by
  rw [Cov_linearFit_right, h j]

/-- **All the solutions of the normal equations give the same prediction**, even when the
    predictors are collinear. -/
theorem linearFit_eq_of_isNormalEquations {x : κ → ι → ℝ} {y : ι → ℝ} {β₁ β₂ : κ → ℝ}
    (h₁ : IsNormalEquations x y β₁) (h₂ : IsNormalEquations x y β₂) :
    linearFit x y β₁ = linearFit x y β₂ := by
  have hvar : Var[linearFit x y β₁ - linearFit x y β₂] = 0 := by
    have hcov : ∀ β : κ → ℝ,
        Cov[linearFit x y β₁ - linearFit x y β₂, linearFit x y β] = 0 := fun β => by
      rw [Cov_linearFit_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Cov_comm, Cov_sub_right, Cov_linearFit h₁, Cov_linearFit h₂, sub_self, mul_zero]
    rw [← Cov_self, Cov_sub_right, hcov, hcov, sub_zero]
  funext i
  have hi := eq_𝔼_of_Var_eq_zero hvar i
  rw [𝔼_sub, 𝔼_linearFit, 𝔼_linearFit, sub_self] at hi
  exact sub_eq_zero.mp hi

/-- **The normal equations always have a solution.** The centred variable is projected on the span
    of the centred predictors; the coordinates of the projection solve the normal equations,
    whatever the predictors: collinear, constant, or correlated. -/
theorem exists_isNormalEquations (x : κ → ι → ℝ) (y : ι → ℝ) :
    ∃ β : κ → ℝ, IsNormalEquations x y β := by
  -- The centred variables, as vectors over the individuals.
  obtain ⟨c, hc⟩ : ∃ c : (ι → ℝ) → EuclideanSpace ℝ ι,
      c = fun f => WithLp.toLp 2 fun i => f i - 𝔼[f] := ⟨_, rfl⟩
  have hinner : ∀ f g, inner ℝ (c f) (c g) / Fintype.card ι = Cov[g, f] := fun f g => by
    rw [hc, EuclideanSpace.inner_toLp_toLp, Cov, 𝔼_eq_sum fun i => (g i - 𝔼[g]) * (f i - 𝔼[f])]
    simp [dotProduct]
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.span ℝ (Set.range fun k => c (x k))).starProjection_apply_mem (c y))
  refine ⟨β, fun j => ?_⟩
  -- What the projection leaves out is orthogonal to every centred predictor.
  have horth := Submodule.starProjection_inner_eq_zero (K := Submodule.span ℝ
    (Set.range fun k => c (x k))) (c y) (c (x j)) (Submodule.subset_span ⟨j, rfl⟩)
  rw [← hβ, inner_sub_left, sum_inner, sub_eq_zero] at horth
  simp only [real_inner_smul_left] at horth
  simp only [← hinner, mul_div_assoc', ← Finset.sum_div]
  rw [horth]

/-- Coefficients of the multiple regression of `y` on the predictors `x`: a solution of the
    normal equations. When the predictors are collinear the coefficients are not unique, but
    the fit they give is. -/
noncomputable def regressionCoefficients (x : κ → ι → ℝ) (y : ι → ℝ) : κ → ℝ :=
  Classical.choose (exists_isNormalEquations x y)

/-- The regression coefficients solve the normal equations. -/
theorem isNormalEquations_regressionCoefficients (x : κ → ι → ℝ) (y : ι → ℝ) :
    IsNormalEquations x y (regressionCoefficients x y) :=
  Classical.choose_spec (exists_isNormalEquations x y)

/-- The fit of the least-squares regression of `y` on all the predictors `x` together: the best
    linear prediction of `y` from them, defined for any predictors. -/
noncomputable def multipleRegressionFit (x : κ → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  linearFit x y (regressionCoefficients x y)

/-- The residual of the regression of `y` on all the predictors `x` together. -/
noncomputable def multipleRegressionResidual (x : κ → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  y - multipleRegressionFit x y

/-- Any solution of the normal equations gives the fit. -/
theorem linearFit_eq_multipleRegressionFit {x : κ → ι → ℝ} {y : ι → ℝ} {β : κ → ℝ}
    (h : IsNormalEquations x y β) : linearFit x y β = multipleRegressionFit x y :=
  linearFit_eq_of_isNormalEquations h (isNormalEquations_regressionCoefficients x y)

/-- A variable is its fit plus its residual. -/
theorem multipleRegressionFit_add_multipleRegressionResidual (x : κ → ι → ℝ) (y : ι → ℝ) :
    multipleRegressionFit x y + multipleRegressionResidual x y = y :=
  add_sub_cancel _ _

/-- The mean fit is the mean of the variable. -/
theorem 𝔼_multipleRegressionFit (x : κ → ι → ℝ) (y : ι → ℝ) :
    𝔼[multipleRegressionFit x y] = 𝔼[y] :=
  𝔼_linearFit x y _

/-- The residual has mean zero. -/
theorem 𝔼_multipleRegressionResidual (x : κ → ι → ℝ) (y : ι → ℝ) :
    𝔼[multipleRegressionResidual x y] = 0 := by
  rw [multipleRegressionResidual, 𝔼_sub, 𝔼_multipleRegressionFit, sub_self]

/-- The fit has the same covariance with each predictor as the variable. -/
theorem Cov_multipleRegressionFit (x : κ → ι → ℝ) (y : ι → ℝ) (j : κ) :
    Cov[x j, multipleRegressionFit x y] = Cov[x j, y] :=
  Cov_linearFit (isNormalEquations_regressionCoefficients x y) j

/-- The residual is uncorrelated with every predictor. -/
theorem Cov_multipleRegressionResidual (x : κ → ι → ℝ) (y : ι → ℝ) (j : κ) :
    Cov[x j, multipleRegressionResidual x y] = 0 := by
  rw [multipleRegressionResidual, Cov_sub_right, Cov_multipleRegressionFit, sub_self]

/-- The residual is uncorrelated with every linear prediction from the predictors. -/
theorem Cov_multipleRegressionResidual_linearFit (x : κ → ι → ℝ) (y z : ι → ℝ) (β : κ → ℝ) :
    Cov[multipleRegressionResidual x y, linearFit x z β] = 0 := by
  rw [Cov_linearFit_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Cov_comm, Cov_multipleRegressionResidual, mul_zero]

/-- The residual is uncorrelated with the fit. -/
theorem Cov_multipleRegressionResidual_multipleRegressionFit (x : κ → ι → ℝ) (y : ι → ℝ) :
    Cov[multipleRegressionResidual x y, multipleRegressionFit x y] = 0 :=
  Cov_multipleRegressionResidual_linearFit x y y _

/-- `Cov[y, fit] = Var[fit]`. -/
theorem Cov_self_multipleRegressionFit (x : κ → ι → ℝ) (y : ι → ℝ) :
    Cov[y, multipleRegressionFit x y] = Var[multipleRegressionFit x y] :=
  Cov_eq_Var_of_orthogonal (multipleRegressionFit_add_multipleRegressionResidual x y).symm
    (Cov_multipleRegressionResidual_multipleRegressionFit x y)

/-- `Var[y] = Var[fit] + Var[residual]`. -/
theorem Var_eq_Var_multipleRegressionFit_add (x : κ → ι → ℝ) (y : ι → ℝ) :
    Var[y] = Var[multipleRegressionFit x y] + Var[multipleRegressionResidual x y] := by
  conv_lhs => rw [← multipleRegressionFit_add_multipleRegressionResidual x y]
  rw [Var_add, Cov_comm, Cov_multipleRegressionResidual_multipleRegressionFit]
  ring

/-- Adding a part uncorrelated with every predictor shifts the fit by the mean of that part. -/
theorem multipleRegressionFit_add_of_Cov_eq_zero (x : κ → ι → ℝ) (y e : ι → ℝ)
    (h : ∀ k, Cov[x k, e] = 0) :
    multipleRegressionFit x (y + e) = fun i => multipleRegressionFit x y i + 𝔼[e] := by
  have hn : IsNormalEquations x (y + e) (regressionCoefficients x y) := fun j => by
    rw [isNormalEquations_regressionCoefficients x y j, Cov_add_right, h j, add_zero]
  rw [← linearFit_eq_multipleRegressionFit hn]
  funext i
  simp only [linearFit, multipleRegressionFit, 𝔼_add]
  ring

/-- **A linear response is recovered.** The fit of a variable that is a linear function of the
    predictors is that variable. -/
theorem multipleRegressionFit_of_linear (x : κ → ι → ℝ) (a : ℝ) (β : κ → ℝ) :
    multipleRegressionFit x (fun i => a + ∑ k, β k * x k i) = fun i => a + ∑ k, β k * x k i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  have hn : IsNormalEquations x (fun i => a + ∑ k, β k * x k i) β := fun j => by
    simp only [Cov_add_right', Cov_const_right, zero_add, Cov_finsetSum_right,
      Cov_const_mul_right]
  rw [← linearFit_eq_multipleRegressionFit hn]
  funext i
  simp only [linearFit, 𝔼_add', 𝔼_const, 𝔼_finsetSum, 𝔼_const_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-! ### Uncorrelated predictors, and a single one -/

/-- With pairwise uncorrelated predictors, the slopes on each predictor alone solve the normal
    equations. -/
theorem isNormalEquations_of_uncorrelated {x : κ → ι → ℝ} (y : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    IsNormalEquations x y fun k => regressionSlope (x k) y := by
  intro j
  rw [Finset.sum_eq_single j (fun k _ hkj => by rw [horth j k hkj.symm, mul_zero])
    fun h => absurd (Finset.mem_univ j) h, Cov_self, regressionSlope_mul_Var]

/-- With pairwise uncorrelated predictors, each slope of the fit is the slope on that predictor
    alone. -/
theorem multipleRegressionFit_of_uncorrelated {x : κ → ι → ℝ} (y : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    multipleRegressionFit x y = linearFit x y fun k => regressionSlope (x k) y :=
  (linearFit_eq_multipleRegressionFit (isNormalEquations_of_uncorrelated y horth)).symm

/-- With pairwise uncorrelated predictors, the variances explained by each predictor alone
    add up. -/
theorem Var_multipleRegressionFit_of_uncorrelated {x : κ → ι → ℝ} (y : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    Var[multipleRegressionFit x y] = ∑ k, Var[regressionFit (x k) y] := by
  rw [← Cov_self_multipleRegressionFit, multipleRegressionFit_of_uncorrelated y horth,
    Cov_linearFit_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Cov_self_regressionFit, Cov_regressionFit_right]

/-- **One predictor is a family of one.** The fit on a single predictor is the fit on the family
    that holds only that predictor. -/
theorem regressionFit_eq_multipleRegressionFit (x y : ι → ℝ) :
    regressionFit x y = multipleRegressionFit (fun _ : Unit => x) y := by
  rw [multipleRegressionFit_of_uncorrelated y fun j k h => absurd (Subsingleton.elim j k) h]
  funext i
  simp [regressionFit, linearFit]

end SeveralPredictors
