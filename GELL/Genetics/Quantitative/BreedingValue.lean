module

public import Mathlib.Tactic.FieldSimp
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Breeding values

Least-squares linear projection of a trait onto one or more genetic predictors (Fisher 1918;
Falconer & Mackay 1996, ch. 7; Queller 2017). The single-predictor definitions work for any
numeric score; the multiple-predictor section solves the normal equations directly, accommodating
linkage disequilibrium (Bulmer 1971) and collinear multi-allelic dosages.

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Breeding value of `φ` given predictor `x`: `g = E[φ] + β (x - E[x])`, the
    least-squares linear prediction of `φ` from `x`. -/
noncomputable def breedingValue (x φ : ι → ℝ) : ι → ℝ :=
  fun i => 𝔼[φ] + regressionSlope x φ * (x i - 𝔼[x])

/-- Residual `φ - breedingValue x φ`: whatever the linear prediction leaves out. -/
noncomputable def breedingResidual (x φ : ι → ℝ) : ι → ℝ :=
  φ - breedingValue x φ

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- `φ = breedingValue x φ + breedingResidual x φ`. -/
theorem breedingValue_add_breedingResidual (x φ : ι → ℝ) :
    breedingValue x φ + breedingResidual x φ = φ :=
  add_sub_cancel _ _

/-- The mean breeding value equals `E[φ]`. -/
theorem 𝔼_breedingValue (x φ : ι → ℝ) :
    𝔼[breedingValue x φ] = 𝔼[φ] := by
  unfold breedingValue
  rw [𝔼_affine, 𝔼_sub_const, sub_self, mul_zero, add_zero]

/-- The residual has mean zero. -/
theorem 𝔼_breedingResidual (x φ : ι → ℝ) :
    𝔼[breedingResidual x φ] = 0 := by
  unfold breedingResidual
  rw [𝔼_sub, 𝔼_breedingValue, sub_self]

/-- The breeding value has the same covariance with `x` as `φ` (including when `Var[x] = 0`). -/
theorem Cov_breedingValue (x φ : ι → ℝ) :
    Cov[x, breedingValue x φ] = Cov[x, φ] := by
  rcases eq_or_ne Var[x] 0 with h0 | hVarX
  · have hb : breedingValue x φ = fun _ => 𝔼[φ] := by
      funext i; simp [breedingValue, regressionSlope, h0]
    rw [hb, Cov_const_right, Cov_comm, Cov_eq_zero_of_Var_eq_zero φ h0]
  · unfold breedingValue regressionSlope
    rw [Cov_affine_right, Cov_sub_const_right, Cov_self]
    exact div_mul_cancel₀ _ hVarX

/-- The residual is uncorrelated with `x`. -/
theorem Cov_breedingResidual (x φ : ι → ℝ) :
    Cov[x, breedingResidual x φ] = 0 := by
  unfold breedingResidual
  rw [Cov_sub_right, Cov_breedingValue x φ, sub_self]

/-- The residual is uncorrelated with the breeding value (Queller 2017). -/
theorem Cov_breedingResidual_breedingValue (x φ : ι → ℝ) :
    Cov[breedingResidual x φ, breedingValue x φ] = 0 := by
  unfold breedingValue
  rw [Cov_affine_right, Cov_sub_const_right, Cov_comm, Cov_breedingResidual x φ,
    mul_zero]

/-! ### Variance explained -/

/-- Additive variance explained by predictor `x`: `Var[g] = Cov[x, φ]² / Var[x]`.
    Holds unconditionally under Lean's `c / 0 = 0` convention (`Var[x] = 0` gives `0 = 0`). -/
theorem Var_breedingValue (x φ : ι → ℝ) :
    Var[breedingValue x φ] = Cov[x, φ] ^ 2 / Var[x] := by
  rcases eq_or_ne Var[x] 0 with h0 | hVarX
  · have hb : breedingValue x φ = fun _ => 𝔼[φ] := by
      funext i; simp [breedingValue, regressionSlope, h0]
    rw [hb, ← Cov_self, Cov_const_right, h0, div_zero]
  · unfold breedingValue
    rw [Var_affine, Var_sub_const]
    unfold regressionSlope
    field_simp

/-- Additive variance is zero iff `Cov[x, φ] = 0` (including when `Var[x] = 0`). -/
theorem Var_breedingValue_eq_zero_iff (x φ : ι → ℝ) :
    Var[breedingValue x φ] = 0 ↔ Cov[x, φ] = 0 := by
  rcases eq_or_ne Var[x] 0 with h0 | hVarX
  · have hb : breedingValue x φ = fun _ => 𝔼[φ] := by
      funext i; simp [breedingValue, regressionSlope, h0]
    simp [hb, ← Cov_self, Cov_const_right, Cov_comm x φ, Cov_eq_zero_of_Var_eq_zero φ h0]
  · rw [Var_breedingValue x φ, div_eq_zero_iff, or_iff_left hVarX, pow_eq_zero_iff two_ne_zero]

/-- A constant predictor (`Var[x] = 0`) explains zero variance. -/
theorem Var_breedingValue_of_Var_eq_zero {x : ι → ℝ} (h0 : Var[x] = 0) (φ : ι → ℝ) :
    Var[breedingValue x φ] = 0 := by
  have hb : breedingValue x φ = fun _ => 𝔼[φ] := by
    funext i; simp [breedingValue, regressionSlope, h0]
  rw [hb, ← Cov_self, Cov_const_right]

/-- `Var[φ] = Var[g] + Var[residual]`. -/
theorem Var_eq_Var_breedingValue_add (x φ : ι → ℝ) :
    Var[φ] = Var[breedingValue x φ] + Var[breedingResidual x φ] := by
  conv_lhs => rw [← breedingValue_add_breedingResidual x φ]
  rw [Var_add, Cov_comm, Cov_breedingResidual_breedingValue x φ]
  ring

omit [Nonempty ι] in
/-- If `φ = g + e` with `Cov[e, g] = 0`, then `Cov[φ, g] = Var[g]`. Holds for any orthogonal
    decomposition, such as the single- or multi-predictor breeding value. -/
theorem Cov_eq_Var_of_orthogonal {φ g e : ι → ℝ} (h : φ = g + e) (horth : Cov[e, g] = 0) :
    Cov[φ, g] = Var[g] := by
  rw [h, Cov_add_left, horth, add_zero, Cov_self]

/-- `Cov[φ, g] = Var[g]`. -/
theorem Cov_self_breedingValue (x φ : ι → ℝ) :
    Cov[φ, breedingValue x φ] = Var[breedingValue x φ] := by
  conv_lhs => arg 1; rw [← breedingValue_add_breedingResidual x φ]
  rw [Cov_add_left, Cov_breedingResidual_breedingValue, add_zero, Cov_self]

/-! ### Genotype–environment covariance -/

omit [Nonempty ι] in
/-- Covariance between `x` and `e` shifts the regression slope of `g + e` on `x` by
    `regressionSlope x e`. -/
theorem regressionSlope_add (x g e : ι → ℝ) :
    regressionSlope x (g + e) = regressionSlope x g + regressionSlope x e := by
  unfold regressionSlope
  rw [Cov_add_right, add_div]

omit [Nonempty ι] in
/-- If `Cov[x, e] = 0`, regressing `g + e` on `x` shifts `breedingValue x g` by `E[e]`. -/
theorem breedingValue_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    breedingValue x (g + e) = fun i => breedingValue x g i + 𝔼[e] := by
  have hre : regressionSlope x e = 0 := by rw [regressionSlope, hCov, zero_div]
  funext i
  unfold breedingValue
  rw [𝔼_add, regressionSlope_add, hre, add_zero]
  ring

theorem Var_breedingValue_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    Var[breedingValue x (g + e)] = Var[breedingValue x g] := by
  rw [breedingValue_add_of_Cov_eq_zero x g e hCov, Var_add_const]

/-! ### Multiple predictors -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Normal equations for multiple least-squares regression of `φ` on predictors `x` (holds under
    linkage disequilibrium and collinear multi-allelic dosages). -/
def IsNormalEquations (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) : Prop :=
  ∀ j, ∑ k, β k * Cov[x j, x k] = Cov[x j, φ]

/-- Multiple-regression breeding value `E[φ] + ∑ β_k (x_k - E[x_k])`. -/
noncomputable def generalMultiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) : ι → ℝ :=
  fun i => 𝔼[φ] + ∑ k, β k * (x k i - 𝔼[x k])

/-- Residual `φ - generalMultiBreedingValue x φ β`. -/
noncomputable def generalMultiBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) : ι → ℝ :=
  φ - generalMultiBreedingValue x φ β

theorem 𝔼_generalMultiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) :
    𝔼[generalMultiBreedingValue x φ β] = 𝔼[φ] := by
  unfold generalMultiBreedingValue
  rw [𝔼_add', 𝔼_const, 𝔼_finsetSum]
  have hz : ∀ k : κ, 𝔼[fun i => β k * (x k i - 𝔼[x k])] = 0 := fun k => by
    rw [𝔼_const_mul, 𝔼_sub_const, sub_self, mul_zero]
  simp [hz]

/-- The multiple-regression breeding residual has mean zero. -/
theorem 𝔼_generalMultiBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) :
    𝔼[generalMultiBreedingResidual x φ β] = 0 := by
  unfold generalMultiBreedingResidual
  rw [𝔼_sub, 𝔼_generalMultiBreedingValue, sub_self]

/-- Under the normal equations, `generalMultiBreedingValue` preserves covariance with each `x j`. -/
theorem Cov_generalMultiBreedingValue {x : κ → ι → ℝ} {φ : ι → ℝ} {β : κ → ℝ}
    (hnorm : IsNormalEquations x φ β) (j : κ) :
    Cov[x j, generalMultiBreedingValue x φ β] = Cov[x j, φ] := by
  unfold generalMultiBreedingValue
  rw [Cov_add_right', Cov_const_right, zero_add, Cov_finsetSum_right]
  have hterm : ∀ k, Cov[x j, fun i => β k * (x k i - 𝔼[x k])] = β k * Cov[x j, x k] := fun k => by
    rw [Cov_const_mul_right, Cov_sub_const_right]
  simp_rw [hterm]
  exact hnorm j

theorem Cov_generalMultiBreedingResidual {x : κ → ι → ℝ} {φ : ι → ℝ} {β : κ → ℝ}
    (hnorm : IsNormalEquations x φ β) (j : κ) :
    Cov[x j, generalMultiBreedingResidual x φ β] = 0 := by
  unfold generalMultiBreedingResidual
  rw [Cov_sub_right, Cov_generalMultiBreedingValue hnorm j, sub_self]

theorem Cov_generalMultiBreedingResidual_generalMultiBreedingValue
    {x : κ → ι → ℝ} {φ : ι → ℝ} {β : κ → ℝ} (hnorm : IsNormalEquations x φ β) :
    Cov[generalMultiBreedingResidual x φ β, generalMultiBreedingValue x φ β] = 0 := by
  unfold generalMultiBreedingValue
  rw [Cov_add_right', Cov_const_right, zero_add, Cov_finsetSum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Cov_const_mul_right, Cov_sub_const_right, Cov_comm,
    Cov_generalMultiBreedingResidual hnorm k, mul_zero]

/-- Fisher's covariance identity for the multi-predictor breeding value:
    `Cov[φ, A] = Var[A]` under the normal equations. -/
theorem Cov_self_generalMultiBreedingValue {x : κ → ι → ℝ} {φ : ι → ℝ} {β : κ → ℝ}
    (hnorm : IsNormalEquations x φ β) :
    Cov[φ, generalMultiBreedingValue x φ β] = Var[generalMultiBreedingValue x φ β] :=
  Cov_eq_Var_of_orthogonal (add_sub_cancel _ φ).symm
    (Cov_generalMultiBreedingResidual_generalMultiBreedingValue hnorm)

/-- Uniqueness of the multiple-regression breeding value: any two solutions `β₁`, `β₂` to the
    normal equations produce the same breeding-value vector, even when the predictors are
    collinear (such as multi-allelic dosages summing to `2` at each locus). -/
theorem generalMultiBreedingValue_eq_of_isNormalEquations {x : κ → ι → ℝ} {φ : ι → ℝ}
    {β₁ β₂ : κ → ℝ} (h1 : IsNormalEquations x φ β₁) (h2 : IsNormalEquations x φ β₂) :
    generalMultiBreedingValue x φ β₁ = generalMultiBreedingValue x φ β₂ := by
  set g₁ := generalMultiBreedingValue x φ β₁
  set g₂ := generalMultiBreedingValue x φ β₂
  have hdiff : g₁ - g₂ = fun i => ∑ k, (β₁ k - β₂ k) * (x k i - 𝔼[x k]) := by
    funext i
    simp only [g₁, g₂, Pi.sub_apply, generalMultiBreedingValue]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcov : ∀ k, Cov[x k, g₁ - g₂] = 0 := fun k => by
    rw [Cov_sub_right, Cov_generalMultiBreedingValue h1 k,
      Cov_generalMultiBreedingValue h2 k, sub_self]
  have hvar : Var[g₁ - g₂] = 0 := by
    rw [← Cov_self, hdiff, Cov_finsetSum_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Cov_const_mul_right, Cov_sub_const_right, ← hdiff, Cov_comm, hcov k, mul_zero]
  have hmean : 𝔼[g₁ - g₂] = 0 := by
    rw [𝔼_sub, 𝔼_generalMultiBreedingValue, 𝔼_generalMultiBreedingValue, sub_self]
  funext i
  have hi := eq_𝔼_of_Var_eq_zero hvar i
  rw [hmean] at hi
  exact sub_eq_zero.mp hi

/-- Additive variance including cross-predictor covariances (Bulmer 1971):
    `Var[A] = ∑_j ∑_k β_j β_k Cov[x_j, x_k]`. -/
theorem Var_generalMultiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) :
    Var[generalMultiBreedingValue x φ β] = ∑ j, ∑ k, β j * β k * Cov[x j, x k] := by
  unfold generalMultiBreedingValue
  rw [← Cov_self, Cov_add_left', Cov_const_left, zero_add, Cov_add_right', Cov_const_right,
    zero_add, Cov_comm, Cov_finsetSum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cov_comm, Cov_finsetSum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Cov_const_mul_left, Cov_const_mul_right, Cov_sub_const_left, Cov_sub_const_right]
  ring

theorem Var_eq_Var_generalMultiBreedingValue_add {x : κ → ι → ℝ} {φ : ι → ℝ} {β : κ → ℝ}
    (hnorm : IsNormalEquations x φ β) :
    Var[φ] = Var[generalMultiBreedingValue x φ β] + Var[generalMultiBreedingResidual x φ β] := by
  have hsum : generalMultiBreedingValue x φ β + generalMultiBreedingResidual x φ β = φ :=
    add_sub_cancel _ _
  conv_lhs => rw [← hsum]
  rw [Var_add, Cov_comm, Cov_generalMultiBreedingResidual_generalMultiBreedingValue hnorm]
  ring

/-- Sum of marginal regressions; equals the multiple regression when predictors are pairwise
    uncorrelated (`Cov[x j, x k] = 0` for `j ≠ k`). -/
noncomputable def multiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) : ι → ℝ :=
  generalMultiBreedingValue x φ (fun k => regressionSlope (x k) φ)

/-- Residual `φ - multiBreedingValue x φ`. -/
noncomputable def multiBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ) : ι → ℝ :=
  φ - multiBreedingValue x φ

/-- Pairwise uncorrelated predictors let marginal slopes solve the normal equations (note that
    selection or assortative mating can break this even for unlinked loci; Bulmer 1971). -/
theorem isNormalEquations_of_uncorrelated {x : κ → ι → ℝ} (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    IsNormalEquations x φ (fun k => regressionSlope (x k) φ) := by
  classical
  intro j
  have hterm : ∀ k, regressionSlope (x k) φ * Cov[x j, x k] =
      if k = j then Cov[x j, φ] else 0 := fun k => by
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      have h := Cov_breedingValue (x k) φ
      unfold breedingValue at h
      rwa [Cov_affine_right, Cov_sub_const_right] at h
    · rw [horth j k (Ne.symm hkj), mul_zero, ite_eq_right hkj]
  simp_rw [hterm, Fintype.sum_ite_eq' j (fun _ => Cov[x j, φ])]

theorem 𝔼_multiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) :
    𝔼[multiBreedingValue x φ] = 𝔼[φ] :=
  𝔼_generalMultiBreedingValue x φ _

theorem Cov_multiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) (k : κ) :
    Cov[x k, multiBreedingValue x φ] = Cov[x k, φ] :=
  Cov_generalMultiBreedingValue (isNormalEquations_of_uncorrelated φ horth) k

theorem Cov_multiBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) (k : κ) :
    Cov[x k, multiBreedingResidual x φ] = 0 :=
  Cov_generalMultiBreedingResidual (isNormalEquations_of_uncorrelated φ horth) k

theorem Cov_multiBreedingResidual_multiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    Cov[multiBreedingResidual x φ, multiBreedingValue x φ] = 0 :=
  Cov_generalMultiBreedingResidual_generalMultiBreedingValue
    (isNormalEquations_of_uncorrelated φ horth)

/-- When predictors are pairwise uncorrelated, total additive variance is the sum of single-predictor
    variances. -/
theorem Var_multiBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    Var[multiBreedingValue x φ] = ∑ k, Var[breedingValue (x k) φ] := by
  rw [← Cov_self]
  conv_lhs => arg 2; unfold multiBreedingValue generalMultiBreedingValue
  rw [Cov_add_right', Cov_const_right, zero_add, Cov_finsetSum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Cov_const_mul_right, Cov_sub_const_right, Cov_comm, Cov_multiBreedingValue x φ horth k]
  have hb : Var[breedingValue (x k) φ] = regressionSlope (x k) φ * Cov[x k, φ] := by
    rw [← Cov_self_breedingValue (x k) φ]
    conv_lhs => arg 2; unfold breedingValue
    rw [Cov_affine_right, Cov_sub_const_right, Cov_comm]
  rw [hb]

end MultiPredictor
