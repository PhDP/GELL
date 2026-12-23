module

public import GELL.Mathematics.Regression

@[expose] public section

/-!
# Breeding values

Least-squares linear projection of a trait onto one or more genetic predictors (Fisher 1918;
Falconer & Mackay 1996, ch. 7; Queller 2017). Breeding values and their residuals are the fits and
the residuals of a regression (`GELL.Mathematics.Regression`), under their genetic names:

* on one predictor, such as the dosage of an allele, `breedingValue` and `breedingResidual`;
* on several predictors together, such as the dosages of every allele at every locus,
  `jointBreedingValue` and `jointBreedingResidual`. It is defined for any predictors, in linkage
  disequilibrium (Bulmer 1971) or collinear, as the dosages of all the alleles of a locus are.

One predictor is the case of a family with a single member
(`breedingValue_eq_jointBreedingValue`).

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι]

/-- Breeding value of `φ` given predictor `x`: `g = E[φ] + β (x - E[x])`, the
    least-squares linear prediction of `φ` from `x`. -/
noncomputable abbrev breedingValue (x φ : ι → ℝ) : ι → ℝ :=
  regressionFit x φ

/-- Residual `φ - breedingValue x φ`: whatever the linear prediction leaves out. -/
noncomputable abbrev breedingResidual (x φ : ι → ℝ) : ι → ℝ :=
  regressionResidual x φ

/-- The breeding value of individual `i`: the mean plus the slope times its deviation. -/
theorem breedingValue_apply (x φ : ι → ℝ) (i : ι) :
    breedingValue x φ i = 𝔼[φ] + regressionSlope x φ * (x i - 𝔼[x]) := rfl

/-- `φ = breedingValue x φ + breedingResidual x φ`. -/
theorem breedingValue_add_breedingResidual (x φ : ι → ℝ) :
    breedingValue x φ + breedingResidual x φ = φ :=
  regressionFit_add_regressionResidual x φ

/-- With a predictor that does not vary (`Var[x] = 0`), every breeding value is the mean. -/
theorem breedingValue_of_Var_eq_zero {x : ι → ℝ} (h0 : Var[x] = 0) (φ : ι → ℝ) :
    breedingValue x φ = fun _ => 𝔼[φ] :=
  regressionFit_of_Var_eq_zero h0 φ

/-- With a predictor that does not covary with the trait, every breeding value is the mean. -/
theorem breedingValue_of_Cov_eq_zero {x φ : ι → ℝ} (h0 : Cov[x, φ] = 0) :
    breedingValue x φ = fun _ => 𝔼[φ] :=
  regressionFit_of_Cov_eq_zero h0

/-- The mean breeding value equals `E[φ]`. -/
theorem 𝔼_breedingValue (x φ : ι → ℝ) : 𝔼[breedingValue x φ] = 𝔼[φ] :=
  𝔼_regressionFit x φ

/-- The residual has mean zero. -/
theorem 𝔼_breedingResidual (x φ : ι → ℝ) : 𝔼[breedingResidual x φ] = 0 :=
  𝔼_regressionResidual x φ

/-- The breeding value has the same covariance with `x` as `φ` (including when `Var[x] = 0`). -/
theorem Cov_breedingValue (x φ : ι → ℝ) : Cov[x, breedingValue x φ] = Cov[x, φ] :=
  Cov_regressionFit x φ

/-- The residual is uncorrelated with `x`. -/
theorem Cov_breedingResidual (x φ : ι → ℝ) : Cov[x, breedingResidual x φ] = 0 :=
  Cov_regressionResidual x φ

/-- The residual is uncorrelated with the breeding value (Queller 2017). -/
theorem Cov_breedingResidual_breedingValue (x φ : ι → ℝ) :
    Cov[breedingResidual x φ, breedingValue x φ] = 0 :=
  Cov_regressionResidual_regressionFit x φ

/-! ### Variance explained -/

/-- Additive variance explained by predictor `x`: `Var[g] = Cov[x, φ]² / Var[x]`.
    Holds unconditionally under Lean's `c / 0 = 0` convention (`Var[x] = 0` gives `0 = 0`). -/
theorem Var_breedingValue (x φ : ι → ℝ) :
    Var[breedingValue x φ] = Cov[x, φ] ^ 2 / Var[x] :=
  Var_regressionFit x φ

/-- Additive variance is zero iff `Cov[x, φ] = 0` (including when `Var[x] = 0`). -/
theorem Var_breedingValue_eq_zero_iff (x φ : ι → ℝ) :
    Var[breedingValue x φ] = 0 ↔ Cov[x, φ] = 0 :=
  Var_regressionFit_eq_zero_iff x φ

/-- `Var[φ] = Var[g] + Var[residual]`. -/
theorem Var_eq_Var_breedingValue_add (x φ : ι → ℝ) :
    Var[φ] = Var[breedingValue x φ] + Var[breedingResidual x φ] :=
  Var_eq_Var_regressionFit_add x φ

/-- `Cov[φ, g] = Var[g]`. -/
theorem Cov_self_breedingValue (x φ : ι → ℝ) :
    Cov[φ, breedingValue x φ] = Var[breedingValue x φ] :=
  Cov_self_regressionFit x φ

/-! ### Genotype–environment covariance -/

/-- If `Cov[x, e] = 0`, regressing `g + e` on `x` shifts `breedingValue x g` by `E[e]`. -/
theorem breedingValue_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    breedingValue x (g + e) = fun i => breedingValue x g i + 𝔼[e] :=
  regressionFit_add_of_Cov_eq_zero x g e hCov

/-- An environmental part uncorrelated with the predictor does not change the additive
    variance. -/
theorem Var_breedingValue_add_of_Cov_eq_zero (x g e : ι → ℝ) (hCov : Cov[x, e] = 0) :
    Var[breedingValue x (g + e)] = Var[breedingValue x g] :=
  Var_regressionFit_add_of_Cov_eq_zero x g e hCov

/-! ### Several predictors -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- The breeding value of `φ` on all the predictors `x` together: the least-squares prediction
    of `φ` from them, `E[φ] + ∑ k, β k (x k - E[x k])` with the coefficients `β` of the multiple
    regression (`regressionCoefficients`). When the predictors are collinear, several `β` solve
    the normal equations, and they all give this breeding value
    (`linearFit_eq_multipleRegressionFit`). -/
noncomputable abbrev jointBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) : ι → ℝ :=
  multipleRegressionFit x φ

/-- Residual `φ - jointBreedingValue x φ`. -/
noncomputable abbrev jointBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ) : ι → ℝ :=
  multipleRegressionResidual x φ

/-- What the joint breeding value leaves out is uncorrelated with every predictor. -/
theorem Cov_jointBreedingResidual (x : κ → ι → ℝ) (φ : ι → ℝ) (j : κ) :
    Cov[x j, jointBreedingResidual x φ] = 0 :=
  Cov_multipleRegressionResidual x φ j

/-- Fisher's covariance identity for the joint breeding value: `Cov[φ, A] = Var[A]`. -/
theorem Cov_self_jointBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) :
    Cov[φ, jointBreedingValue x φ] = Var[jointBreedingValue x φ] :=
  Cov_self_multipleRegressionFit x φ

/-- `Var[φ] = Var[A] + Var[residual]`. -/
theorem Var_eq_Var_jointBreedingValue_add (x : κ → ι → ℝ) (φ : ι → ℝ) :
    Var[φ] = Var[jointBreedingValue x φ] + Var[jointBreedingResidual x φ] :=
  Var_eq_Var_multipleRegressionFit_add x φ

/-- Additive variance including the covariances between predictors (Bulmer 1971):
    `Var[A] = ∑_j ∑_k β_j β_k Cov[x_j, x_k]`. -/
theorem Var_jointBreedingValue (x : κ → ι → ℝ) (φ : ι → ℝ) :
    Var[jointBreedingValue x φ] = ∑ j, ∑ k,
      regressionCoefficients x φ j * regressionCoefficients x φ k * Cov[x j, x k] :=
  Var_linearFit x φ _

/-- When predictors are pairwise uncorrelated, total additive variance is the sum of the
    variances they explain one by one. Selection or assortative mating can correlate even unlinked
    loci (Bulmer 1971). -/
theorem Var_jointBreedingValue_of_uncorrelated {x : κ → ι → ℝ} (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    Var[jointBreedingValue x φ] = ∑ k, Var[breedingValue (x k) φ] :=
  Var_multipleRegressionFit_of_uncorrelated φ horth

/-- The breeding value on one predictor is the joint breeding value on a family with that single
    predictor. -/
theorem breedingValue_eq_jointBreedingValue (x φ : ι → ℝ) :
    breedingValue x φ = jointBreedingValue (fun _ : Unit => x) φ :=
  regressionFit_eq_multipleRegressionFit x φ

end MultiPredictor
