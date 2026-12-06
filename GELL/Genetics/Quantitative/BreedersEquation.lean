module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import GELL.Genetics.Quantitative.SelectionDifferential
public import GELL.Genetics.Quantitative.Heritability
public import GELL.Genetics.Quantitative.Robertson

@[expose] public section

/-!
# The breeder's equation

Derives the breeder's equation `R = S · h²` (Lush 1937) from Robertson's theorem and isolates the
exact discrepancy `Cov[ε, g]` where `ε` is the residual of fitness regressed on phenotype
(Morrissey, Kruuk & Wilson 2010; Queller 2017).

## References

* Lush, J. L. (1937). *Animal Breeding Plans*. Collegiate Press.
* Morrissey, M. B., Kruuk, L. E. B. & Wilson, A. J. (2010). The danger of applying the breeder's
  equation in observational studies of natural populations. *J. Evol. Biol.* 23, 2277–2288.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The breeder's equation formula, `R = S · h²`.
    Algebraically defined for any `w : ι → ℝ` (`E[w] = 0` makes both `robertsonTheorem` and
    `breedersEquation` vanish under Lean's `1 / 0 = 0`, which is why the iff theorem below needs
    `E[w] ≠ 0`); biologically, Wrightian fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def breedersEquation (w genotype phenotype : ι → ℝ) : ℝ :=
  selectionDifferential w phenotype * heritability genotype phenotype

/-- Exact discrepancy between Robertson's theorem and the breeder's equation:
    `Cov[w, g] = h² Cov[w, φ] + Cov[breedingResidual φ w, g]`
    (Morrissey et al. 2010). No assumption on `Var[φ]` is needed: if it is zero, `g` is
    constant and both sides are 0. -/
theorem Cov_breedingValue_eq_heritability_mul_add (w genotype phenotype : ι → ℝ) :
    Cov[w, breedingValue genotype phenotype] =
      heritability genotype phenotype * Cov[w, phenotype] +
        Cov[breedingResidual phenotype w, breedingValue genotype phenotype] := by
  rcases eq_or_ne Var[phenotype] 0 with h0 | hVarP
  · -- `Var[φ] = 0`: `g` is constant, so both sides are 0.
    have hc : Cov[genotype, phenotype] = 0 := Cov_eq_zero_of_Var_eq_zero genotype h0
    have hb : breedingValue genotype phenotype = fun _ => 𝔼[phenotype] := by
      funext i; simp [breedingValue, regressionSlope, hc]
    simp [hb, Cov_const_right, Cov_eq_zero_of_Var_eq_zero w h0]
  · conv_lhs => arg 1; rw [← breedingValue_add_breedingResidual phenotype w]
    rw [Cov_add_left]
    congr 1
    conv_lhs => arg 1; unfold breedingValue
    rw [Cov_affine_left, Cov_sub_const_left, Cov_self_breedingValue]
    unfold regressionSlope heritability
    rw [Cov_comm phenotype w]
    field_simp [hVarP]

/-- Deriving the breeder's equation from Robertson's theorem when the fitness residual
    does not covary with the breeding value (`Cov[breedingResidual φ w, g] = 0`). -/
theorem breedersEquation_derivation (w genotype phenotype : ι → ℝ)
    (h_unconfounded :
      Cov[breedingResidual phenotype w, breedingValue genotype phenotype] = 0) :
    robertsonTheorem w genotype phenotype =
      breedersEquation w genotype phenotype := by
  unfold robertsonTheorem breedersEquation selectionDifferential
  rw [Cov_breedingValue_eq_heritability_mul_add w genotype phenotype,
    h_unconfounded, add_zero]
  ring

/-- The breeder's equation agrees with Robertson's theorem exactly when the fitness
    residual does not covary with the breeding value. -/
theorem robertsonTheorem_eq_breedersEquation_iff (w genotype phenotype : ι → ℝ)
    (hw : 𝔼[w] ≠ 0) :
    robertsonTheorem w genotype phenotype = breedersEquation w genotype phenotype ↔
      Cov[breedingResidual phenotype w, breedingValue genotype phenotype] = 0 := by
  unfold robertsonTheorem breedersEquation selectionDifferential
  rw [Cov_breedingValue_eq_heritability_mul_add w genotype phenotype]
  constructor
  · intro h
    have h' := congrArg (fun t => 𝔼[w] * t) h
    field_simp at h'
    linarith
  · intro h
    rw [h, add_zero]
    ring

/-- When fitness is linear in the measured phenotype (`w = a + β φ`), the breeder's
    equation matches Robertson's theorem. -/
theorem breedersEquation_of_linearFitness (a β : ℝ) (genotype phenotype : ι → ℝ) :
    robertsonTheorem (fun i => a + β * phenotype i) genotype phenotype =
      breedersEquation (fun i => a + β * phenotype i) genotype phenotype := by
  refine breedersEquation_derivation _ genotype phenotype ?_
  rcases eq_or_ne Var[phenotype] 0 with h0 | hVarP
  · -- `Var[φ] = 0`: `g` is constant, so it does not covary with anything.
    have hc : Cov[genotype, phenotype] = 0 := Cov_eq_zero_of_Var_eq_zero genotype h0
    have hb : breedingValue genotype phenotype = fun _ => 𝔼[phenotype] := by
      funext i; simp [breedingValue, regressionSlope, hc]
    rw [hb, Cov_const_right]
  have hres : breedingResidual phenotype (fun i => a + β * phenotype i) = 0 := by
    funext i
    unfold breedingResidual breedingValue regressionSlope
    simp only [Pi.sub_apply, Pi.zero_apply, 𝔼_affine, Cov_affine_right, Cov_self]
    field_simp [hVarP]
    ring
  rw [hres]
  exact Cov_const_left 0 _

/-! ## Multi-predictor breeder's equation -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Multi-predictor breeder's equation `R = S · h²` using `generalHeritability`. -/
noncomputable def breedersEquation_multi (w : ι → ℝ) (x : κ → ι → ℝ) (phenotype : ι → ℝ)
    (β : κ → ℝ) : ℝ :=
  selectionDifferential w phenotype * generalHeritability x phenotype β

/-- Exact multi-predictor Morrissey discrepancy between Robertson's theorem and the breeder's
    equation under `IsNormalEquations x phenotype β`. -/
theorem Cov_generalMultiBreedingValue_eq_heritability_mul_add (w : ι → ℝ) (x : κ → ι → ℝ)
    (phenotype : ι → ℝ) (β : κ → ℝ) (hnorm : IsNormalEquations x phenotype β) :
    Cov[w, generalMultiBreedingValue x phenotype β] =
      generalHeritability x phenotype β * Cov[w, phenotype] +
        Cov[breedingResidual phenotype w, generalMultiBreedingValue x phenotype β] := by
  rcases eq_or_ne Var[phenotype] 0 with h0 | hVarP
  · have hA0 : Var[generalMultiBreedingValue x phenotype β] = 0 := by
      have hsplit := Var_eq_Var_generalMultiBreedingValue_add hnorm
      linarith [Var_nonneg (generalMultiBreedingValue x phenotype β),
        Var_nonneg (generalMultiBreedingResidual x phenotype β)]
    have hc1 := Cov_eq_zero_of_Var_eq_zero w hA0
    have hc2 := Cov_eq_zero_of_Var_eq_zero (breedingResidual phenotype w) hA0
    simp [hc1, hc2, generalHeritability, h0]
  · conv_lhs => arg 1; rw [← breedingValue_add_breedingResidual phenotype w]
    rw [Cov_add_left]
    congr 1
    conv_lhs => arg 1; unfold breedingValue
    rw [Cov_affine_left, Cov_sub_const_left, Cov_self_generalMultiBreedingValue hnorm]
    unfold regressionSlope generalHeritability
    rw [Cov_comm phenotype w]
    field_simp [hVarP]

/-- Deriving the multi-predictor breeder's equation from `robertsonTheorem_multi` when the
    fitness residual does not covary with the multi-predictor breeding value. -/
theorem breedersEquation_multi_derivation (w : ι → ℝ) (x : κ → ι → ℝ) (phenotype : ι → ℝ)
    (β : κ → ℝ) (hnorm : IsNormalEquations x phenotype β)
    (h_unconfounded :
      Cov[breedingResidual phenotype w, generalMultiBreedingValue x phenotype β] = 0) :
    robertsonTheorem_multi w x phenotype β = breedersEquation_multi w x phenotype β := by
  unfold robertsonTheorem_multi breedersEquation_multi selectionDifferential
  rw [Cov_generalMultiBreedingValue_eq_heritability_mul_add w x phenotype β hnorm,
    h_unconfounded, add_zero]
  ring

end MultiPredictor
