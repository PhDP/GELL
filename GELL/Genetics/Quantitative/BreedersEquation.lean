module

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

variable {ι : Type*} [Fintype ι]

/-- The breeder's equation formula, `R = S · h²`.
    Algebraically defined for any `w : ι → ℝ` (`E[w] = 0` makes both `robertsonTheorem` and
    `breedersEquation` vanish under Lean's `1 / 0 = 0`, which is why the iff theorem below needs
    `E[w] ≠ 0`); biologically, Wrightian fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def breedersEquation (w genotype phenotype : ι → ℝ) : ℝ :=
  selectionDifferential w phenotype * heritability genotype phenotype

/-- **Robertson versus the breeder's equation, for any breeding value.** Let `A` be a part of the
    phenotype that satisfies Fisher's identity `Cov[φ, A] = Var[A]`, as breeding values on one or
    several predictors do. Then `Cov[w, A] = (Var[A] / Var[φ]) Cov[w, φ] + Cov[e_w, A]`, where
    `e_w` is the residual of the regression of fitness on the phenotype (Morrissey et al. 2010).
    No assumption on `Var[φ]` is needed: if it is zero, `A` is constant and both sides are 0. -/
theorem Cov_eq_heritability_mul_add_of_Cov_self {phenotype A : ι → ℝ}
    (hA : Cov[phenotype, A] = Var[A]) (w : ι → ℝ) :
    Cov[w, A] = Var[A] / Var[phenotype] * Cov[w, phenotype] +
      Cov[regressionResidual phenotype w, A] := by
  rcases eq_or_ne Var[phenotype] 0 with h0 | hVarP
  · -- `Var[φ] = 0`: `A` is constant, so both sides are 0.
    have hA0 : Var[A] = 0 := by
      rw [← hA, Cov_comm, Cov_eq_zero_of_Var_eq_zero A h0]
    rw [Cov_eq_zero_of_Var_eq_zero w hA0, Cov_eq_zero_of_Var_eq_zero _ hA0, hA0]
    simp
  · conv_lhs => arg 1; rw [← regressionFit_add_regressionResidual phenotype w]
    rw [Cov_add_left]
    congr 1
    conv_lhs => arg 1; unfold regressionFit
    rw [Cov_affine_left, Cov_sub_const_left, hA]
    unfold regressionSlope
    rw [Cov_comm phenotype w]
    field_simp [hVarP]

/-- Exact discrepancy between Robertson's theorem and the breeder's equation:
    `Cov[w, g] = h² Cov[w, φ] + Cov[breedingResidual φ w, g]`
    (Morrissey et al. 2010). No assumption on `Var[φ]` is needed: if it is zero, `g` is
    constant and both sides are 0. -/
theorem Cov_breedingValue_eq_heritability_mul_add (w genotype phenotype : ι → ℝ) :
    Cov[w, breedingValue genotype phenotype] =
      heritability genotype phenotype * Cov[w, phenotype] +
        Cov[breedingResidual phenotype w, breedingValue genotype phenotype] :=
  Cov_eq_heritability_mul_add_of_Cov_self (Cov_self_breedingValue genotype phenotype) w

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
theorem breedersEquation_of_linearFitness [Nonempty ι] (a β : ℝ) (genotype phenotype : ι → ℝ) :
    robertsonTheorem (fun i => a + β * phenotype i) genotype phenotype =
      breedersEquation (fun i => a + β * phenotype i) genotype phenotype := by
  refine breedersEquation_derivation _ genotype phenotype ?_
  rcases eq_or_ne Var[phenotype] 0 with h0 | hVarP
  · -- `Var[φ] = 0`: `g` is constant, so it does not covary with anything.
    rw [breedingValue_of_Cov_eq_zero (Cov_eq_zero_of_Var_eq_zero genotype h0), Cov_const_right]
  have hres : breedingResidual phenotype (fun i => a + β * phenotype i) = 0 := by
    funext i
    unfold breedingResidual regressionResidual regressionFit regressionSlope
    simp only [Pi.sub_apply, Pi.zero_apply, 𝔼_affine, Cov_affine_right, Cov_self]
    field_simp [hVarP]
    ring
  rw [hres]
  exact Cov_const_left 0 _

/-! ## Multi-predictor breeder's equation -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Multi-predictor breeder's equation `R = S · h²` using `generalHeritability`. -/
noncomputable def breedersEquationMulti (w : ι → ℝ) (x : κ → ι → ℝ) (phenotype : ι → ℝ) : ℝ :=
  selectionDifferential w phenotype * generalHeritability x phenotype

/-- Exact multi-predictor Morrissey discrepancy between Robertson's theorem and the breeder's
    equation. -/
theorem Cov_jointBreedingValue_eq_heritability_mul_add (w : ι → ℝ) (x : κ → ι → ℝ)
    (phenotype : ι → ℝ) :
    Cov[w, jointBreedingValue x phenotype] =
      generalHeritability x phenotype * Cov[w, phenotype] +
        Cov[breedingResidual phenotype w, jointBreedingValue x phenotype] :=
  Cov_eq_heritability_mul_add_of_Cov_self (Cov_self_jointBreedingValue x phenotype) w

/-- Deriving the multi-predictor breeder's equation from `robertsonTheoremMulti` when the
    fitness residual does not covary with the multi-predictor breeding value. -/
theorem breedersEquationMulti_derivation (w : ι → ℝ) (x : κ → ι → ℝ) (phenotype : ι → ℝ)
    (h_unconfounded :
      Cov[breedingResidual phenotype w, jointBreedingValue x phenotype] = 0) :
    robertsonTheoremMulti w x phenotype = breedersEquationMulti w x phenotype := by
  unfold robertsonTheoremMulti breedersEquationMulti selectionDifferential
  rw [Cov_jointBreedingValue_eq_heritability_mul_add w x phenotype, h_unconfounded, add_zero]
  ring

/-- The breeder's equation on one predictor is the multi-predictor equation on a family with that
    single predictor. -/
theorem breedersEquation_eq_breedersEquationMulti (w genotype phenotype : ι → ℝ) :
    breedersEquation w genotype phenotype =
      breedersEquationMulti w (fun _ : Unit => genotype) phenotype := by
  rw [breedersEquation, breedersEquationMulti, heritability_eq_generalHeritability]

end MultiPredictor
