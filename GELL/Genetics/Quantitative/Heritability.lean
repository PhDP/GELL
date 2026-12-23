module

public import GELL.Genetics.Quantitative.VarianceDecomposition

@[expose] public section

/-!
# Narrow-sense and broad-sense heritability

Narrow-sense (`h² = V_A / V_P`) and broad-sense (`H² = V_G / V_P`) heritability (Fisher 1918;
Lush 1940, 1949; Falconer & Mackay 1996, ch. 8, 10). `heritability` regresses phenotype `P` on the
genetic score (including `Cov[x, E]`, which matters if offspring share the correlated environment);
`genotypicHeritability` projects `G` directly. They coincide when `Cov[x, E] = 0`.

Narrow-sense heritability lies between `0` and `1` in any population (`heritability_nonneg`,
`heritability_le_one`). Broad-sense heritability is at most the share of the variance that lies
between individuals, the repeatability, when genotypes and environments are uncorrelated
(`broadSenseHeritability_le_between_individuals`). How offspring resemble their parents is in
`GELL.Genetics.Quantitative.Relatives`.

## References

* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
* Lush, J. L. (1940). Intra-sire correlations or regressions of offspring on dam as a method of
  estimating heritability of characteristics. *Proc. Am. Soc. Anim. Prod.* 33, 293–301.
* Lush, J. L. (1949). Heritability of quantitative characters in farm animals. *Hereditas* 35
  (Suppl.), 356–375.
-/

variable {ι : Type*} [Fintype ι]

/-- Narrow-sense heritability `h² = Var[breedingValue x P] / Var[P]` (phenotypic regression).
    Returns `0` when `Var[P] = 0` (Lean's `c / 0 = 0`): a phenotypically invariant population
    gets `h² = 0`, although heritability is undefined there. -/
noncomputable def heritability (genotype phenotype : ι → ℝ) : ℝ :=
  Var[breedingValue genotype phenotype] / Var[phenotype]

/-- Direct-genetic narrow-sense heritability `Var[breedingValue x G] / Var[P]` (`0` when
    `Var[P] = 0`, a junk value). -/
noncomputable def genotypicHeritability (genotype genotypicValue phenotype : ι → ℝ) : ℝ :=
  Var[additiveGeneticValue genotype genotypicValue] / Var[phenotype]

/-- Narrow-sense heritability on several predictors together (`0` when `Var[P] = 0`, a junk
    value). -/
noncomputable def generalHeritability {κ : Type*} [Fintype κ]
    (x : κ → ι → ℝ) (phenotype : ι → ℝ) : ℝ :=
  Var[jointBreedingValue x phenotype] / Var[phenotype]

/-- Broad-sense heritability `H² = Var[G] / Var[P]` (`0` when `Var[P] = 0`, a junk
    value). -/
noncomputable def broadSenseHeritability (genotypicValue phenotype : ι → ℝ) : ℝ :=
  Var[genotypicValue] / Var[phenotype]

/-- Narrow-sense heritability never exceeds broad-sense heritability (`h² ≤ H²`). -/
theorem genotypicHeritability_le_broadSenseHeritability
    (genotype genotypicValue phenotype : ι → ℝ) :
    genotypicHeritability genotype genotypicValue phenotype ≤
      broadSenseHeritability genotypicValue phenotype := by
  unfold genotypicHeritability broadSenseHeritability
  refine div_le_div_of_nonneg_right ?_ (Var_nonneg phenotype)
  rw [Var_genotypicValue_decomp genotype genotypicValue]
  linarith [Var_nonneg (nonAdditiveGeneticDeviation genotype genotypicValue)]

/-- When `Cov[genotype, E] = 0`, phenotypic-regression and direct-genetic heritability coincide. -/
theorem heritability_eq_genotypicHeritability
    (genotype genotypicValue environment phenotype : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment)
    (h_ge : Cov[genotype, environment] = 0) :
    heritability genotype phenotype =
      genotypicHeritability genotype genotypicValue phenotype := by
  unfold heritability genotypicHeritability additiveGeneticValue
  rw [h_decomp, Var_breedingValue_add_of_Cov_eq_zero genotype genotypicValue environment h_ge]

/-- A part of a trait that satisfies Fisher's identity `Cov[φ, A] = Var[A]` has at most the
    variance of the trait. -/
theorem Var_div_Var_le_one_of_Cov_self {phenotype A : ι → ℝ} (hA : Cov[phenotype, A] = Var[A]) :
    Var[A] / Var[phenotype] ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Var_nonneg _)
  have h := Var_nonneg (phenotype - A)
  rw [Var_sub, hA] at h
  linarith

/-- Narrow-sense heritability is never negative. -/
theorem heritability_nonneg (genotype phenotype : ι → ℝ) : 0 ≤ heritability genotype phenotype :=
  div_nonneg (Var_nonneg _) (Var_nonneg _)

/-- Narrow-sense heritability is at most `1`. -/
theorem heritability_le_one (genotype phenotype : ι → ℝ) : heritability genotype phenotype ≤ 1 :=
  Var_div_Var_le_one_of_Cov_self (Cov_self_breedingValue genotype phenotype)

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Heritability on several predictors is never negative. -/
theorem generalHeritability_nonneg (x : κ → ι → ℝ) (phenotype : ι → ℝ) :
    0 ≤ generalHeritability x phenotype :=
  div_nonneg (Var_nonneg _) (Var_nonneg _)

/-- Heritability on several predictors is at most `1`. -/
theorem generalHeritability_le_one (x : κ → ι → ℝ) (phenotype : ι → ℝ) :
    generalHeritability x phenotype ≤ 1 :=
  Var_div_Var_le_one_of_Cov_self (Cov_self_jointBreedingValue x phenotype)

/-- Heritability on one predictor is that on a family with this single predictor. -/
theorem heritability_eq_generalHeritability (genotype phenotype : ι → ℝ) :
    heritability genotype phenotype = generalHeritability (fun _ : Unit => genotype) phenotype := by
  rw [heritability, generalHeritability, breedingValue_eq_jointBreedingValue]

end MultiPredictor

/-- **Repeatability bounds broad-sense heritability** (Falconer & Mackay 1996, ch. 8), when
    genotypes and environments are uncorrelated: what differs between individuals, from their
    repeated records, holds the genotypes and the general environments. Here `c i` is the
    individual that record `i` was taken from. -/
theorem broadSenseHeritability_le_between_individuals {κ : Type*} [DecidableEq κ] {c : ι → κ}
    {phenotype genotypicValue environment : ι → ℝ}
    (h_decomp : phenotype = genotypicValue + environment)
    (hG : ∀ i j, c i = c j → genotypicValue i = genotypicValue j)
    (h_ge : Cov[genotypicValue, environment] = 0) :
    broadSenseHeritability genotypicValue phenotype ≤
      Var[classMean c phenotype] / Var[phenotype] := by
  refine div_le_div_of_nonneg_right ?_ (Var_nonneg _)
  rw [Var_phenotype_between_individuals h_decomp hG, h_ge]
  linarith [Var_nonneg (generalEnvironmentalValue c environment)]
