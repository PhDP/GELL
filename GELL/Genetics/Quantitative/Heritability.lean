module

public import Mathlib.Tactic.Linarith
public import GELL.Genetics.Quantitative.BreedingValue
public import GELL.Genetics.Quantitative.VarianceDecomposition

@[expose] public section

/-!
# Narrow-sense and broad-sense heritability

Narrow-sense (`h² = V_A / V_P`) and broad-sense (`H² = V_G / V_P`) heritability (Fisher 1918;
Lush 1940, 1949; Falconer & Mackay 1996, ch. 8, 10). `heritability` regresses phenotype `P` on the
genetic score (including `Cov[x, E]`, which matters if offspring share the correlated environment);
`genotypicHeritability` projects `G` directly. They coincide when `Cov[x, E] = 0`.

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

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Narrow-sense heritability `h² = Var[breedingValue x P] / Var[P]` (phenotypic regression).
    Returns `0` when `Var[P] = 0` (Lean's `c / 0 = 0`): a phenotypically invariant population
    gets `h² = 0`, although heritability is undefined there. -/
noncomputable def heritability (genotype phenotype : ι → ℝ) : ℝ :=
  Var[breedingValue genotype phenotype] / Var[phenotype]

/-- Direct-genetic narrow-sense heritability `Var[breedingValue x G] / Var[P]` (`0` when
    `Var[P] = 0`, a junk value). -/
noncomputable def genotypicHeritability (genotype genotypicValue phenotype : ι → ℝ) : ℝ :=
  Var[additiveGeneticValue genotype genotypicValue] / Var[phenotype]

/-- Multi-predictor narrow-sense heritability for normal-equation weights `β` (`0` when
    `Var[P] = 0`, a junk value). -/
noncomputable def generalHeritability {κ : Type*} [Fintype κ]
    (x : κ → ι → ℝ) (phenotype : ι → ℝ) (β : κ → ℝ) : ℝ :=
  Var[generalMultiBreedingValue x phenotype β] / Var[phenotype]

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
