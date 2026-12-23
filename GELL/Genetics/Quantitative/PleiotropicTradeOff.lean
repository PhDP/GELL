module

public import GELL.Genetics.Quantitative.MendelianTransmission
public import GELL.Genetics.Quantitative.Multivariate

@[expose] public section

/-!
# A genetic trade-off

Four diploid individuals, two traits and one pleiotropic locus with two alleles: the first allele
raises one trait and lowers the other. The phenotypic matrix is `P = 2 I`, both traits have
additive variance `1`, and the genetic covariance is `-1` (`pleiotropic_phenotypicMatrix`,
`pleiotropic_geneticMatrix`). Selection for both traits equally gives no response at all, and
selection twice as strong on the second trait makes the first one decline although it is selected
upward, while the second trait rises and mean fitness with it (`tradeOff_lande_response`,
`tradeOff_meanFitness_increases`): a genetic constraint along `ker G` (Blows & Hoffmann 2005),
invisible in the univariate variances.

## References

* Blows, M. W. & Hoffmann, A. A. (2005). A reassessment of genetic limits to evolutionary
  change. *Ecology* 86, 1371–1384.
-/

open Matrix

variable (b : BiallelicLocus)

/-- The genotypes of the four individuals at the pleiotropic locus: two homozygotes for each
    allele. -/
def pleiotropicGenotypes : Fin 4 → DiploidGenotype b.locus :=
  ![.mk b.allele₁ b.allele₁, .mk b.allele₁ b.allele₁, .mk b.allele₂ b.allele₂,
    .mk b.allele₂ b.allele₂]

/-- Four individuals (`N = 4 > D = 2`) with antagonistic breeding values (`g₁ = -g₀`). -/
def pleiotropicBreedingValues : Fin 4 → Fin 2 → ℝ :=
  ![![1, -1], ![1, -1], ![-1, 1], ![-1, 1]]

/-- Phenotypes `z = g + e` with `e₁ = e₀` orthogonal to `g`, giving `P = 2 I` (uncorrelated,
    full rank). -/
def pleiotropicPhenotypes : Fin 4 → Fin 2 → ℝ :=
  ![![2, 0], ![0, -2], ![0, 2], ![-2, 0]]

/-- The dosages of the first allele: `2, 2, 0, 0`. -/
theorem alleleDosage_pleiotropicGenotypes :
    alleleDosage b.allele₁ (pleiotropicGenotypes b) = ![2, 2, 0, 0] := by
  funext i
  fin_cases i <;> simp [alleleDosage, pleiotropicGenotypes, b.ne.symm]

/-- The breeding values of the example are those of the phenotypes on the dosage of the first
    allele. -/
theorem breedingValue_pleiotropicPhenotypes (d : Fin 2) :
    breedingValue (alleleDosage b.allele₁ (pleiotropicGenotypes b))
      (fun i => pleiotropicPhenotypes i d) = fun i => pleiotropicBreedingValues i d := by
  rw [alleleDosage_pleiotropicGenotypes]
  have hEx : 𝔼[(![2, 2, 0, 0] : Fin 4 → ℝ)] = 1 := by
    norm_num [𝔼_eq_sum, Fin.sum_univ_four]
  have hVx : Var[(![2, 2, 0, 0] : Fin 4 → ℝ)] = 1 := by
    rw [Var_eq_𝔼_sq_sub, hEx, 𝔼_eq_sum]
    norm_num [Fin.sum_univ_four]
  have hEz : 𝔼[fun j => pleiotropicPhenotypes j d] = 0 := by
    fin_cases d <;> norm_num [𝔼_eq_sum, Fin.sum_univ_four, pleiotropicPhenotypes]
  have hC : Cov[(![2, 2, 0, 0] : Fin 4 → ℝ), fun j => pleiotropicPhenotypes j d] = ![1, -1] d := by
    rw [Cov_eq_sub, hEx, hEz, 𝔼_eq_sum]
    fin_cases d <;> norm_num [Fin.sum_univ_four, pleiotropicPhenotypes]
  funext i
  unfold breedingValue regressionFit regressionSlope
  rw [hEz, hEx, hVx, hC]
  fin_cases d <;> fin_cases i <;> norm_num [pleiotropicBreedingValues]

/-- The covariance of two columns of a table of four individuals. -/
private theorem cov_four (f : Fin 4 → Fin 2 → ℝ) (d₁ d₂ : Fin 2) :
    Cov[fun i => f i d₁, fun i => f i d₂] =
      (f 0 d₁ * f 0 d₂ + f 1 d₁ * f 1 d₂ + f 2 d₁ * f 2 d₂ + f 3 d₁ * f 3 d₂) / 4 -
        ((f 0 d₁ + f 1 d₁ + f 2 d₁ + f 3 d₁) / 4) *
          ((f 0 d₂ + f 1 d₂ + f 2 d₂ + f 3 d₂) / 4) := by
  rw [Cov_eq_sub, 𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum]
  simp [Fin.sum_univ_four]

/-- The phenotypic matrix of the example is `2 I`: the traits are uncorrelated. -/
theorem pleiotropic_phenotypicMatrix :
    phenotypicMatrix pleiotropicPhenotypes = !![2, 0; 0, 2] := by
  ext d₁ d₂
  change Cov[_, _] = _
  rw [cov_four]
  fin_cases d₁ <;> fin_cases d₂ <;> norm_num [pleiotropicPhenotypes]

/-- The genetic matrix of the example: additive variance `1` for each trait and genetic
    covariance `-1`. -/
theorem pleiotropic_geneticMatrix :
    geneticMatrix pleiotropicBreedingValues = !![1, -1; -1, 1] := by
  ext d₁ d₂
  change Cov[_, _] = _
  rw [cov_four]
  fin_cases d₁ <;> fin_cases d₂ <;> norm_num [pleiotropicBreedingValues]

/-- Equal selection on both traits gives no response: `G ![1, 1] = 0`. -/
theorem pleiotropic_geneticMatrix_mulVec_one_one :
    geneticMatrix pleiotropicBreedingValues *ᵥ ![1, 1] = 0 := by
  rw [pleiotropic_geneticMatrix]
  ext d
  fin_cases d <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- Selection twice as strong on the second trait makes the first decline and the second rise:
    `G ![1, 2] = ![-1, 1]`. -/
theorem pleiotropic_geneticMatrix_mulVec_one_two :
    geneticMatrix pleiotropicBreedingValues *ᵥ ![1, 2] = ![-1, 1] := by
  rw [pleiotropic_geneticMatrix]
  ext d
  fin_cases d <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- Mean linear fitness in the example is its intercept: both traits have mean zero. -/
theorem 𝔼_linearFitness_pleiotropic (w₀ : ℝ) (β_abs : Fin 2 → ℝ) :
    𝔼[linearFitness w₀ β_abs pleiotropicPhenotypes] = w₀ := by
  unfold linearFitness
  rw [𝔼_add', 𝔼_const, 𝔼_finsetSum]
  have hzero : ∀ k : Fin 2, 𝔼[fun i => β_abs k * pleiotropicPhenotypes i k] = 0 := by
    intro k
    rw [𝔼_const_mul, 𝔼_eq_sum]
    fin_cases k <;> simp [Fin.sum_univ_four, pleiotropicPhenotypes]
  simp [hzero]

/-- The response of each trait of the example to linear selection is `(G β)_d / W̄`. -/
theorem pleiotropic_response (w₀ : ℝ) (β_abs : Fin 2 → ℝ) (d : Fin 2) :
    robertsonTheorem (linearFitness w₀ β_abs pleiotropicPhenotypes)
      (alleleDosage b.allele₁ (pleiotropicGenotypes b)) (fun i => pleiotropicPhenotypes i d) =
        (geneticMatrix pleiotropicBreedingValues *ᵥ β_abs) d / w₀ := by
  have hG : breedingValues (alleleDosage b.allele₁ (pleiotropicGenotypes b)) pleiotropicPhenotypes =
      pleiotropicBreedingValues :=
    funext fun i => funext fun d => congrFun (breedingValue_pleiotropicPhenotypes b d) i
  rw [robertsonTheorem_multivariate_lande, hG, 𝔼_linearFitness_pleiotropic]
  simp only [mulVec, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Direct selection upward, response downward.** Equal positive linear selection on the two
    traits (`β_abs = ![1, 1]`) leaves both unchanged, and `β_abs = ![1, 2]` lowers trait 0 by
    `1 / W̄`, despite positive direct selection on it, and raises trait 1 by as much. The fitness of
    all four individuals is nonnegative when `4 ≤ w₀`. -/
theorem tradeOff_lande_response (w₀ : ℝ) :
    (∀ d, robertsonTheorem (linearFitness w₀ ![1, 1] pleiotropicPhenotypes)
        (alleleDosage b.allele₁ (pleiotropicGenotypes b)) (fun i => pleiotropicPhenotypes i d) =
          0) ∧
      ∀ d, robertsonTheorem (linearFitness w₀ ![1, 2] pleiotropicPhenotypes)
        (alleleDosage b.allele₁ (pleiotropicGenotypes b)) (fun i => pleiotropicPhenotypes i d) =
          ![-1, 1] d / w₀ := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [pleiotropic_response, pleiotropic_geneticMatrix_mulVec_one_one, Pi.zero_apply, zero_div]
  · rw [pleiotropic_response, pleiotropic_geneticMatrix_mulVec_one_two]

/-- Mean fitness increases while trait 0 declines: under `β_abs = ![1, 2]`, the responses of the
    two traits together raise it by `1 / W̄`. -/
theorem tradeOff_meanFitness_increases (w₀ : ℝ) :
    ∑ d, (![1, 2] : Fin 2 → ℝ) d *
      robertsonTheorem (linearFitness w₀ ![1, 2] pleiotropicPhenotypes)
        (alleleDosage b.allele₁ (pleiotropicGenotypes b)) (fun i => pleiotropicPhenotypes i d) =
      1 / w₀ := by
  simp only [(tradeOff_lande_response b w₀).2, Fin.sum_univ_two]
  norm_num
  ring
