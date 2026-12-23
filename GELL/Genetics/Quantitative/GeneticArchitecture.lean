module

public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Genetics.Quantitative.VarianceDecomposition

@[expose] public section

/-!
# Genetic architecture

Connects Mendelian genotypes (`DiploidGenotype`, `MultiLocus`) and Hardy–Weinberg proportions to
`BreedingValue` and `VarianceDecomposition` (Fisher 1918; Falconer & Mackay 1996, ch. 7–8):
Falconer's `(m, a, d)` scale, Fisher's average effect `α = a + d(q - p)`, `V_A = 2pqα²`,
`V_D = (2pqd)²`, and additive multi-locus traits. The breeding value of a whole genome is the
least-squares prediction from the dosages of every allele at every locus
(`multiLocusDosageBreedingValue`).

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
-/

/-! ## Single biallelic locus -/

namespace BiallelicLocus

variable (b : BiallelicLocus)

/-- Averaging any diploid function `F` over Hardy–Weinberg proportions at a biallelic locus gives
    `p² F(AA) + 2pq F(Aa) + q² F(aa)`. -/
theorem sum_mul_hardyWeinberg_eq (p : AlleleFreq b.locus)
    (F : DiploidGenotype b.locus → ℝ) :
    ∑ g, F g * hardyWeinberg p g =
      p.freq b.allele₁ ^ 2 * F (DiploidGenotype.mk b.allele₁ b.allele₁) +
        2 * p.freq b.allele₁ * p.freq b.allele₂ * F (DiploidGenotype.mk b.allele₁ b.allele₂) +
        p.freq b.allele₂ ^ 2 * F (DiploidGenotype.mk b.allele₂ b.allele₂) := by
  rw [← FreqDist.expect_eq_sum_mul, expect_hardyWeinberg]
  simp only [FreqDist.expect, b.sum_alleles, DiploidGenotype.mk_comm b.allele₂ b.allele₁]
  simp only [AlleleFreq.freq]
  ring

/-- Falconer's `(m, a, d)` parameterization of genotypic value at a biallelic locus:
    `m + a` for `AA`, `m + d` for `Aa`, and `m - a` for `aa`. -/
def genotypicVal (m a d : ℝ) (g : DiploidGenotype b.locus) : ℝ :=
  if DiploidGenotype.dose b.allele₁ g = 2 then m + a
  else if DiploidGenotype.dose b.allele₁ g = 1 then m + d
  else m - a

/-- The genotypic value of the homozygote of the first allele is `m + a`. -/
@[simp] theorem genotypicVal_AA (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.allele₁ b.allele₁) = m + a := by
  simp [genotypicVal]

/-- The genotypic value of the heterozygote is `m + d`. -/
@[simp] theorem genotypicVal_Aa (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.allele₁ b.allele₂) = m + d := by
  have hne : b.allele₂ ≠ b.allele₁ := b.ne.symm
  simp [genotypicVal, hne]

/-- The genotypic value of the homozygote of the second allele is `m - a`. -/
@[simp] theorem genotypicVal_aa (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.allele₂ b.allele₂) = m - a := by
  have hne : b.allele₂ ≠ b.allele₁ := b.ne.symm
  simp [genotypicVal, hne]

/-- Fisher's average effect of an allele substitution: `α = a + d(q - p)`. -/
def averageEffect (p : AlleleFreq b.locus) (a d : ℝ) : ℝ :=
  a + d * (p.freq b.allele₂ - p.freq b.allele₁)

/-- Mean genotypic value under Hardy–Weinberg: `m + a(p - q) + 2pqd`
    (Falconer & Mackay 1996, eq. 7.2, with baseline `m`). -/
theorem meanGenotypicVal_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (hardyWeinberg p).expect (b.genotypicVal m a d) =
      m + a * (p.freq b.allele₁ - p.freq b.allele₂) +
        2 * p.freq b.allele₁ * p.freq b.allele₂ * d := by
  have hpq := b.freq_add_eq_one p
  rw [FreqDist.expect_eq_sum_mul, b.sum_mul_hardyWeinberg_eq, b.genotypicVal_AA,
    b.genotypicVal_Aa, b.genotypicVal_aa]
  calc p.freq b.allele₁ ^ 2 * (m + a) +
        2 * p.freq b.allele₁ * p.freq b.allele₂ * (m + d) +
        p.freq b.allele₂ ^ 2 * (m - a)
      = m * (p.freq b.allele₁ + p.freq b.allele₂) ^ 2 +
          a * (p.freq b.allele₁ + p.freq b.allele₂) * (p.freq b.allele₁ - p.freq b.allele₂) +
          2 * p.freq b.allele₁ * p.freq b.allele₂ * d := by ring
    _ = m + a * (p.freq b.allele₁ - p.freq b.allele₂) +
          2 * p.freq b.allele₁ * p.freq b.allele₂ * d := by rw [hpq]; ring

/-- Finite allele-frequency change under Hardy–Weinberg and dominance: changing `p` to `p'`,
    with `Δp = p'(A) - p(A)`, shifts the mean genotypic value by `2 α(p) Δp - 2 d (Δp)²`. Thus
    under dominance (`d ≠ 0`), even random mating leaves a `-2 d (Δp)²` non-linear shift beyond
    the parental average-effect prediction `2 α Δp`. -/
theorem meanGenotypicVal_hardyWeinberg_diff (p p' : AlleleFreq b.locus) (m a d : ℝ) :
    (hardyWeinberg p').expect (b.genotypicVal m a d) -
        (hardyWeinberg p).expect (b.genotypicVal m a d) =
      2 * b.averageEffect p a d * (p'.freq b.allele₁ - p.freq b.allele₁) -
        2 * d * (p'.freq b.allele₁ - p.freq b.allele₁) ^ 2 := by
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith [b.freq_add_eq_one p]
  have hq' : p'.freq b.allele₂ = 1 - p'.freq b.allele₁ := by linarith [b.freq_add_eq_one p']
  rw [b.meanGenotypicVal_hardyWeinberg p', b.meanGenotypicVal_hardyWeinberg p]
  simp only [averageEffect, hq, hq']
  ring

/-- Mean genotypic value at a biallelic locus with Wright's inbreeding coefficient `F`:
    `P_F(AA) = p² + pqF`, `P_F(Aa) = 2pq(1 - F)`, `P_F(aa) = q² + pqF`, giving
    `M_F = m + a(p - q) + 2pqd(1 - F)` (Falconer & Mackay 1996, ch. 14). It is the mean over
    the inbred genotype distribution (`expect_genotypicVal_inbredDist`). -/
noncomputable def meanGenotypicValInbred (p : AlleleFreq b.locus) (m a d F : ℝ) : ℝ :=
  (p.freq b.allele₁ ^ 2 + p.freq b.allele₁ * p.freq b.allele₂ * F) * (m + a) +
    (2 * p.freq b.allele₁ * p.freq b.allele₂ * (1 - F)) * (m + d) +
    (p.freq b.allele₂ ^ 2 + p.freq b.allele₁ * p.freq b.allele₂ * F) * (m - a)

/-- The mean genotypic value with inbreeding: `m + a(p - q) + 2pqd(1 - F)`. -/
theorem meanGenotypicValInbred_eq (p : AlleleFreq b.locus) (m a d F : ℝ) :
    b.meanGenotypicValInbred p m a d F =
      m + a * (p.freq b.allele₁ - p.freq b.allele₂) +
        2 * p.freq b.allele₁ * p.freq b.allele₂ * d * (1 - F) := by
  have hpq := b.freq_add_eq_one p
  unfold meanGenotypicValInbred
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith
  rw [hq]
  ring

/-- **The inbred mean is the mean over the inbred distribution.** The mean genotypic value over
    the genotype distribution with allele frequencies `p` and inbreeding coefficient `F`
    (`inbredDist`, whose `F_IS` is `F`) is `meanGenotypicValInbred`. -/
theorem expect_genotypicVal_inbredDist (p : AlleleFreq b.locus) (m a d : ℝ) (F : unitInterval) :
    (inbredDist p F).expect (b.genotypicVal m a d) = b.meanGenotypicValInbred p m a d F := by
  have hpq := b.freq_add_eq_one p
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith
  rw [expect_inbredDist, b.meanGenotypicVal_hardyWeinberg, b.meanGenotypicValInbred_eq]
  simp only [FreqDist.expect, b.sum_alleles, b.genotypicVal_AA, b.genotypicVal_aa]
  change _ + (F : ℝ) * (p.freq b.allele₁ * (m + a) + p.freq b.allele₂ * (m - a)) = _
  rw [hq]
  ring

/-- Inbreeding depression shift (Falconer & Mackay 1996, ch. 14): changing Wright's inbreeding
    coefficient from `F₁` to `F₂` at fixed allele frequency `p` shifts the mean genotypic value
    by `-2 p q (F₂ - F₁) d`. -/
theorem meanGenotypicValInbred_diff (p : AlleleFreq b.locus) (m a d F₁ F₂ : ℝ) :
    b.meanGenotypicValInbred p m a d F₂ - b.meanGenotypicValInbred p m a d F₁ =
      -2 * p.freq b.allele₁ * p.freq b.allele₂ * (F₂ - F₁) * d := by
  rw [b.meanGenotypicValInbred_eq, b.meanGenotypicValInbred_eq]
  ring

/-- The dose of the first allele of a biallelic locus, as a real number. -/
def dose₁ (g : DiploidGenotype b.locus) : ℝ :=
  (DiploidGenotype.dose b.allele₁ g : ℝ)

/-- Mean dosage of `A` under Hardy–Weinberg is `2p`. -/
theorem meanDosage_hardyWeinberg (p : AlleleFreq b.locus) :
    (hardyWeinberg p).expect b.dose₁ = 2 * p.freq b.allele₁ := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allele₂ ≠ b.allele₁ := b.ne.symm
  rw [FreqDist.expect_eq_sum_mul, b.sum_mul_hardyWeinberg_eq]
  simp only [dose₁, DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true,
    ite_eq_right hne, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  calc p.freq b.allele₁ ^ 2 * 2 + 2 * p.freq b.allele₁ * p.freq b.allele₂ * 1 +
        p.freq b.allele₂ ^ 2 * 0
      = 2 * p.freq b.allele₁ * (p.freq b.allele₁ + p.freq b.allele₂) := by ring
    _ = 2 * p.freq b.allele₁ := by rw [hpq, mul_one]

/-- Variance of allelic dosage `dose A ∈ {0, 1, 2}` under Hardy–Weinberg is `2pq`. -/
theorem varDosage_hardyWeinberg (p : AlleleFreq b.locus) :
    (hardyWeinberg p).var b.dose₁ = 2 * p.freq b.allele₁ * p.freq b.allele₂ := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allele₂ ≠ b.allele₁ := b.ne.symm
  rw [FreqDist.var_eq_sum_mul, b.meanDosage_hardyWeinberg, b.sum_mul_hardyWeinberg_eq]
  simp only [dose₁, DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true,
    ite_eq_right hne, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith
  rw [hq]
  ring

/-- Covariance of genotypic value with allelic dosage under Hardy–Weinberg equals `2pq · α`. -/
theorem covDosageGenotypic_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (hardyWeinberg p).cov b.dose₁ (b.genotypicVal m a d) =
      2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allele₂ ≠ b.allele₁ := b.ne.symm
  rw [FreqDist.cov, b.meanDosage_hardyWeinberg, b.meanGenotypicVal_hardyWeinberg,
    FreqDist.expect_eq_sum_mul, b.sum_mul_hardyWeinberg_eq, b.genotypicVal_AA,
    b.genotypicVal_Aa, b.genotypicVal_aa]
  simp only [dose₁, DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true,
    ite_eq_right hne, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, averageEffect]
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith
  rw [hq]
  ring

/-- Genotypic variance under Hardy–Weinberg: `V_G = 2pqα² + (2pqd)²` (Falconer & Mackay 1996). -/
theorem varGenotypic_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (hardyWeinberg p).var (b.genotypicVal m a d) =
      2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 +
        (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 := by
  have hpq := b.freq_add_eq_one p
  rw [FreqDist.var_eq_sum_mul, b.meanGenotypicVal_hardyWeinberg, b.sum_mul_hardyWeinberg_eq,
    b.genotypicVal_AA, b.genotypicVal_Aa, b.genotypicVal_aa]
  simp only [averageEffect]
  have hq : p.freq b.allele₂ = 1 - p.freq b.allele₁ := by linarith
  rw [hq]
  ring

/-- **Fisher's average effect is the regression of genotypic value on dosage.** In a polymorphic
    Hardy–Weinberg distribution, the slope of the regression of genotypic value on the dose of
    an allele is `α = a + d(q - p)`. -/
theorem regressionSlope_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ)
    (hp0 : 0 < p.freq b.allele₁) (hq0 : 0 < p.freq b.allele₂) :
    (hardyWeinberg p).cov b.dose₁ (b.genotypicVal m a d) / (hardyWeinberg p).var b.dose₁ =
      b.averageEffect p a d := by
  rw [b.covDosageGenotypic_hardyWeinberg, b.varDosage_hardyWeinberg]
  field_simp [(mul_pos (mul_pos two_pos hp0) hq0).ne']

/-- The additive variance under Hardy–Weinberg, the variance of the regression on dosage, is
    `V_A = 2pqα²`. -/
theorem additiveVariance_hardyWeinberg (p : AlleleFreq b.locus) (a d : ℝ) :
    b.averageEffect p a d ^ 2 * (hardyWeinberg p).var b.dose₁ =
      2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 := by
  rw [b.varDosage_hardyWeinberg]
  ring

/-- The dominance variance under Hardy–Weinberg, what the regression on dosage leaves of the
    genotypic variance, is `V_D = (2pqd)²`. -/
theorem dominanceVariance_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (hardyWeinberg p).var (b.genotypicVal m a d) -
        b.averageEffect p a d ^ 2 * (hardyWeinberg p).var b.dose₁ =
      (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 := by
  rw [b.varGenotypic_hardyWeinberg, b.additiveVariance_hardyWeinberg]
  ring

/-! ### Link to `BreedingValue` and `VarianceDecomposition`

A finite population realizes a genotype distribution when averages over its individuals are
averages over the distribution (`RealizesDist`): the moments above are then those of the
population, with the uniform `𝔼`, `Var` and `Cov`. -/

section EmpiricalHW

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The moments of dosage and genotypic value in a finite population that realizes
    Hardy–Weinberg proportions. -/
private theorem moments_of_realizesDist (p : AlleleFreq b.locus) (m a d : ℝ)
    {g : ι → DiploidGenotype b.locus} (hHW : RealizesDist g (hardyWeinberg p)) :
    Var[fun i => b.dose₁ (g i)] = 2 * p.freq b.allele₁ * p.freq b.allele₂ ∧
      Cov[fun i => b.dose₁ (g i), fun i => b.genotypicVal m a d (g i)] =
        2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ∧
      Var[fun i => b.genotypicVal m a d (g i)] =
        2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 +
          (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 := by
  have hg : genotypeFreqOfPop g = hardyWeinberg p := (realizesDist_iff g _).mp hHW
  have hvar : ∀ F : DiploidGenotype b.locus → ℝ,
      Var[fun i => F (g i)] = (hardyWeinberg p).var F := fun F => by
    rw [← hg, genotypeFreqOfPop, FreqDist.var_map, FreqDist.var_uniform]
  have hcov : ∀ F H : DiploidGenotype b.locus → ℝ,
      Cov[fun i => F (g i), fun i => H (g i)] = (hardyWeinberg p).cov F H := fun F H => by
    rw [← hg, genotypeFreqOfPop, FreqDist.cov_map, FreqDist.cov_uniform]
  exact ⟨by rw [hvar, b.varDosage_hardyWeinberg],
    by rw [hcov, b.covDosageGenotypic_hardyWeinberg],
    by rw [hvar, b.varGenotypic_hardyWeinberg]⟩

/-- In a polymorphic finite population in Hardy–Weinberg proportions, the regression slope of
    genotypic value on allele dosage is Fisher's `α = a + d(q - p)` (Fisher 1918). -/
theorem falconer_regressionSlope (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.allele₁) (hq0 : 0 < p.freq b.allele₂) :
    regressionSlope (fun i => b.dose₁ (g i)) (fun i => b.genotypicVal m a d (g i)) =
      b.averageEffect p a d := by
  obtain ⟨hVarX, hCov, -⟩ := b.moments_of_realizesDist p m a d hHW
  unfold regressionSlope
  rw [hCov, hVarX]
  field_simp [(mul_pos (mul_pos two_pos hp0) hq0).ne']

/-- In a polymorphic finite population in Hardy–Weinberg proportions, the additive variance is
    `V_A = 2pqα²` (Falconer & Mackay 1996, ch. 8). -/
theorem falconer_additiveVariance (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.allele₁) (hq0 : 0 < p.freq b.allele₂) :
    Var[additiveGeneticValue (fun i => b.dose₁ (g i)) fun i => b.genotypicVal m a d (g i)] =
      2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 := by
  obtain ⟨hVarX, hCov, -⟩ := b.moments_of_realizesDist p m a d hHW
  unfold additiveGeneticValue
  rw [Var_breedingValue, hCov, hVarX]
  field_simp [(mul_pos (mul_pos two_pos hp0) hq0).ne']

/-- In a polymorphic finite population in Hardy–Weinberg proportions, the dominance variance is
    `V_D = (2pqd)²` (Falconer & Mackay 1996, ch. 8). -/
theorem falconer_dominanceVariance (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.allele₁) (hq0 : 0 < p.freq b.allele₂) :
    Var[dominanceDeviation (fun i => b.dose₁ (g i)) fun i => b.genotypicVal m a d (g i)] =
      (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 := by
  obtain ⟨-, -, hVG⟩ := b.moments_of_realizesDist p m a d hHW
  have hVA := b.falconer_additiveVariance p m a d g hHW hp0 hq0
  have hsplit := Var_genotypicValue_decomp (fun i => b.dose₁ (g i))
    fun i => b.genotypicVal m a d (g i)
  linarith

/-- In a polymorphic Hardy–Weinberg population, the regression slope of `G` on allele dosage is
    Fisher's `α = a + d(q - p)`, `V_A = 2pqα²`, and `V_D = (2pqd)²` (Fisher 1918; Falconer &
    Mackay 1996, ch. 7–8): the three statements `falconer_regressionSlope`,
    `falconer_additiveVariance` and `falconer_dominanceVariance` together. -/
theorem falconer_variance_bridge (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.allele₁) (hq0 : 0 < p.freq b.allele₂) :
    regressionSlope (fun i => b.dose₁ (g i)) (fun i => b.genotypicVal m a d (g i)) =
        b.averageEffect p a d ∧
      Var[additiveGeneticValue (fun i => b.dose₁ (g i)) fun i => b.genotypicVal m a d (g i)] =
        2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 ∧
      Var[dominanceDeviation (fun i => b.dose₁ (g i)) fun i => b.genotypicVal m a d (g i)] =
        (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 :=
  ⟨b.falconer_regressionSlope p m a d g hHW hp0 hq0,
    b.falconer_additiveVariance p m a d g hHW hp0 hq0,
    b.falconer_dominanceVariance p m a d g hHW hp0 hq0⟩

end EmpiricalHW

end BiallelicLocus

/-! ## Multi-locus non-epistatic genetic architecture (`MultiLocus`) -/

section MultiLocusArchitecture

variable {L : Loci}
variable {ι : Type*} [Fintype ι]

/-- A non-epistatic multi-locus trait across genome `L` (additive across loci, allowing dominance
    within each locus): baseline `z₀` plus locus-specific genotypic effects. -/
def multiLocusTrait (z₀ : ℝ) (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
    (g : DiploidGenotype.MultiLocus L) : ℝ :=
  z₀ + ∑ l, eff l (g.at l)

/-- The mean of a multilocus trait is its baseline plus the mean effects of the loci. -/
theorem 𝔼_multiLocusTrait [Nonempty ι] (z₀ : ℝ)
    (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
    (G : ι → DiploidGenotype.MultiLocus L) :
    𝔼[fun i => multiLocusTrait z₀ eff (G i)] =
      z₀ + ∑ l, 𝔼[fun i => eff l ((G i).at l)] := by
  unfold multiLocusTrait
  rw [𝔼_add', 𝔼_const, 𝔼_finsetSum]

/-- When locus effects are pairwise uncorrelated (`Cov = 0`; see Bulmer 1971 for when selection
    breaks this even for unlinked loci), total genotypic variance is the sum across loci. -/
theorem Var_multiLocusTrait_of_uncorrelated (z₀ : ℝ)
    (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
    (G : ι → DiploidGenotype.MultiLocus L)
    (horth : ∀ l₁ l₂, l₁ ≠ l₂ →
      Cov[fun i => eff l₁ ((G i).at l₁), fun i => eff l₂ ((G i).at l₂)] = 0) :
    Var[fun i => multiLocusTrait z₀ eff (G i)] =
      ∑ l, Var[fun i => eff l ((G i).at l)] := by
  classical
  rw [← Var_finsetSum_of_uncorrelated fun j _ k _ hjk => horth j k hjk]
  simp only [multiLocusTrait, add_comm z₀, Var_add_const]

/-- Multi-locus, multi-allelic breeding value: the least-squares prediction of a trait from the
    dosages of every allele at every locus, in linkage disequilibrium or not. -/
noncomputable def multiLocusDosageBreedingValue (G : ι → DiploidGenotype.MultiLocus L)
    (φ : ι → ℝ) : ι → ℝ :=
  jointBreedingValue (genomeDosages G) φ

/-- What the breeding value of the genome leaves out of a trait is uncorrelated with the dosage of
    every allele at every locus. -/
theorem Cov_multiLocusDosageBreedingValue_residual (G : ι → DiploidGenotype.MultiLocus L)
    (φ : ι → ℝ) (s : (l : {x // x ∈ L}) × Allele l.val) :
    Cov[genomeDosages G s, φ - multiLocusDosageBreedingValue G φ] = 0 :=
  Cov_jointBreedingResidual (genomeDosages G) φ s

/-- For a trait to which alleles add their effects `β`, the breeding value is the whole trait. -/
theorem multiLocusDosageBreedingValue_of_additive
    (G : ι → DiploidGenotype.MultiLocus L) (z₀ : ℝ)
    (β : (l : {x // x ∈ L}) × Allele l.val → ℝ) :
    (multiLocusDosageBreedingValue G fun i => z₀ + ∑ s, β s * genomeDosages G s i) =
      fun i => z₀ + ∑ s, β s * genomeDosages G s i :=
  multipleRegressionFit_of_linear (genomeDosages G) z₀ β

end MultiLocusArchitecture
