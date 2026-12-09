module

public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Genetics.Quantitative.VarianceDecomposition

@[expose] public section

/-!
# Genetic architecture

Connects Mendelian genotypes (`DiploidGenotype`, `MultiLocus`) and Hardy–Weinberg proportions to
`BreedingValue` and `VarianceDecomposition` (Fisher 1918; Falconer & Mackay 1996, ch. 7–8):
Falconer's `(m, a, d)` scale, Fisher's average effect `α = a + d(q - p)`, `V_A = 2pqα²`,
`V_D = (2pqd)²`, and additive multi-locus traits.

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
-/

/-! ## Single biallelic locus -/

/-- A locus carrying exactly two distinct alleles `alleleA` and `allelea`. -/
structure BiallelicLocus where
  locus : Locus
  alleleA : Allele locus
  allelea : Allele locus
  ne : alleleA ≠ allelea
  exhaust : ∀ x : Allele locus, x = alleleA ∨ x = allelea

namespace BiallelicLocus

variable (b : BiallelicLocus)

theorem univ_alleles : (Finset.univ : Finset (Allele b.locus)) = {b.alleleA, b.allelea} := by
  ext x
  simp [b.exhaust x]

theorem sum_alleles (f : Allele b.locus → ℝ) :
    ∑ x : Allele b.locus, f x = f b.alleleA + f b.allelea := by
  rw [b.univ_alleles, Finset.sum_pair b.ne]

theorem freq_add_eq_one (p : AlleleFreq b.locus) :
    p.freq b.alleleA + p.freq b.allelea = 1 := by
  have h := p.total
  rwa [b.sum_alleles] at h

/-- Averaging any diploid function `F` over Hardy–Weinberg proportions at a biallelic locus gives
    `p² F(AA) + 2pq F(Aa) + q² F(aa)`. -/
theorem sum_mul_hardyWeinberg_eq (p : AlleleFreq b.locus)
    (F : DiploidGenotype b.locus → ℝ) :
    ∑ g, F g * hardyWeinberg p g =
      p.freq b.alleleA ^ 2 * F (DiploidGenotype.mk b.alleleA b.alleleA) +
        2 * p.freq b.alleleA * p.freq b.allelea * F (DiploidGenotype.mk b.alleleA b.allelea) +
        p.freq b.allelea ^ 2 * F (DiploidGenotype.mk b.allelea b.allelea) := by
  rw [sum_mul_hardyWeinberg, Fintype.sum_prod_type, b.sum_alleles, b.sum_alleles, b.sum_alleles]
  rw [DiploidGenotype.mk_comm b.allelea b.alleleA]
  ring

/-- Falconer's `(m, a, d)` parameterization of genotypic value at a biallelic locus:
    `m + a` for `AA`, `m + d` for `Aa`, and `m - a` for `aa`. -/
def genotypicVal (m a d : ℝ) (g : DiploidGenotype b.locus) : ℝ :=
  if DiploidGenotype.dose b.alleleA g = 2 then m + a
  else if DiploidGenotype.dose b.alleleA g = 1 then m + d
  else m - a

@[simp] theorem genotypicVal_AA (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.alleleA b.alleleA) = m + a := by
  simp [genotypicVal]

@[simp] theorem genotypicVal_Aa (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.alleleA b.allelea) = m + d := by
  have hne : b.allelea ≠ b.alleleA := b.ne.symm
  simp [genotypicVal, hne]

@[simp] theorem genotypicVal_aa (m a d : ℝ) :
    b.genotypicVal m a d (DiploidGenotype.mk b.allelea b.allelea) = m - a := by
  have hne : b.allelea ≠ b.alleleA := b.ne.symm
  simp [genotypicVal, hne]

/-- Fisher's average effect of an allele substitution: `α = a + d(q - p)`. -/
def averageEffect (p : AlleleFreq b.locus) (a d : ℝ) : ℝ :=
  a + d * (p.freq b.allelea - p.freq b.alleleA)

/-- Mean genotypic value under Hardy–Weinberg: `m + a(p - q) + 2pqd`
    (Falconer & Mackay 1996, eq. 7.2, with baseline `m`). -/
theorem meanGenotypicVal_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    ∑ g, b.genotypicVal m a d g * hardyWeinberg p g =
      m + a * (p.freq b.alleleA - p.freq b.allelea) +
        2 * p.freq b.alleleA * p.freq b.allelea * d := by
  have hpq := b.freq_add_eq_one p
  rw [b.sum_mul_hardyWeinberg_eq, b.genotypicVal_AA, b.genotypicVal_Aa, b.genotypicVal_aa]
  calc p.freq b.alleleA ^ 2 * (m + a) +
        2 * p.freq b.alleleA * p.freq b.allelea * (m + d) +
        p.freq b.allelea ^ 2 * (m - a)
      = m * (p.freq b.alleleA + p.freq b.allelea) ^ 2 +
          a * (p.freq b.alleleA + p.freq b.allelea) * (p.freq b.alleleA - p.freq b.allelea) +
          2 * p.freq b.alleleA * p.freq b.allelea * d := by ring
    _ = m + a * (p.freq b.alleleA - p.freq b.allelea) +
          2 * p.freq b.alleleA * p.freq b.allelea * d := by rw [hpq]; ring

/-- Finite allele-frequency change under Hardy–Weinberg and dominance: changing `p` to `p'` with
    `Δp = p'(A) - p(A)` shifts the mean genotypic value by `2 α(p) Δp - 2 d (Δp)²`. Thus under
    dominance (`d ≠ 0`), even random mating leaves a `-2 d (Δp)²` non-linear shift beyond the
    parental average-effect prediction `2 α Δp`. -/
theorem meanGenotypicVal_hardyWeinberg_diff (p p' : AlleleFreq b.locus) (m a d : ℝ) :
    let Δp := p'.freq b.alleleA - p.freq b.alleleA
    (∑ g, b.genotypicVal m a d g * hardyWeinberg p' g) -
      (∑ g, b.genotypicVal m a d g * hardyWeinberg p g) =
      2 * b.averageEffect p a d * Δp - 2 * d * Δp ^ 2 := by
  intro Δp
  have hq : p.freq b.allelea = 1 - p.freq b.alleleA := by linarith [b.freq_add_eq_one p]
  have hq' : p'.freq b.allelea = 1 - p'.freq b.alleleA := by linarith [b.freq_add_eq_one p']
  rw [b.meanGenotypicVal_hardyWeinberg p', b.meanGenotypicVal_hardyWeinberg p]
  simp only [averageEffect, Δp, hq, hq']
  ring

/-- Mean genotypic value at a biallelic locus with Wright's inbreeding coefficient `F`:
    `P_F(AA) = p² + pqF`, `P_F(Aa) = 2pq(1 - F)`, `P_F(aa) = q² + pqF`, giving
    `M_F = m + a(p - q) + 2pqd(1 - F)` (Falconer & Mackay 1996, ch. 14). -/
noncomputable def meanGenotypicValInbred (p : AlleleFreq b.locus) (m a d F : ℝ) : ℝ :=
  (p.freq b.alleleA ^ 2 + p.freq b.alleleA * p.freq b.allelea * F) * (m + a) +
    (2 * p.freq b.alleleA * p.freq b.allelea * (1 - F)) * (m + d) +
    (p.freq b.allelea ^ 2 + p.freq b.alleleA * p.freq b.allelea * F) * (m - a)

theorem meanGenotypicValInbred_eq (p : AlleleFreq b.locus) (m a d F : ℝ) :
    b.meanGenotypicValInbred p m a d F =
      m + a * (p.freq b.alleleA - p.freq b.allelea) +
        2 * p.freq b.alleleA * p.freq b.allelea * d * (1 - F) := by
  have hpq := b.freq_add_eq_one p
  unfold meanGenotypicValInbred
  have hq : p.freq b.allelea = 1 - p.freq b.alleleA := by linarith
  rw [hq]
  ring

/-- Inbreeding depression shift (Falconer & Mackay 1996, ch. 14): changing Wright's inbreeding
    coefficient from `F₁` to `F₂` at fixed allele frequency `p` shifts the mean genotypic value
    by `-2 p q (F₂ - F₁) d`. -/
theorem meanGenotypicValInbred_diff (p : AlleleFreq b.locus) (m a d F₁ F₂ : ℝ) :
    b.meanGenotypicValInbred p m a d F₂ - b.meanGenotypicValInbred p m a d F₁ =
      -2 * p.freq b.alleleA * p.freq b.allelea * (F₂ - F₁) * d := by
  rw [b.meanGenotypicValInbred_eq, b.meanGenotypicValInbred_eq]
  ring

/-- Mean dosage of `A` under Hardy–Weinberg is `2p`. -/
theorem meanDosage_hardyWeinberg (p : AlleleFreq b.locus) :
    ∑ g, (DiploidGenotype.dose b.alleleA g : ℝ) * hardyWeinberg p g = 2 * p.freq b.alleleA := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allelea ≠ b.alleleA := b.ne.symm
  rw [b.sum_mul_hardyWeinberg_eq]
  simp only [DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true, ite_eq_right hne,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  calc p.freq b.alleleA ^ 2 * 2 + 2 * p.freq b.alleleA * p.freq b.allelea * 1 +
        p.freq b.allelea ^ 2 * 0
      = 2 * p.freq b.alleleA * (p.freq b.alleleA + p.freq b.allelea) := by ring
    _ = 2 * p.freq b.alleleA := by rw [hpq, mul_one]

/-- Variance of allelic dosage `dose A ∈ {0, 1, 2}` under Hardy–Weinberg is `2pq`. -/
theorem varDosage_hardyWeinberg (p : AlleleFreq b.locus) :
    ∑ g, ((DiploidGenotype.dose b.alleleA g : ℝ) - 2 * p.freq b.alleleA) ^ 2 * hardyWeinberg p g =
      2 * p.freq b.alleleA * p.freq b.allelea := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allelea ≠ b.alleleA := b.ne.symm
  rw [b.sum_mul_hardyWeinberg_eq]
  simp only [DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true, ite_eq_right hne,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
  have hq : p.freq b.allelea = 1 - p.freq b.alleleA := by linarith
  rw [hq]
  ring

/-- Covariance of genotypic value with allelic dosage under Hardy–Weinberg equals `2pq · α`. -/
theorem covDosageGenotypic_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (∑ g, (DiploidGenotype.dose b.alleleA g : ℝ) * b.genotypicVal m a d g * hardyWeinberg p g) -
      (2 * p.freq b.alleleA) * (∑ g, b.genotypicVal m a d g * hardyWeinberg p g) =
      2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d := by
  have hpq := b.freq_add_eq_one p
  have hne : b.allelea ≠ b.alleleA := b.ne.symm
  rw [b.meanGenotypicVal_hardyWeinberg, b.sum_mul_hardyWeinberg_eq, b.genotypicVal_AA,
    b.genotypicVal_Aa, b.genotypicVal_aa]
  simp only [DiploidGenotype.dose_self, DiploidGenotype.dose_mk, ite_true, ite_eq_right hne,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, averageEffect]
  have hq : p.freq b.allelea = 1 - p.freq b.alleleA := by linarith
  rw [hq]
  ring

/-- Genotypic variance under Hardy–Weinberg: `V_G = 2pqα² + (2pqd)²` (Falconer & Mackay 1996). -/
theorem varGenotypic_hardyWeinberg (p : AlleleFreq b.locus) (m a d : ℝ) :
    (∑ g, (b.genotypicVal m a d g -
        (∑ g', b.genotypicVal m a d g' * hardyWeinberg p g')) ^ 2 * hardyWeinberg p g) =
      2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d ^ 2 +
        (2 * p.freq b.alleleA * p.freq b.allelea * d) ^ 2 := by
  have hpq := b.freq_add_eq_one p
  rw [b.meanGenotypicVal_hardyWeinberg, b.sum_mul_hardyWeinberg_eq, b.genotypicVal_AA,
    b.genotypicVal_Aa, b.genotypicVal_aa]
  simp only [averageEffect]
  have hq : p.freq b.allelea = 1 - p.freq b.alleleA := by linarith
  rw [hq]
  ring

/-! ### Link to `BreedingValue` and `VarianceDecomposition` -/

section EmpiricalHW

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Population `g` realizes genotype distribution `P` when expectations match `P`-weighted sums. -/
def RealizesDist {l : Locus} (g : ι → DiploidGenotype l) (P : DiploidGenotype l → ℝ) : Prop :=
  ∀ F : DiploidGenotype l → ℝ, 𝔼[fun i => F (g i)] = ∑ γ, F γ * P γ

/-- In a polymorphic Hardy–Weinberg population, the regression slope of `G` on allele dosage is
    Fisher's `α = a + d(q - p)`, `V_A = 2pqα²`, and `V_D = (2pqd)²` (Fisher 1918; Falconer &
    Mackay 1996, ch. 7–8). -/
theorem falconer_variance_bridge (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.alleleA) (hq0 : 0 < p.freq b.allelea) :
    let x := fun i => (DiploidGenotype.dose b.alleleA (g i) : ℝ)
    let G := fun i => b.genotypicVal m a d (g i)
    regressionSlope x G = b.averageEffect p a d ∧
      Var[additiveGeneticValue x G] =
        2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d ^ 2 ∧
      Var[dominanceDeviation x G] =
        (2 * p.freq b.alleleA * p.freq b.allelea * d) ^ 2 := by
  intro x G
  have hEx : 𝔼[x] = 2 * p.freq b.alleleA := by
    rw [hHW (fun γ => (DiploidGenotype.dose b.alleleA γ : ℝ)), b.meanDosage_hardyWeinberg]
  have hVarX : Var[x] = 2 * p.freq b.alleleA * p.freq b.allelea := by
    rw [Var_eq_𝔼_sq, hEx,
      hHW (fun γ => ((DiploidGenotype.dose b.alleleA γ : ℝ) - 2 * p.freq b.alleleA) ^ 2),
      b.varDosage_hardyWeinberg]
  have hCov : Cov[x, G] = 2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d := by
    rw [Cov_eq_sub, hEx, hHW (fun γ => b.genotypicVal m a d γ),
      hHW (fun γ => (DiploidGenotype.dose b.alleleA γ : ℝ) * b.genotypicVal m a d γ),
      b.covDosageGenotypic_hardyWeinberg]
  have hSlope : regressionSlope x G = b.averageEffect p a d := by
    unfold regressionSlope
    rw [hCov, hVarX]
    field_simp [(mul_pos (mul_pos two_pos hp0) hq0).ne']
  have hVA : Var[additiveGeneticValue x G] =
      2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d ^ 2 := by
    unfold additiveGeneticValue
    rw [Var_breedingValue x G, hCov, hVarX]
    field_simp [(mul_pos (mul_pos two_pos hp0) hq0).ne']
  have hVG : Var[G] = 2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d ^ 2 +
      (2 * p.freq b.alleleA * p.freq b.allelea * d) ^ 2 := by
    rw [Var_eq_𝔼_sq, hHW (fun γ => b.genotypicVal m a d γ),
      hHW (fun γ => (b.genotypicVal m a d γ - ∑ g', b.genotypicVal m a d g' * hardyWeinberg p g') ^ 2),
      b.varGenotypic_hardyWeinberg]
  have hVD : Var[dominanceDeviation x G] = (2 * p.freq b.alleleA * p.freq b.allelea * d) ^ 2 := by
    have hsplit := Var_genotypicValue_decomp x G
    linarith
  exact ⟨hSlope, hVA, hVD⟩

end EmpiricalHW

end BiallelicLocus

/-! ## Multi-locus non-epistatic genetic architecture (`MultiLocus`) -/

section MultiLocusArchitecture

variable {L : Loci}
variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- A non-epistatic multi-locus trait across genome `L` (additive across loci, allowing dominance
    within each locus): baseline `z₀` plus locus-specific genotypic effects. -/
def multiLocusTrait (z₀ : ℝ) (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
    (g : DiploidGenotype.MultiLocus L) : ℝ :=
  z₀ + ∑ l, eff l (g.at l)

theorem 𝔼_multiLocusTrait (z₀ : ℝ) (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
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
  have hshift : (fun i => multiLocusTrait z₀ eff (G i)) =
      fun i => (∑ l, eff l ((G i).at l)) + z₀ := by
    funext i; unfold multiLocusTrait; ring
  rw [hshift, Var_add_const, ← Cov_self, Cov_finsetSum_right]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Cov_comm, Cov_finsetSum_right]
  have hterm : ∀ l₁ : {x // x ∈ L},
      Cov[fun i => eff l₂ ((G i).at l₂), fun i => eff l₁ ((G i).at l₁)] =
        if l₁ = l₂ then Var[fun i => eff l₂ ((G i).at l₂)] else 0 := by
    intro l₁
    by_cases h12 : l₁ = l₂
    · subst h12; simp [Cov_self]
    · rw [Cov_comm, horth l₁ l₂ h12, ite_eq_right h12]
  simp_rw [hterm, Fintype.sum_ite_eq' l₂ (fun _ => Var[fun i => eff l₂ ((G i).at l₂)])]

/-- Multi-locus, multi-allelic breeding value built from `DiploidGenotype.dose` across `MultiLocus L`. -/
noncomputable def multiLocusDosageBreedingValue
    (G : ι → DiploidGenotype.MultiLocus L) (φ : ι → ℝ)
    (α : (s : (l : {x // x ∈ L}) × Allele l.val) → ℝ) : ι → ℝ :=
  generalMultiBreedingValue
    (fun (s : (l : {x // x ∈ L}) × Allele l.val) i =>
      (DiploidGenotype.dose s.2 ((G i).at s.1) : ℝ))
    φ α

theorem Cov_multiLocusDosageBreedingValue_residual
    (G : ι → DiploidGenotype.MultiLocus L) (φ : ι → ℝ)
    (α : (s : (l : {x // x ∈ L}) × Allele l.val) → ℝ)
    (hnorm : IsNormalEquations
      (fun (s : (l : {x // x ∈ L}) × Allele l.val) i =>
        (DiploidGenotype.dose s.2 ((G i).at s.1) : ℝ)) φ α) :
    Cov[φ - multiLocusDosageBreedingValue G φ α, multiLocusDosageBreedingValue G φ α] = 0 :=
  Cov_generalMultiBreedingResidual_generalMultiBreedingValue hnorm

end MultiLocusArchitecture
