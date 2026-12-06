module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import GELL.Genetics.Genotype
public import GELL.Genetics.Population.AlleleClass
public import GELL.Genetics.Quantitative.PriceTheorem

@[expose] public section

/-!
# Gene selection and Fisher's average excess

Derives allele-frequency change `Δp̄ = p̄ a_A / W̄` from the Price theorem (Fisher 1930, 1941;
Queller 2017), for both allele copies (`AlleleClass`) and diploid individuals
(`DiploidGenotype.dose / 2`).

## References

* Fisher, R. A. (1930). *The Genetical Theory of Natural Selection*. Clarendon Press.
* Fisher, R. A. (1941). Average excess and average effect of a gene substitution.
  *Ann. Eugen.* 11, 53–63.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-! ## Haploid / allele-copy view -/

/-- Fisher's average excess of the focal allele in fitness (`0` when the focal allele is
    absent, a junk value under Lean's `0 / 0 = 0`). -/
noncomputable def averageExcess (allele : ι → AlleleClass) (w : ι → ℝ) : ℝ :=
  (∑ i, (AllelicScore (allele i) : ℝ) * (w i - 𝔼[w])) /
    ∑ i, (AllelicScore (allele i) : ℝ)

/-- `Cov[w, p] = E[p] · a_A`. No presence assumption is needed: if the focal allele is
    absent, every score is 0 and both sides are 0. -/
theorem allelic_cov_eq_freq_mul_averageExcess (allele : ι → AlleleClass) (w : ι → ℝ) :
    Cov[w, fun i => (AllelicScore (allele i) : ℝ)]
      = alleleFrequency allele * averageExcess allele w := by
  by_cases h : ∃ i, allele i = AlleleClass.AlleleOfInterest
  · obtain ⟨i0, hi0⟩ := h
    have hn1 : (∑ i, (AllelicScore (allele i) : ℝ)) ≠ 0 :=
      (Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
        ⟨i0, Finset.mem_univ _, by simp [hi0, AllelicScore]⟩).ne'
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Cov_eq_𝔼_mul_sub]
    unfold alleleFrequency averageExcess
    simp_rw [𝔼_eq_sum]
    field_simp
    exact Finset.sum_congr rfl fun _ _ => by ring
  · -- The focal allele is absent: every score is 0, so both sides are 0.
    push Not at h
    have h0 : (fun i => (AllelicScore (allele i) : ℝ)) = fun _ => 0 := by
      funext i
      cases hi : allele i
      · exact absurd hi (h i)
      · simp [AllelicScore]
    unfold alleleFrequency
    rw [h0]
    simp [Cov_const_right]

/-- The gene-selection (average-excess) formula: `p · a_A / E[w]`.
    Algebraically valid for any `w : ι → ℝ` (`E[w] = 0` gives `0 = 0`); biologically, Wrightian
    fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def geneSelection (allele : ι → AlleleClass) (w : ι → ℝ) : ℝ :=
  (alleleFrequency allele * averageExcess allele w) / 𝔼[w]

theorem geneSelection_derivation (w δ : ι → ℝ) (allele : ι → AlleleClass)
    -- Ignoring the second term of the Price theorem:
    (h_bias : noTransmissionBias δ) :
    priceTheorem w (fun i => (AllelicScore (allele i) : ℝ)) δ =
      geneSelection allele w := by
  unfold priceTheorem geneSelection
  rw [h_bias]
  simp only [Pi.zero_apply, mul_zero, 𝔼_const_zero, add_zero]
  rw [allelic_cov_eq_freq_mul_averageExcess allele w]
  ring

/-! ## Diploid individual view (`DiploidGenotype.dose`) -/

section Diploid

variable {l : Locus}

/-- Individual allelic fraction `dose a g / 2` (`0`, `1/2`, or `1`) carried by a diploid. -/
noncomputable def diploidAlleleShare (a : Allele l) (g : DiploidGenotype l) : ℝ :=
  (DiploidGenotype.dose a g : ℝ) / 2

/-- Population frequency of allele `a` across diploid individuals `g : ι → DiploidGenotype l`. -/
noncomputable def diploidAlleleFrequency (a : Allele l) (g : ι → DiploidGenotype l) : ℝ :=
  𝔼[fun i => diploidAlleleShare a (g i)]

/-- Average excess in fitness of allele `a` across diploid individuals, weighting each
    individual by the share of its locus copies that are `a` (`0` when no individual carries
    `a`, a junk value under Lean's `0 / 0 = 0`). -/
noncomputable def diploidAverageExcess (a : Allele l) (g : ι → DiploidGenotype l) (w : ι → ℝ) : ℝ :=
  (∑ i, diploidAlleleShare a (g i) * (w i - 𝔼[w])) / ∑ i, diploidAlleleShare a (g i)

/-- Diploid `Cov[w, share] = p_a · a_A`. No presence assumption is needed: if no individual
    carries `a`, every share is 0 and both sides are 0. -/
theorem diploid_cov_eq_freq_mul_averageExcess (a : Allele l) (g : ι → DiploidGenotype l)
    (w : ι → ℝ) :
    Cov[w, fun i => diploidAlleleShare a (g i)]
      = diploidAlleleFrequency a g * diploidAverageExcess a g w := by
  by_cases h : ∃ i, 0 < DiploidGenotype.dose a (g i)
  · obtain ⟨i0, hi0⟩ := h
    have hpos : 0 < diploidAlleleShare a (g i0) := by
      unfold diploidAlleleShare
      have : (0 : ℝ) < (DiploidGenotype.dose a (g i0) : ℝ) := Nat.cast_pos.mpr hi0
      positivity
    have hsum_ne : (∑ i, diploidAlleleShare a (g i)) ≠ 0 :=
      (Finset.sum_pos' (fun i _ => by unfold diploidAlleleShare; positivity)
        ⟨i0, Finset.mem_univ _, hpos⟩).ne'
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Cov_eq_𝔼_mul_sub]
    unfold diploidAlleleFrequency diploidAverageExcess
    simp_rw [𝔼_eq_sum]
    field_simp
    exact Finset.sum_congr rfl fun _ _ => by ring
  · -- No individual carries `a`: every share is 0, so both sides are 0.
    push Not at h
    have h0 : (fun i => diploidAlleleShare a (g i)) = fun _ => 0 := by
      funext i
      simp [diploidAlleleShare, Nat.le_zero.mp (h i)]
    unfold diploidAlleleFrequency
    rw [h0]
    simp [Cov_const_right]

/-- Diploid gene-selection formula `p_a · a_A / W̄`. -/
noncomputable def diploidGeneSelection (a : Allele l) (g : ι → DiploidGenotype l) (w : ι → ℝ) : ℝ :=
  (diploidAlleleFrequency a g * diploidAverageExcess a g w) / 𝔼[w]

/-- Diploid allele-frequency change from the Price theorem under unbiased transmission (`δ = 0`,
    i.e. fair Mendelian segregation counting gametes as descendants; see
    `diploidGeneSelection_of_mendelian` in `MendelianTransmission.lean`). -/
theorem diploidGeneSelection_derivation (a : Allele l) (g : ι → DiploidGenotype l) (w δ : ι → ℝ)
    (h_bias : noTransmissionBias δ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i)) δ = diploidGeneSelection a g w := by
  unfold priceTheorem diploidGeneSelection
  rw [h_bias]
  simp only [Pi.zero_apply, mul_zero, 𝔼_const_zero, add_zero]
  rw [diploid_cov_eq_freq_mul_averageExcess a g w]
  ring

end Diploid
