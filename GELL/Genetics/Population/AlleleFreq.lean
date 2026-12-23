module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import GELL.Genetics.Locus
public import GELL.Mathematics.Frequencies

@[expose] public section

/-!
# Allele frequencies

The allele frequencies of a population, or of its gamete pool, at a locus: a finite distribution
(`FreqDist`) over the alleles of the locus. Everything proved for finite distributions applies:
expectations, variances, pooling over demes. A locus is polymorphic when an allele segregates
(`AlleleFreq.IsPolymorphic`), which needs at least two alleles
(`AlleleFreq.hasMultipleAlleles_of_isPolymorphic`).
-/

variable {l : Locus}

/-- An allele-frequency distribution at a locus, such as the allele frequencies of a
    population or of its gamete pool: a finite distribution over the alleles. -/
abbrev AlleleFreq (l : Locus) := FreqDist (Allele l)

namespace AlleleFreq

/-- The frequency of each allele. -/
abbrev freq (p : AlleleFreq l) : Allele l → ℝ := p.prob

/-- Every allele-frequency distribution has at least one allele at strictly positive
    frequency. -/
theorem exists_pos (p : AlleleFreq l) : ∃ a, 0 < p.freq a :=
  FreqDist.exists_pos p

/-- At least one allele is segregating in the population (`0 < p_a < 1`). -/
def IsPolymorphic (p : AlleleFreq l) : Prop :=
  ∃ a, 0 < p.freq a ∧ p.freq a < 1

/-- No allele exceeds some `cutoff` (typically `0.95` or `0.99`). -/
def IsPolymorphicAt (cutoff : ℝ) (p : AlleleFreq l) : Prop :=
  ∀ a, p.freq a ≤ cutoff

/-- Threshold polymorphism with `cutoff < 1` implies `IsPolymorphic`. -/
theorem isPolymorphic_of_isPolymorphicAt {cutoff : ℝ} (hc : cutoff < 1) {p : AlleleFreq l}
    (hp : p.IsPolymorphicAt cutoff) : p.IsPolymorphic := by
  obtain ⟨a, ha⟩ := p.exists_pos
  exact ⟨a, ha, (hp a).trans_lt hc⟩

/-- A polymorphic population requires a locus with at least two alleles. -/
theorem hasMultipleAlleles_of_isPolymorphic {p : AlleleFreq l} (hp : p.IsPolymorphic) :
    l.HasMultipleAlleles := by
  obtain ⟨a, _, ha1⟩ := hp
  rw [Locus.HasMultipleAlleles, ← Allele.card_eq]
  suffices ∃ b : Allele l, b ≠ a by
    obtain ⟨b, hba⟩ := this
    exact Fintype.one_lt_card_iff.2 ⟨a, b, hba.symm⟩
  by_contra hno
  simp only [not_exists, not_ne_iff] at hno
  have huniv : (Finset.univ : Finset (Allele l)) = {a} := by
    ext b; simp [hno b]
  have ht := p.total
  rw [huniv, Finset.sum_singleton] at ht
  linarith

/-- At a locus with a single allele, no population is polymorphic. -/
theorem not_isPolymorphic_of_hasSingleAllele (h : l.HasSingleAllele) (p : AlleleFreq l) :
    ¬ p.IsPolymorphic := fun hp =>
  (l.hasSingleAllele_iff_not_hasMultipleAlleles.mp h) (hasMultipleAlleles_of_isPolymorphic hp)

end AlleleFreq

/-- At a biallelic locus, the two allele frequencies sum to one. -/
theorem BiallelicLocus.freq_add_eq_one (b : BiallelicLocus) (p : AlleleFreq b.locus) :
    p.freq b.allele₁ + p.freq b.allele₂ = 1 := by
  have h := p.total
  rwa [b.sum_alleles] at h
