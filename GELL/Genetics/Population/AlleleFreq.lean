module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import GELL.Genetics.Locus
public import GELL.Mathematics.Frequencies

@[expose] public section

/-!
# Allele frequencies
-/

variable {l : Locus}

/-- An allele-frequency distribution at a locus, such as the allele frequencies of a
    population or of its gamete pool. -/
structure AlleleFreq (l : Locus) where
  /-- The frequency of each allele. -/
  freq : Allele l → ℝ
  /-- Frequencies are not negative. -/
  nonneg : ∀ a, 0 ≤ freq a
  /-- The allelic series accounts for the whole pool. -/
  total : ∑ a, freq a = 1

attribute [ext] AlleleFreq

namespace AlleleFreq

/-- No allele is more common than the entire pool. -/
theorem le_one (p : AlleleFreq l) (a : Allele l) : p.freq a ≤ 1 :=
  p.total ▸ Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)

/-- View allele frequencies as a finite probability distribution `FreqDist`. -/
def toFreqDist (p : AlleleFreq l) : FreqDist (Allele l) :=
  ⟨p.freq, p.nonneg, p.total⟩

/-- Build allele frequencies from a `FreqDist`. -/
def ofFreqDist (d : FreqDist (Allele l)) : AlleleFreq l :=
  ⟨d.prob, d.nonneg, d.total⟩

@[simp] theorem toFreqDist_prob (p : AlleleFreq l) : p.toFreqDist.prob = p.freq := rfl
@[simp] theorem ofFreqDist_freq (d : FreqDist (Allele l)) : (ofFreqDist d).freq = d.prob := rfl

/-- Every allele-frequency distribution has at least one allele at strictly positive
    frequency. -/
theorem exists_pos (p : AlleleFreq l) : ∃ a, 0 < p.freq a := by
  by_contra! h -- Proof by contradiction.
  linarith [p.total, Finset.sum_nonpos (s := .univ) fun a _ => h a]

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

end AlleleFreq
