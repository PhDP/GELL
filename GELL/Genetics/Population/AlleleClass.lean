module

public import GELL.Mathematics.PopStatistics
public import GELL.Genetics.Locus
public import GELL.TraitValue

@[expose] public section

/-!
# Focal alleles

Binary coding of allele copies: `1` for the allele of interest, `0` for all other alleles.
-/

variable {ι : Type*} [Fintype ι]

/-- An allele copy, classed against an allele of interest. -/
inductive AlleleClass where
  /-- The allele of interest. -/
  | focal
  /-- Any other allele of the locus. -/
  | other
  deriving DecidableEq

/-- Classify an allele `b` at locus `l` against a chosen `focal` allele. -/
def AlleleClass.ofAllele {l : Locus} (focal b : Allele l) : AlleleClass :=
  if b = focal then .focal else .other

/-- The allelic score: `1` for the allele of interest, `0` for any other allele. -/
def allelicScore : AlleleClass → ℕ
  | .focal => 1
  | .other => 0

/-- The allelic score of `ofAllele focal b` coincides with `TraitValue.dummy` on allele names. -/
theorem allelicScore_ofAllele_eq_dummy {l : Locus} (focal b : Allele l) :
    (allelicScore (AlleleClass.ofAllele focal b) : ℝ) = TraitValue.dummy focal.name b.name := by
  unfold AlleleClass.ofAllele allelicScore TraitValue.dummy
  by_cases h : b = focal
  · subst h; simp
  · have hname : b.name ≠ focal.name := mt Allele.eq_iff.mpr h
    simp [h, hname]

/-- The population frequency of the allele of interest. -/
noncomputable def alleleFrequency (allele : ι → AlleleClass) : ℝ :=
  𝔼[fun i => (allelicScore (allele i) : ℝ)]
