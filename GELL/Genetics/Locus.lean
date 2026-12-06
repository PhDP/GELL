module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Loci and alleles

A locus is a position on the genome hosting a set of variants (its alleles). Diploid and Mendelian
constructions built on `Locus` (`DiploidGenotype`, `HardyWeinberg`, `MendelianTransmission`) model
autosomal diploid loci (two copies, one from each parent).
-/

/-- A position on the genome, together with the variants that can occupy it. -/
@[ext] structure Locus where
  /-- The name of the locus, e.g. `"ABO"`. -/
  name : String
  /-- The set of alleles: every variant at this position. -/
  alleles : Finset String
  /-- A locus has at least one allele. -/
  has_allele : alleles.Nonempty
  deriving DecidableEq

/-- The locus has more than one allele in its catalogue (for population-level polymorphism, see
    `AlleleFreq.IsPolymorphic`). -/
def Locus.HasMultipleAlleles (l : Locus) : Prop := 1 < l.alleles.card

/-- The locus has only one allele in its catalogue. -/
def Locus.HasSingleAllele (l : Locus) : Prop := l.alleles.card = 1

/-- A finite set of loci (with no order or map distances). -/
abbrev Loci := Finset Locus

/-- A variant at locus `l`. -/
def Allele (l : Locus) := {a : String // a ∈ l.alleles}

namespace Allele

instance (l : Locus) : DecidableEq (Allele l) := Subtype.instDecidableEq

instance (l : Locus) : Fintype (Allele l) := FinsetCoe.fintype l.alleles

instance (l : Locus) : Nonempty (Allele l) :=
  let ⟨a, ha⟩ := l.has_allele; ⟨⟨a, ha⟩⟩

/-- The name of an allele, forgetting which locus it came from. -/
def name {l : Locus} (a : Allele l) : String := a.val

/-- Two alleles of the same locus are equal exactly when they have the same name. -/
theorem eq_iff {l : Locus} {a b : Allele l} : a = b ↔ a.name = b.name :=
  Subtype.ext_iff

/-- The number of alleles. -/
theorem card_eq {l : Locus} : Fintype.card (Allele l) = l.alleles.card :=
  Fintype.card_coe l.alleles

/-- There is always at least one allele. -/
theorem card_pos {l : Locus} : 0 < Fintype.card (Allele l) := Fintype.card_pos

end Allele
