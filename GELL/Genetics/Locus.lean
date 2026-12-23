module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Loci and alleles

A locus is a position on the genome hosting a set of variants (its alleles). Diploid and Mendelian
constructions built on `Locus` (`DiploidGenotype`, `HardyWeinberg`, `MendelianTransmission`) model
autosomal diploid loci (two copies, one from each parent).

The alleles of a locus are part of its identity: `Allele l` is the type of the variants in the
catalogue of `l`. The catalogue holds the variants that mutation can produce, whether or not they
are present in a given population (`GELL.Genetics.Population.MutationMigrationDrift`). A locus
with exactly two alleles is a `BiallelicLocus`.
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

/-- A locus has a single allele in its catalogue exactly when it does not have several. -/
theorem Locus.hasSingleAllele_iff_not_hasMultipleAlleles (l : Locus) :
    l.HasSingleAllele ↔ ¬ l.HasMultipleAlleles := by
  unfold Locus.HasSingleAllele Locus.HasMultipleAlleles
  have := l.has_allele.card_pos
  omega

/-! ## Biallelic loci -/

/-- A locus carrying exactly two distinct alleles. -/
structure BiallelicLocus where
  /-- The locus. -/
  locus : Locus
  /-- The first allele, usually written `A` or `A₁`. -/
  allele₁ : Allele locus
  /-- The second allele, usually written `a` or `A₂`. -/
  allele₂ : Allele locus
  /-- The two alleles differ. -/
  ne : allele₁ ≠ allele₂
  /-- Every allele of the locus is one of the two. -/
  exhaust : ∀ x : Allele locus, x = allele₁ ∨ x = allele₂

namespace BiallelicLocus

variable (b : BiallelicLocus)

/-- The alleles of a biallelic locus are its two alleles. -/
theorem univ_alleles : (Finset.univ : Finset (Allele b.locus)) = {b.allele₁, b.allele₂} := by
  ext x
  simp [b.exhaust x]

/-- A sum over the alleles of a biallelic locus has two terms. -/
theorem sum_alleles {M : Type*} [AddCommMonoid M] (f : Allele b.locus → M) :
    ∑ x : Allele b.locus, f x = f b.allele₁ + f b.allele₂ := by
  rw [b.univ_alleles, Finset.sum_pair b.ne]

end BiallelicLocus
