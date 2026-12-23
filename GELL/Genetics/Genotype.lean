module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import GELL.Genetics.Locus

@[expose] public section

/-!
# Genotypes

Diploids carry two copies at each autosomal locus (one from each parent) and haploids carry one.

`DiploidGenotype` uses `Sym2` instead of `Allele l × Allele l` so `Aa` is the same as `aA`.
-/

/-- The diploid genotype at locus `l`: an unordered pair of alleles. Write `s(a, b)`. -/
def DiploidGenotype (l : Locus) := Sym2 (Allele l)

/-- The haploid genotype at locus `l`: a single allele, since there are no homologous
    chromosomes to pair it with. -/
abbrev HaploidGenotype (l : Locus) := Allele l

/-- A multi-locus gamete (haplotype) across a set of loci: one allele at each locus. -/
def Haplotype (L : Loci) := (l : {x // x ∈ L}) → Allele l.val

instance (L : Loci) : DecidableEq (Haplotype L) :=
  inferInstanceAs (DecidableEq ((l : {x // x ∈ L}) → Allele l.val))

instance (L : Loci) : Fintype (Haplotype L) :=
  inferInstanceAs (Fintype ((l : {x // x ∈ L}) → Allele l.val))

instance (L : Loci) : Nonempty (Haplotype L) :=
  inferInstanceAs (Nonempty ((l : {x // x ∈ L}) → Allele l.val))

namespace DiploidGenotype

instance (l : Locus) : DecidableEq (DiploidGenotype l) := Sym2.instDecidableEq

instance (l : Locus) : Fintype (DiploidGenotype l) := Sym2.instFintype

instance (l : Locus) : Nonempty (DiploidGenotype l) :=
  let ⟨a⟩ := (inferInstance : Nonempty (Allele l)); ⟨s(a, a)⟩

/-- Build a genotype from the two alleles an individual inherited. -/
def mk {l : Locus} (a b : Allele l) : DiploidGenotype l := s(a, b)

/-- A genotype does not depend on the order of its two alleles. -/
theorem mk_comm {l : Locus} (a b : Allele l) : mk a b = mk b a := Sym2.eq_swap

/-- Two genotypes are equal when they pair the same alleles, in either order. -/
theorem mk_eq_mk_iff {l : Locus} {a b c d : Allele l} :
    mk a b = mk c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := Sym2.eq_iff

/-- Every genotype is a pair of alleles: the induction principle for `DiploidGenotype`. -/
@[elab_as_elim] theorem ind {l : Locus} {motive : DiploidGenotype l → Prop}
    (h : ∀ a b, motive (mk a b)) : ∀ g, motive g := Sym2.ind h

/-! ### Zygosity -/

/-- The individual carries two copies of the same allele at this locus. -/
def IsHomozygous {l : Locus} (g : DiploidGenotype l) : Prop := g.IsDiag

/-- The individual carries different alleles at this locus. -/
def IsHeterozygous {l : Locus} (g : DiploidGenotype l) : Prop := ¬ g.IsDiag

instance {l : Locus} (g : DiploidGenotype l) : Decidable (IsHomozygous g) :=
  Sym2.IsDiag.decidablePred (Allele l) g

instance {l : Locus} (g : DiploidGenotype l) : Decidable (IsHeterozygous g) :=
  inferInstanceAs (Decidable ¬ IsHomozygous g)

/-- Two copies of the same allele make a homozygote. -/
@[simp] theorem isHomozygous_mk_self {l : Locus} (a : Allele l) : IsHomozygous (mk a a) := by
  simp [IsHomozygous, mk]

/-- A genotype is homozygous exactly when its two alleles are the same. -/
theorem isHomozygous_iff {l : Locus} {a b : Allele l} : IsHomozygous (mk a b) ↔ a = b :=
  Sym2.mk_isDiag_iff

/-- A genotype is heterozygous exactly when its two alleles differ. -/
theorem isHeterozygous_iff {l : Locus} {a b : Allele l} : IsHeterozygous (mk a b) ↔ a ≠ b :=
  Sym2.mk_isDiag_iff.not

/-! ### Allelic dosage

`dose a g` counts how many of the individual's two copies are allele `a` (`0`, `1`, or `2`). -/

/-- The number of copies of allele `a` carried by genotype `g` (`0`, `1`, or `2`). -/
def dose {l : Locus} (a : Allele l) : DiploidGenotype l → ℕ :=
  Sym2.lift ⟨fun x y => (if x = a then 1 else 0) + (if y = a then 1 else 0),
    fun _ _ => Nat.add_comm _ _⟩

/-- The dose of an allele counts its copies among the two alleles of the genotype. -/
@[simp] theorem dose_mk {l : Locus} (a x y : Allele l) :
    dose a (mk x y) = (if x = a then 1 else 0) + (if y = a then 1 else 0) := rfl

/-- A homozygote carries two copies of its allele. -/
theorem dose_self {l : Locus} (a : Allele l) : dose a (mk a a) = 2 := by simp

/-- A diploid carries at most two copies of an allele. -/
theorem dose_le_two {l : Locus} (a : Allele l) (g : DiploidGenotype l) : dose a g ≤ 2 := by
  induction g using DiploidGenotype.ind with
  | h x y => dsimp; split_ifs <;> omega

/-- A homozygote carries two copies of one allele and none of any other. -/
theorem dose_homozygous {l : Locus} (a b : Allele l) (h : a ≠ b) : dose a (mk b b) = 0 := by
  simp [Ne.symm h]

/-- Dosage equals `2` if and only if the genotype is homozygous for `a`. -/
theorem dose_eq_two_iff {l : Locus} {a : Allele l} {g : DiploidGenotype l} :
    dose a g = 2 ↔ g = mk a a := by
  induction g using DiploidGenotype.ind with
  | h x y =>
    rw [dose_mk, mk_eq_mk_iff]
    split_ifs <;> simp_all

/-- A diploid carries exactly two allele copies at a locus, however they are distributed
    over the alleles. -/
theorem sum_dose {l : Locus} (g : DiploidGenotype l) : ∑ a, dose a g = 2 := by
  induction g using DiploidGenotype.ind with
  | h x y =>
    simp only [dose_mk, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Across several loci

A diploid individual carries an unordered pair of phased multi-locus haplotypes
(`Sym2 (Haplotype L)`), preserving cis/trans phase (`AB/ab` vs. `Ab/aB`) for linkage and
recombination while projecting cleanly to single-locus diploid genotypes via `MultiLocus.at`. -/

/-- A phased multi-locus diploid genotype across `L`: an unordered pair of haplotypes. -/
def MultiLocus (L : Loci) := Sym2 (Haplotype L)

instance (L : Loci) : DecidableEq (MultiLocus L) := Sym2.instDecidableEq

instance (L : Loci) : Fintype (MultiLocus L) := Sym2.instFintype

/-- The single-locus diploid genotype this individual carries at locus `l`. -/
def MultiLocus.at {L : Loci} (g : MultiLocus L) (l : {x // x ∈ L}) : DiploidGenotype l.val :=
  Sym2.map (fun h => h l) g

/-- Union of two parental gametes (haplotypes) into a phased multi-locus diploid genotype. -/
def MultiLocus.ofHaplotypes {L : Loci} (h₁ h₂ : Haplotype L) : MultiLocus L :=
  s(h₁, h₂)

/-- A genome does not depend on the order of its two haplotypes. -/
theorem MultiLocus.ofHaplotypes_comm {L : Loci} (h₁ h₂ : Haplotype L) :
    ofHaplotypes h₁ h₂ = ofHaplotypes h₂ h₁ := Sym2.eq_swap

/-- Two genomes are equal when they pair the same haplotypes, in either order. -/
theorem MultiLocus.ofHaplotypes_eq_iff {L : Loci} {h₁ h₂ k₁ k₂ : Haplotype L} :
    ofHaplotypes h₁ h₂ = ofHaplotypes k₁ k₂ ↔ (h₁ = k₁ ∧ h₂ = k₂) ∨ (h₁ = k₂ ∧ h₂ = k₁) :=
  Sym2.eq_iff

/-- Every genome is a pair of haplotypes: the induction principle for `MultiLocus`. -/
@[elab_as_elim] theorem MultiLocus.ind {L : Loci} {motive : MultiLocus L → Prop}
    (h : ∀ h₁ h₂, motive (ofHaplotypes h₁ h₂)) : ∀ g, motive g := Sym2.ind h

/-- At each locus, the genotype made of two haplotypes pairs their alleles. -/
@[simp] theorem MultiLocus.ofHaplotypes_at {L : Loci} (h₁ h₂ : Haplotype L) (l : {x // x ∈ L}) :
    (MultiLocus.ofHaplotypes h₁ h₂).at l = mk (h₁ l) (h₂ l) := rfl

end DiploidGenotype
