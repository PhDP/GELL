module

public import GELL.Genetics.Population.Offspring

@[expose] public section

/-!
# Genetic systems and modes of reproduction

How an offspring's genome comes from its parents. Species can be obligately sexual, obligately
asexual, or use several modes (aphids, *Daphnia*, many plants), so the mode belongs to each
reproductive event, not to the species.

**Modes** (`Mode`).
* *Clonal*: one parent, no meiosis; the offspring carries the parent's genome (apomixis, fission,
  budding).
* *Automictic*: one parent, meiosis; a gamete restores the parent's ploidy, here by gamete
  duplication.
* *Selfed*: one parent, two gametes.
* *Outcrossed*: one gamete from each of two parents.
* *Arrhenotokous*: one gamete develops alone, as haploid males do in haplodiploid species (bees,
  ants, wasps, thrips).

**Genetic systems** (`GeneticSystem`) say which gametes a genome makes and which genomes gametes
make, alone or in pairs; `GeneticSystem.IsOffspring` then gives the possible offspring of each
mode. The diploid system (`diploidSystem`) has the realized broods of
`GELL.Genetics.Population.Offspring` as its outcrossed and selfed offspring, and its automictic
offspring are homozygous at every locus. In the haplodiploid system (`haplodiploidSystem`),
females are diploid and males haploid: sons carry one gamete of their mother, and fathers pass
their whole genome to their daughters.

**Shares.** The share of a parent in an offspring is the expected number of copies, in the
offspring, of a gene copy of the parent. For a diploid parent it is `1` for clonal, automictic
and selfed offspring and `1/2` for outcrossed and arrhenotokous ones (`Mode.diploidShare`); a
haploid father passes his whole genome, so his share is `1` (`haplodiploidShare`). Shares weigh
offspring in fitness. With them, selfing has Fisher's (1941) automatic advantage: a plant that
selfs one ovule and sends one pollen grain out transmits `3/2` as many gene copies as an
outcrosser (`selfing_automatic_advantage`). Births are counted with weight `1/2` per parent for
outcrossed offspring and `1` otherwise (`Mode.birthWeight`), so that each birth counts once.

## References

* Fisher, R. A. (1941). Average excess and average effect of a gene substitution. *Ann. Eugen.*
  11, 53–63.
-/

/-- How an offspring is produced. -/
inductive Mode where
  /-- From one parent without meiosis: the offspring carries the parent's genome. -/
  | clonal
  /-- From one parent with meiosis: a gamete restores the parent's ploidy. -/
  | automictic
  /-- By selfing: two gametes from the same parent. -/
  | selfed
  /-- By outcrossing: one gamete from each of two parents. -/
  | outcrossed
  /-- From one gamete developing alone, as the haploid males of haplodiploid species. -/
  | arrhenotokous
  deriving DecidableEq

namespace Mode

instance : Fintype Mode where
  elems := {clonal, automictic, selfed, outcrossed, arrhenotokous}
  complete x := by cases x <;> simp

/-- The share of a diploid parent's genes that an offspring produced this way carries: `1` for
    clonal, automictic and selfed offspring, `1/2` for outcrossed and arrhenotokous ones. -/
noncomputable def diploidShare : Mode → ℝ
  | clonal => 1
  | automictic => 1
  | selfed => 1
  | outcrossed => 1 / 2
  | arrhenotokous => 1 / 2

theorem diploidShare_nonneg (m : Mode) : 0 ≤ m.diploidShare := by
  cases m <;> norm_num [diploidShare]

theorem diploidShare_le_one (m : Mode) : m.diploidShare ≤ 1 := by
  cases m <;> norm_num [diploidShare]

/-- The weight of an offspring in the count of births, per parent: `1/2` for outcrossed offspring,
    which have two parents, `1` for the others. -/
noncomputable def birthWeight : Mode → ℝ
  | outcrossed => 1 / 2
  | _ => 1

theorem birthWeight_nonneg (m : Mode) : 0 ≤ m.birthWeight := by
  cases m <;> norm_num [birthWeight]

end Mode

/-- Fisher's (1941) automatic advantage of selfing: a diploid plant that selfs one ovule and sends
    one pollen grain out transmits `3/2` as many gene copies as one that outcrosses both. -/
theorem selfing_automatic_advantage :
    Mode.selfed.diploidShare + Mode.outcrossed.diploidShare =
      3 / 2 * (Mode.outcrossed.diploidShare + Mode.outcrossed.diploidShare) := by
  norm_num [Mode.diploidShare]

/-! ## Genetic systems -/

/-- A genetic system: which gametes `Γ` a genome `G` can make, and which genomes gametes make, in
    pairs or alone. -/
structure GeneticSystem (G Γ : Type*) where
  /-- Genome `g` can make gamete `γ`: by meiosis, or by mitosis in a haploid. -/
  IsGamete : G → Γ → Prop
  /-- Two gametes fuse into genome `g`: fertilization. -/
  Fuses : Γ → Γ → G → Prop
  /-- A gamete doubles into genome `g`: automixis by gamete duplication. -/
  Doubles : Γ → G → Prop
  /-- A gamete develops alone into genome `g`: arrhenotoky. -/
  DevelopsAlone : Γ → G → Prop

namespace GeneticSystem

variable {G Γ : Type*} (sys : GeneticSystem G Γ)

/-- `c` can be an offspring of mode `m` of a parent `p`, with mate `q` (used only when
    outcrossing). -/
def IsOffspring : Mode → (p q c : G) → Prop
  | .clonal, p, _, c => c = p
  | .automictic, p, _, c => ∃ γ, sys.IsGamete p γ ∧ sys.Doubles γ c
  | .selfed, p, _, c => ∃ γ₁ γ₂, sys.IsGamete p γ₁ ∧ sys.IsGamete p γ₂ ∧ sys.Fuses γ₁ γ₂ c
  | .outcrossed, p, q, c => ∃ γ₁ γ₂, sys.IsGamete p γ₁ ∧ sys.IsGamete q γ₂ ∧ sys.Fuses γ₁ γ₂ c
  | .arrhenotokous, p, _, c => ∃ γ, sys.IsGamete p γ ∧ sys.DevelopsAlone γ c

/-- A clonal offspring is its parent's genome. -/
@[simp] theorem isOffspring_clonal {p q c : G} : sys.IsOffspring .clonal p q c ↔ c = p :=
  Iff.rfl

/-- Selfing is outcrossing with oneself. -/
theorem isOffspring_selfed_iff {p q c : G} :
    sys.IsOffspring .selfed p q c ↔ sys.IsOffspring .outcrossed p p c :=
  Iff.rfl

end GeneticSystem

/-! ## Diploids -/

section Diploid

variable {L : Loci}

/-- The diploid genetic system: a genome makes the gametes that carry, at every locus, one of its
    two alleles, and two gametes make the genome that carries both. No genome is haploid. -/
def diploidSystem (L : Loci) : GeneticSystem (DiploidGenotype.MultiLocus L) (Haplotype L) where
  IsGamete g γ := IsGameteOf γ g
  Fuses γ₁ γ₂ g := g = DiploidGenotype.MultiLocus.ofHaplotypes γ₁ γ₂
  Doubles γ g := g = DiploidGenotype.MultiLocus.ofHaplotypes γ γ
  DevelopsAlone _ _ := False

/-- Every offspring of a realized brood is an outcrossed offspring of its two parents (a selfed one
    when they are the same). -/
theorem Brood.isOffspring {ι κ : Type*} {g : ι → DiploidGenotype.MultiLocus L} (b : Brood g κ)
    (k : κ) :
    (diploidSystem L).IsOffspring .outcrossed (g (b.parents k).1) (g (b.parents k).2)
      (b.genome k) :=
  ⟨_, _, b.isGameteOf_fst k, b.isGameteOf_snd k, rfl⟩

/-- Automixis by gamete duplication makes complete homozygotes in one generation. -/
theorem isHomozygous_of_isOffspring_automictic {p q c : DiploidGenotype.MultiLocus L}
    (h : (diploidSystem L).IsOffspring .automictic p q c) (l : {x // x ∈ L}) :
    (c.at l).IsHomozygous := by
  obtain ⟨γ, -, rfl⟩ := h
  rw [DiploidGenotype.MultiLocus.ofHaplotypes_at]
  exact DiploidGenotype.isHomozygous_mk_self _

/-- A diploid makes no offspring by arrhenotoky. -/
theorem not_isOffspring_arrhenotokous {p q c : DiploidGenotype.MultiLocus L} :
    ¬ (diploidSystem L).IsOffspring .arrhenotokous p q c :=
  fun ⟨_, _, h⟩ => h

end Diploid

/-! ## Haplodiploids -/

section Haplodiploid

variable {L : Loci}

/-- The haplodiploid genetic system: females are diploid (`Sum.inl`) and males haploid
    (`Sum.inr`). Females make gametes by meiosis, males by mitosis, passing their whole genome.
    Fertilized eggs become daughters, unfertilized ones sons. -/
def haplodiploidSystem (L : Loci) :
    GeneticSystem (DiploidGenotype.MultiLocus L ⊕ Haplotype L) (Haplotype L) where
  IsGamete
    | .inl g, γ => IsGameteOf γ g
    | .inr h, γ => γ = h
  Fuses γ₁ γ₂ c := c = .inl (DiploidGenotype.MultiLocus.ofHaplotypes γ₁ γ₂)
  Doubles γ c := c = .inl (DiploidGenotype.MultiLocus.ofHaplotypes γ γ)
  DevelopsAlone γ c := c = .inr γ

/-- A son carries one gamete of his mother. -/
theorem haplodiploid_son_iff {g : DiploidGenotype.MultiLocus L}
    {q c : DiploidGenotype.MultiLocus L ⊕ Haplotype L} :
    (haplodiploidSystem L).IsOffspring .arrhenotokous (.inl g) q c ↔
      ∃ γ, IsGameteOf γ g ∧ c = .inr γ :=
  Iff.rfl

/-- A daughter carries one gamete of her mother and the whole genome of her father. -/
theorem haplodiploid_daughter_iff {g : DiploidGenotype.MultiLocus L} {h : Haplotype L}
    {c : DiploidGenotype.MultiLocus L ⊕ Haplotype L} :
    (haplodiploidSystem L).IsOffspring .outcrossed (.inl g) (.inr h) c ↔
      ∃ γ, IsGameteOf γ g ∧ c = .inl (DiploidGenotype.MultiLocus.ofHaplotypes γ h) := by
  constructor
  · rintro ⟨γ₁, γ₂, h₁, h₂, hc⟩
    exact ⟨γ₁, h₁, h₂ ▸ hc⟩
  · rintro ⟨γ, hγ, hc⟩
    exact ⟨γ, h, hγ, rfl, hc⟩

/-- The share of a parent of a haplodiploid species: a diploid female's is that of any diploid; a
    haploid male passes his whole genome, so his share is `1`. -/
noncomputable def haplodiploidShare : DiploidGenotype.MultiLocus L ⊕ Haplotype L → Mode → ℝ
  | .inl _, m => m.diploidShare
  | .inr _, _ => 1

end Haplodiploid
