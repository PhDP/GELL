module

public import GELL.Genetics.Gametes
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
* *Outcrossed*: one gamete from each of two parents, for the parent that bears the offspring.
* *Sired*: the same offspring, for the other parent, which fertilizes it.
* *Arrhenotokous*: one gamete develops alone, as haploid males do in haplodiploid species (bees,
  ants, wasps, thrips).

An outcrossed offspring is borne by one parent and sired by the other, so that counting births by
the modes in which an individual bears its offspring (`Mode.bearing`) counts every birth once.

**Genetic systems** (`GeneticSystem`). A genetic system gives the gametes a genome makes, as a
distribution, the genomes that gametes make, in pairs or alone, and the modes open to each genome:
the males of a haplodiploid species sire and do nothing else. The possible offspring of each mode
follow (`GeneticSystem.IsOffspring`), and so do the shares of the parents. The diploid system
(`diploidSystem`) has the realized broods of `GELL.Genetics.Population.Offspring` as its outcrossed
offspring, and its automictic offspring are homozygous at every locus. In the haplodiploid system
(`haplodiploidSystem`), females are diploid and males haploid: sons carry one gamete of their
mother, and fathers pass their whole genome to their daughters. Any system can have separate sexes,
set by an X and a Y chromosome (`GeneticSystem.withSexes`): females bear the offspring and males
sire them, half of the offspring being sons. Several species, each with its own system, make one
system in which offspring stay in the species of their parents (`GeneticSystem.within`), such as
diploids with different loci (`diploidSpecies`); a system over several species can also let them
hybridize.

**Shares** (`GeneticSystem.share`). The share of a parent in an offspring is the expected number of
copies, in the offspring, of a gene copy of the parent. It is not stipulated but follows from
segregation (`GeneticSystem.IsGene.expect_transmitted`): the gametes of a diploid each carry a given
copy with probability `1/2`, and those of a haploid carry its whole genome. The share of a diploid
is therefore `1` in its clonal, automictic and selfed offspring and `1/2` in those it bears by
outcrossing or sires (`diploidSystem_share`), and that of a haploid father is `1`. Shares weigh
offspring in fitness. With them, selfing has Fisher's (1941) automatic advantage: a plant that selfs
an ovule and sends pollen out transmits `3/2` as many gene copies as an outcrosser, whatever the
genetic system (`GeneticSystem.selfing_automatic_advantage`).

## References

* Fisher, R. A. (1941). Average excess and average effect of a gene substitution. *Ann. Eugen.*
  11, 53–63.
-/

/-- How an offspring is produced, as seen by one of its parents. -/
inductive Mode where
  /-- From one parent without meiosis: the offspring carries the parent's genome. -/
  | clonal
  /-- From one parent with meiosis: a gamete restores the parent's ploidy. -/
  | automictic
  /-- By selfing: two gametes from the same parent. -/
  | selfed
  /-- By outcrossing, borne by the parent: one of the two gametes is its own. -/
  | outcrossed
  /-- By outcrossing, borne by another: the parent fertilizes it. -/
  | sired
  /-- From one gamete developing alone, as the haploid males of haplodiploid species. -/
  | arrhenotokous
  deriving DecidableEq

namespace Mode

instance : Fintype Mode where
  elems := {clonal, automictic, selfed, outcrossed, sired, arrhenotokous}
  complete x := by cases x <;> simp

/-- The modes by which an individual bears its offspring: all of them but siring. Every offspring
    is borne once, so that counting births by these modes counts each of them once. -/
def bearing : Finset Mode := {clonal, automictic, selfed, outcrossed, arrhenotokous}

/-- An individual bears its offspring, unless it sires them. -/
@[simp] theorem mem_bearing {m : Mode} : m ∈ bearing ↔ m ≠ sired := by
  cases m <;> simp [bearing]

/-- The modes by which an individual reproduces alone. -/
def solitary : Finset Mode := {clonal, automictic, selfed, arrhenotokous}

/-- An individual reproduces alone, unless it outcrosses, as the bearer or as the sire. -/
theorem mem_solitary {m : Mode} : m ∈ solitary ↔ m ≠ outcrossed ∧ m ≠ sired := by
  cases m <;> simp [solitary]

/-- An offspring produced alone is borne by its parent. -/
theorem solitary_subset_bearing : solitary ⊆ bearing := fun _ hm =>
  mem_bearing.mpr (mem_solitary.mp hm).2

/-- The parent that gives the second gamete, of a parent `p` and a mate `q`: the mate when
    outcrossing or siring, the parent itself otherwise. -/
def secondParent {α : Type*} : Mode → (p q : α) → α
  | .outcrossed, _, q => q
  | .sired, _, q => q
  | _, p, _ => p

end Mode

/-! ## Genetic systems -/

/-- A genetic system: the gametes `Γ` that a genome `G` makes, the genomes that gametes make, in
    pairs or alone, and who can reproduce how and with whom. -/
structure GeneticSystem (G Γ : Type*) [Fintype Γ] where
  /-- The gametes of a genome: the probability that a gamete it makes is `γ`. -/
  gametes : G → FreqDist Γ
  /-- The probability that a gamete of genome `g` carries a given gene copy of `g`: `1/2` after the
      meiosis of a diploid, `1` for a haploid, which passes its whole genome
      (`GeneticSystem.IsGene`). -/
  gameteShare : G → ℝ
  /-- That probability is between `0` and `1`. -/
  gameteShare_mem : ∀ g, gameteShare g ∈ Set.Icc (0 : ℝ) 1
  /-- Fertilization: the genome that two gametes make, if they make one. The first gamete comes
      from the parent that bears the offspring. -/
  fuse : Γ → Γ → Option G
  /-- The genome that a gamete makes by developing alone, if it can: arrhenotoky. -/
  develop : Γ → Option G
  /-- The modes of reproduction open to a genome. -/
  modes : G → Set Mode
  /-- The first genome can bear offspring that the second one sires: any two hermaphrodites, a
      female and a male, two mating types. -/
  CanMate : G → G → Prop

namespace GeneticSystem

variable {G Γ : Type*} [Fintype Γ] (sys : GeneticSystem G Γ)

/-! ### Possible offspring -/

/-- The genome of an offspring of mode `m` of a parent `p`, made with a gamete `γ₁` of `p` and a
    second gamete `γ₂`: that of `p` again when selfing, that of its mate when outcrossing or
    siring. The modes that use one gamete or none ignore the others. -/
def zygote : Mode → (p : G) → (γ₁ γ₂ : Γ) → Option G
  | .clonal, p, _, _ => some p
  | .automictic, _, γ₁, _ => sys.fuse γ₁ γ₁
  | .selfed, _, γ₁, γ₂ => sys.fuse γ₁ γ₂
  | .outcrossed, _, γ₁, γ₂ => sys.fuse γ₁ γ₂
  | .sired, _, γ₁, γ₂ => sys.fuse γ₂ γ₁
  | .arrhenotokous, _, γ₁, _ => sys.develop γ₁

/-- Mode `m` is open to a parent `p`, with mate `q` when it outcrosses or sires: the genetic system
    gives this mode to `p` and, for a pair, the other role to `q`, and the two can mate. -/
def Allows (m : Mode) (p q : G) : Prop :=
  m ∈ sys.modes p ∧
    (m = .outcrossed → .sired ∈ sys.modes q ∧ sys.CanMate p q) ∧
      (m = .sired → .outcrossed ∈ sys.modes q ∧ sys.CanMate q p)

/-- A mode by which an individual reproduces alone is open to every genome that has it. -/
theorem allows_iff_of_mem_solitary {m : Mode} (hm : m ∈ Mode.solitary) {p q : G} :
    sys.Allows m p q ↔ m ∈ sys.modes p := by
  obtain ⟨h₁, h₂⟩ := Mode.mem_solitary.mp hm
  simp [Allows, h₁, h₂]

/-- `c` can be an offspring of mode `m` of a parent `p`, with mate `q` (used only when outcrossing
    or siring): the mode is open to them, and they can make gametes that make `c`. -/
def IsOffspring (m : Mode) (p q c : G) : Prop :=
  sys.Allows m p q ∧ ∃ γ₁ γ₂, 0 < (sys.gametes p).prob γ₁ ∧
    0 < (sys.gametes (m.secondParent p q)).prob γ₂ ∧ sys.zygote m p γ₁ γ₂ = some c

/-- A clonal offspring carries its parent's genome. -/
theorem isOffspring_clonal {p q c : G} :
    sys.IsOffspring .clonal p q c ↔ .clonal ∈ sys.modes p ∧ c = p := by
  obtain ⟨γ, hγ⟩ := (sys.gametes p).exists_pos
  rw [IsOffspring, allows_iff_of_mem_solitary sys (by decide)]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨γ, γ, hγ, hγ, congrArg some h.symm⟩⟩
  rintro ⟨_, _, _, _, h⟩
  exact (Option.some.inj h).symm

/-- An outcrossed offspring is the same one for the parent that bears it and for its sire. -/
theorem isOffspring_sired {p q c : G} :
    sys.IsOffspring .sired q p c ↔ sys.IsOffspring .outcrossed p q c := by
  constructor
  · rintro ⟨⟨hq, -, h⟩, γ₁, γ₂, h₁, h₂, hc⟩
    exact ⟨⟨(h rfl).1, fun _ => ⟨hq, (h rfl).2⟩, by simp⟩, γ₂, γ₁, h₂, h₁, hc⟩
  · rintro ⟨⟨hp, h, -⟩, γ₁, γ₂, h₁, h₂, hc⟩
    exact ⟨⟨(h rfl).1, by simp, fun _ => ⟨hp, (h rfl).2⟩⟩, γ₂, γ₁, h₂, h₁, hc⟩

/-- Selfing is outcrossing with oneself, for the genomes to which both are open. -/
theorem isOffspring_selfed_iff {p q c : G} (hs : .selfed ∈ sys.modes p)
    (ho : sys.Allows .outcrossed p p) :
    sys.IsOffspring .selfed p q c ↔ sys.IsOffspring .outcrossed p p c :=
  ⟨fun h => ⟨ho, h.2⟩,
    fun h => ⟨(sys.allows_iff_of_mem_solitary (by decide)).mpr hs, h.2⟩⟩

/-- Reproduction alone does not depend on any mate. -/
theorem isOffspring_iff_of_mem_solitary {m : Mode} (hm : m ∈ Mode.solitary) {p q q' c : G} :
    sys.IsOffspring m p q c ↔ sys.IsOffspring m p q' c := by
  have hs : m.secondParent p q = m.secondParent p q' := by
    cases m <;> first | rfl | exact absurd hm (by decide)
  rw [IsOffspring, IsOffspring, allows_iff_of_mem_solitary sys hm,
    allows_iff_of_mem_solitary sys hm, hs]

/-! ### Shares -/

/-- The share of a parent `g` in its offspring of mode `m`: the expected number of copies, in the
    offspring, of a gene copy of the parent (`GeneticSystem.IsGene.expect_transmitted`). It is `1`
    in a clone and the share of one gamete, or of two, in the other offspring. -/
noncomputable def share : Mode → G → ℝ
  | .clonal, _ => 1
  | .automictic, g => 2 * sys.gameteShare g
  | .selfed, g => 2 * sys.gameteShare g
  | .outcrossed, g => sys.gameteShare g
  | .sired, g => sys.gameteShare g
  | .arrhenotokous, g => sys.gameteShare g

/-- A share is never negative. -/
theorem share_nonneg (m : Mode) (g : G) : 0 ≤ sys.share m g := by
  have h := (sys.gameteShare_mem g).1
  cases m <;> simp only [share] <;> linarith

/-- A gene of the genetic system, with `copies g` copies in genome `g` and `carried γ` copies in
    gamete `γ`. The gametes of `g` carry each of its copies with probability `gameteShare g`
    (Mendel's first law), and a genome has the copies of the gametes that made it. -/
structure IsGene (copies : G → ℝ) (carried : Γ → ℝ) : Prop where
  /-- Segregation: a gamete carries each copy with the same probability. -/
  segregates : ∀ g, (sys.gametes g).expect carried = sys.gameteShare g * copies g
  /-- A fertilized genome has the copies of its two gametes. -/
  fuse : ∀ {γ₁ γ₂ g}, sys.fuse γ₁ γ₂ = some g → copies g = carried γ₁ + carried γ₂
  /-- A genome that comes from one gamete has the copies of that gamete. -/
  develop : ∀ {γ g}, sys.develop γ = some g → copies g = carried γ

/-- The copies of a gene that an offspring of mode `m` has from its parent `p`, when the parent
    gave the gamete `γ₁`, and `γ₂` as well when it selfed. -/
def transmitted (copies : G → ℝ) (carried : Γ → ℝ) : Mode → (p : G) → (γ₁ γ₂ : Γ) → ℝ
  | .clonal, p, _, _ => copies p
  | .automictic, _, γ₁, _ => 2 * carried γ₁
  | .selfed, _, γ₁, γ₂ => carried γ₁ + carried γ₂
  | .outcrossed, _, γ₁, _ => carried γ₁
  | .sired, _, γ₁, _ => carried γ₁
  | .arrhenotokous, _, γ₁, _ => carried γ₁

variable {sys} {copies : G → ℝ} {carried : Γ → ℝ}

/-- The copies that an offspring has of a gene are those of its parent, plus those of the gamete of
    its mate when it has two parents. -/
theorem IsGene.copies_zygote (h : sys.IsGene copies carried) {m : Mode} {p c : G} {γ₁ γ₂ : Γ}
    (hc : sys.zygote m p γ₁ γ₂ = some c) :
    copies c = transmitted copies carried m p γ₁ γ₂ +
      if m = .outcrossed ∨ m = .sired then carried γ₂ else 0 := by
  cases m <;> simp only [zygote, transmitted] at hc ⊢
  · rw [← Option.some.inj hc]; simp
  · rw [h.fuse hc]; simp; ring
  · rw [h.fuse hc]; simp
  · rw [h.fuse hc]; simp
  · rw [h.fuse hc]; simp [add_comm]
  · rw [h.develop hc]; simp

/-- **Shares follow from segregation.** Over the gametes of a parent and those of its mate, the
    expected number of copies of a gene that an offspring of mode `m` has from its parent is the
    share of the parent times its own number of copies. -/
theorem IsGene.expect_transmitted (h : sys.IsGene copies carried) (m : Mode) (p q : G) :
    ((sys.gametes p).expect fun γ₁ => (sys.gametes (m.secondParent p q)).expect fun γ₂ =>
      transmitted copies carried m p γ₁ γ₂) = sys.share m p * copies p := by
  cases m <;> simp only [transmitted, share, Mode.secondParent, FreqDist.expect_const,
    FreqDist.expect_const_mul, FreqDist.expect_add, h.segregates] <;> ring

variable (sys)

/-- **The automatic advantage of selfing** (Fisher 1941), in any genetic system: an individual that
    selfs an offspring and sires another transmits `3/2` as many gene copies as one that bears and
    sires one offspring each by outcrossing. -/
theorem selfing_automatic_advantage (g : G) :
    sys.share .selfed g + sys.share .sired g =
      3 / 2 * (sys.share .outcrossed g + sys.share .sired g) := by
  simp only [share]
  ring

/-! ### Restricted and combined systems -/

/-- The genetic system in which each genome keeps only the modes `M` gives it: self-incompatible
    plants, obligate asexuals, sterile hybrids. -/
def restrict (M : G → Set Mode) : GeneticSystem G Γ :=
  { sys with modes := fun g => sys.modes g ∩ M g }

/-- Restricting a genetic system adds no offspring. -/
theorem isOffspring_of_restrict {M : G → Set Mode} {m : Mode} {p q c : G}
    (h : (sys.restrict M).IsOffspring m p q c) : sys.IsOffspring m p q c :=
  ⟨⟨h.1.1.1, fun hm => ⟨(h.1.2.1 hm).1.1, (h.1.2.1 hm).2⟩,
    fun hm => ⟨(h.1.2.2 hm).1.1, (h.1.2.2 hm).2⟩⟩, h.2⟩

/-- The same genetic system for organisms that carry no species name, whose genotype is a genome
    under the only name `()`. Species can then be derived from who can interbreed with whom. -/
noncomputable def unnamed : GeneticSystem (Σ _ : Unit, G) Γ where
  gametes g := sys.gametes g.2
  gameteShare g := sys.gameteShare g.2
  gameteShare_mem g := sys.gameteShare_mem g.2
  fuse γ₁ γ₂ := (sys.fuse γ₁ γ₂).map (Sigma.mk ())
  develop γ := (sys.develop γ).map (Sigma.mk ())
  modes g := sys.modes g.2
  CanMate p q := sys.CanMate p.2 q.2

/-- Without names, offspring are those of the genetic system. -/
theorem isOffspring_unnamed {m : Mode} {p q c : Σ _ : Unit, G} :
    sys.unnamed.IsOffspring m p q c ↔ sys.IsOffspring m p.2 q.2 c.2 := by
  have hz : ∀ γ₁ γ₂, sys.unnamed.zygote m p γ₁ γ₂ = (sys.zygote m p.2 γ₁ γ₂).map (Sigma.mk ()) :=
    fun γ₁ γ₂ => by cases m <;> rfl
  have hs : (m.secondParent p q).2 = m.secondParent p.2 q.2 := by cases m <;> rfl
  refine and_congr Iff.rfl (exists₂_congr fun γ₁ γ₂ => and_congr Iff.rfl (and_congr ?_ ?_))
  · rw [← hs]
    rfl
  · rw [hz, Option.map_eq_some_iff]
    exact ⟨fun ⟨g, hg, h⟩ => by rw [hg, ← h], fun h => ⟨c.2, h, rfl⟩⟩

/-- Without names, shares are those of the genetic system. -/
theorem share_unnamed (m : Mode) (g : Σ _ : Unit, G) : sys.unnamed.share m g = sys.share m g.2 := by
  cases m <;> rfl

end GeneticSystem

/-! ### Separate sexes -/

/-- The sex of an individual, in species in which it is set by its chromosomes. -/
inductive Sex where
  /-- Two X chromosomes. It bears the offspring. -/
  | female
  /-- An X and a Y chromosome. It sires them. -/
  | male
  deriving DecidableEq

/-- The sex chromosome that a gamete carries. -/
inductive SexChromosome where
  /-- Carried by all the gametes of a female, and by half of those of a male. -/
  | X
  /-- Carried by the other half of the gametes of a male. -/
  | Y
  deriving DecidableEq

instance : Fintype Sex where
  elems := {.female, .male}
  complete s := by cases s <;> decide

instance : Fintype SexChromosome where
  elems := {.X, .Y}
  complete c := by cases c <;> decide

instance : Nonempty SexChromosome := ⟨.X⟩

/-- The sex that two chromosomes give, if any: two Y do not make an individual. -/
def SexChromosome.sex : SexChromosome → SexChromosome → Option Sex
  | .X, .X => some .female
  | .X, .Y => some .male
  | .Y, .X => some .male
  | .Y, .Y => none

/-- The sex chromosomes that an individual gives to its gametes. -/
noncomputable def Sex.gametes : Sex → FreqDist SexChromosome
  | .female => FreqDist.pure .X
  | .male => FreqDist.uniform SexChromosome

namespace GeneticSystem

variable {G Γ : Type*} [Fintype Γ] (sys : GeneticSystem G Γ)

/-- **Separate sexes.** The genetic system `sys`, for a species whose sex is set by chromosomes. A
    genome has a sex, and a gamete a sex chromosome drawn apart from the rest. Females bear
    offspring, by outcrossing or alone when `sys` lets them, and males sire them, so that nobody
    does both, and it takes one of each to outcross. -/
noncomputable def withSexes : GeneticSystem (Sex × G) (SexChromosome × Γ) where
  gametes g := g.1.gametes.prod (sys.gametes g.2)
  gameteShare g := sys.gameteShare g.2
  gameteShare_mem g := sys.gameteShare_mem g.2
  fuse γ₁ γ₂ := (SexChromosome.sex γ₁.1 γ₂.1).bind fun s => (sys.fuse γ₁.2 γ₂.2).map (Prod.mk s)
  develop _ := none
  modes
    | (.female, g) => sys.modes g ∩ {.clonal, .automictic, .outcrossed}
    | (.male, g) => sys.modes g ∩ {.sired}
  CanMate p q := p.1 = .female ∧ q.1 = .male ∧ sys.CanMate p.2 q.2

/-- With separate sexes, outcrossing takes a female that bears the offspring and a male that sires
    it. The offspring are those of the genetic system, and can be of either sex. -/
theorem isOffspring_withSexes_outcrossed {p q c : Sex × G} :
    sys.withSexes.IsOffspring .outcrossed p q c ↔
      p.1 = .female ∧ q.1 = .male ∧ sys.IsOffspring .outcrossed p.2 q.2 c.2 := by
  obtain ⟨s, g⟩ := p
  obtain ⟨s', g'⟩ := q
  obtain ⟨s'', c⟩ := c
  constructor
  · rintro ⟨⟨hp, h, -⟩, γ₁, γ₂, h₁, h₂, hc⟩
    obtain ⟨hq, rfl, rfl, hm⟩ := h rfl
    obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp ht
    cases he
    exact ⟨rfl, rfl, ⟨hp.1, fun _ => ⟨hq.1, hm⟩, by simp⟩, γ₁.2, γ₂.2,
      pos_of_mul_pos_right h₁ (FreqDist.nonneg _ _), pos_of_mul_pos_right h₂ (FreqDist.nonneg _ _),
      hd⟩
  · rintro ⟨rfl, rfl, ⟨hp, h, -⟩, γ₁, γ₂, h₁, h₂, hc⟩
    obtain ⟨hq, hm⟩ := h rfl
    have hX : 0 < (Sex.gametes .female).prob .X := by simp [Sex.gametes, FreqDist.pure]
    have hY : ∀ k, 0 < (Sex.gametes .male).prob k := fun k => by
      simp only [Sex.gametes, FreqDist.uniform]
      positivity
    refine ⟨⟨⟨hp, by simp⟩, fun _ => ⟨⟨hq, rfl⟩, rfl, rfl, hm⟩, by simp⟩, (.X, γ₁),
      ((match s'' with | .female => .X | .male => .Y), γ₂), mul_pos hX h₁, mul_pos (hY _) h₂, ?_⟩
    have hc' : sys.fuse γ₁ γ₂ = some c := hc
    cases s'' <;> simp [zygote, withSexes, SexChromosome.sex, hc']

/-- **As many sons as daughters.** Half of the gametes of a male carry a Y chromosome, and make
    sons, whatever the rest of its genome. -/
theorem expect_gametes_withSexes_male (g : G) :
    ((sys.withSexes.gametes (.male, g)).expect fun γ => if γ.1 = .Y then 1 else 0) = 1 / 2 := by
  have hcard : Fintype.card SexChromosome = 2 := rfl
  change (((Sex.gametes .male).prod (sys.gametes g)).expect
    fun γ => if γ.1 = SexChromosome.Y then 1 else 0) = 1 / 2
  rw [FreqDist.expect_prod]
  change ((Sex.gametes .male).expect fun k => (sys.gametes g).expect
    fun _ => if k = SexChromosome.Y then 1 else 0) = 1 / 2
  simp only [FreqDist.expect_const]
  simp [FreqDist.expect, Sex.gametes, FreqDist.uniform, hcard]

/-- A gene of the genetic system is still one with separate sexes: it is on an autosome. -/
theorem IsGene.withSexes {sys : GeneticSystem G Γ} {copies : G → ℝ} {carried : Γ → ℝ}
    (h : sys.IsGene copies carried) :
    sys.withSexes.IsGene (fun g => copies g.2) fun γ => carried γ.2 where
  segregates g := by
    change ((g.1.gametes.prod (sys.gametes g.2)).expect fun γ => carried γ.2) = _
    rw [FreqDist.expect_prod]
    simp only [h.segregates, FreqDist.expect_const]
    rfl
  fuse {γ₁ γ₂ g} hg := by
    obtain ⟨t, -, ht⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact h.fuse hd
  develop hg := by cases hg

end GeneticSystem

/-! ### Several species -/

namespace GeneticSystem

variable {S : Type*} [Fintype S] [DecidableEq S] {G Γ : S → Type*} [∀ s, Fintype (Γ s)]
  [∀ s, DecidableEq (Γ s)]

/-- Several species, each with its own genetic system: one system for all of them, in which two
    individuals mate only within a species. -/
noncomputable def within (sys : (s : S) → GeneticSystem (G s) (Γ s)) :
    GeneticSystem (Sigma G) (Sigma Γ) where
  gametes g := ((sys g.1).gametes g.2).map (Sigma.mk g.1)
  gameteShare g := (sys g.1).gameteShare g.2
  gameteShare_mem g := (sys g.1).gameteShare_mem g.2
  fuse γ₁ γ₂ := if h : γ₁.1 = γ₂.1 then ((sys γ₂.1).fuse (h ▸ γ₁.2) γ₂.2).map (Sigma.mk γ₂.1)
    else none
  develop γ := ((sys γ.1).develop γ.2).map (Sigma.mk γ.1)
  modes g := (sys g.1).modes g.2
  CanMate p q := ∃ h : p.1 = q.1, (sys q.1).CanMate (h ▸ p.2) q.2

/-- Species that do not hybridize: every offspring is of the species of its parent. -/
theorem species_eq_of_isOffspring_within {sys : (s : S) → GeneticSystem (G s) (Γ s)} {m : Mode}
    {p q c : Sigma G} (h : (within sys).IsOffspring m p q c) : c.1 = p.1 := by
  obtain ⟨hm, γ₁, γ₂, h₁, h₂, hc⟩ := h
  -- A gamete is of the species of the genome that makes it.
  have hγ : ∀ {g : Sigma G} {γ : Sigma Γ}, 0 < ((within sys).gametes g).prob γ → γ.1 = g.1 :=
    fun {g γ} h => by
      obtain ⟨_, rfl, -⟩ := (FreqDist.map_prob_pos_iff _ _ _).mp h
      rfl
  have hfuse : ∀ {γ γ' : Sigma Γ}, (within sys).fuse γ γ' = some c → c.1 = γ'.1 ∧ γ.1 = γ'.1 :=
    fun {γ γ'} h => by
      simp only [within] at h
      split_ifs at h with hs
      obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, hs⟩
  cases m <;> simp only [zygote, Mode.secondParent] at hc h₂
  · rw [← Option.some.inj hc]
  · rw [(hfuse hc).1, hγ h₁]
  · rw [(hfuse hc).1, hγ h₂]
  · rw [(hfuse hc).1, ← (hfuse hc).2, hγ h₁]
  · rw [(hfuse hc).1, hγ h₁]
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact hγ h₁

/-- Within a species, offspring are those of its own genetic system. -/
theorem isOffspring_within {sys : (s : S) → GeneticSystem (G s) (Γ s)} {m : Mode} {s : S}
    {p q c : G s} :
    (within sys).IsOffspring m ⟨s, p⟩ ⟨s, q⟩ ⟨s, c⟩ ↔ (sys s).IsOffspring m p q c := by
  have hsnd : (m.secondParent ⟨s, p⟩ ⟨s, q⟩ : Sigma G) = ⟨s, m.secondParent p q⟩ := by
    cases m <;> rfl
  have hmate : ∀ p q : G s, (within sys).CanMate ⟨s, p⟩ ⟨s, q⟩ ↔ (sys s).CanMate p q :=
    fun p q => ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
  have hallows : (within sys).Allows m ⟨s, p⟩ ⟨s, q⟩ ↔ (sys s).Allows m p q := by
    simp only [Allows, hmate]
    rfl
  have hprob : ∀ (g : G s) (γ : Sigma Γ), 0 < ((within sys).gametes ⟨s, g⟩).prob γ ↔
      ∃ δ, Sigma.mk s δ = γ ∧ 0 < ((sys s).gametes g).prob δ :=
    fun g γ => FreqDist.map_prob_pos_iff _ _ _
  have hfuse : ∀ γ₁ γ₂ : Γ s, (within sys).fuse ⟨s, γ₁⟩ ⟨s, γ₂⟩ =
      ((sys s).fuse γ₁ γ₂).map (Sigma.mk s) := fun _ _ => dite_eq_left rfl
  have hinj : ∀ o : Option (G s), o.map (Sigma.mk s) = some ⟨s, c⟩ ↔ o = some c := fun o => by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨g, hg, h⟩
      rw [hg, eq_of_heq (Sigma.mk.inj h).2]
    · exact fun h => ⟨c, h, rfl⟩
  have hzygote : ∀ γ₁ γ₂ : Γ s, (within sys).zygote m ⟨s, p⟩ ⟨s, γ₁⟩ ⟨s, γ₂⟩ =
      ((sys s).zygote m p γ₁ γ₂).map (Sigma.mk s) := fun γ₁ γ₂ => by
    cases m <;> simp only [zygote, hfuse] <;> rfl
  unfold IsOffspring
  rw [hallows, hsnd]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨γ₁, γ₂, h₁, h₂, hc⟩
    obtain ⟨δ₁, rfl, hδ₁⟩ := (hprob _ _).mp h₁
    obtain ⟨δ₂, rfl, hδ₂⟩ := (hprob _ _).mp h₂
    exact ⟨δ₁, δ₂, hδ₁, hδ₂, (hinj _).mp ((hzygote _ _).symm.trans hc)⟩
  · rintro ⟨δ₁, δ₂, h₁, h₂, hc⟩
    exact ⟨⟨s, δ₁⟩, ⟨s, δ₂⟩, (hprob _ _).mpr ⟨δ₁, rfl, h₁⟩, (hprob _ _).mpr ⟨δ₂, rfl, h₂⟩,
      (hzygote _ _).trans ((hinj _).mpr hc)⟩

end GeneticSystem

/-! ## Clonal organisms -/

/-- The genetic system of organisms that only reproduce clonally: their gametes carry nothing and
    make no genome. -/
noncomputable def clonalSystem (G₀ : Type*) : GeneticSystem G₀ Unit where
  gametes _ := FreqDist.pure ()
  gameteShare _ := 0
  gameteShare_mem _ := ⟨le_rfl, zero_le_one⟩
  fuse _ _ := none
  develop _ := none
  modes _ := {.clonal}
  CanMate _ _ := False

/-- The offspring of clonal organisms are clones. -/
theorem isOffspring_clonalSystem {G₀ : Type*} {m : Mode} {p q c : G₀} :
    (clonalSystem G₀).IsOffspring m p q c ↔ m = .clonal ∧ c = p := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain rfl : m = .clonal := h.1.1
    exact ⟨rfl, ((clonalSystem G₀).isOffspring_clonal.mp h).2⟩
  · rintro ⟨rfl, rfl⟩
    exact (clonalSystem G₀).isOffspring_clonal.mpr ⟨rfl, rfl⟩

/-! ## Diploids -/

section Diploid

variable {L : Loci}

/-- The genetic system of diploid hermaphrodites that recombine by `R`: a genome makes gametes by
    meiosis, and two gametes make the genome that carries both. Every mode is open to every genome,
    but no genome is haploid. Fewer modes are restrictions of it (`GeneticSystem.restrict`), and
    `GeneticSystem.withSexes` gives it separate sexes. -/
noncomputable def diploidSystem (R : Recombination L) :
    GeneticSystem (DiploidGenotype.MultiLocus L) (Haplotype L) where
  gametes g := g.gametes R
  gameteShare _ := 1 / 2
  gameteShare_mem _ := ⟨by norm_num, by norm_num⟩
  fuse γ₁ γ₂ := some (DiploidGenotype.MultiLocus.ofHaplotypes γ₁ γ₂)
  develop _ := none
  modes _ := {m | m ≠ .arrhenotokous}
  CanMate _ _ := True

/-- Every allele at every locus is a gene of the diploid system. -/
theorem isGene_dosage (R : Recombination L) (s : (l : {x // x ∈ L}) × Allele l.val) :
    (diploidSystem R).IsGene (DiploidGenotype.MultiLocus.dosage s)
      fun h => if h s.1 = s.2 then 1 else 0 where
  segregates g := by
    change ((g.gametes R).expect fun h => if h s.1 = s.2 then 1 else 0) = 1 / 2 * g.dosage s
    rw [DiploidGenotype.MultiLocus.expect_gametes_at, DiploidGenotype.MultiLocus.dosage]
    ring
  fuse h := by
    rw [← Option.some.inj h]
    exact DiploidGenotype.MultiLocus.dosage_ofHaplotypes s _ _
  develop h := by simp [diploidSystem] at h

/-- The share of a diploid in its offspring: `1` in those it produces alone, `1/2` in those it
    bears by outcrossing or sires. -/
theorem diploidSystem_share (R : Recombination L) (g : DiploidGenotype.MultiLocus L) (m : Mode) :
    (diploidSystem R).share m g =
      if m = .outcrossed ∨ m = .sired ∨ m = .arrhenotokous then 1 / 2 else 1 := by
  cases m <;> norm_num [GeneticSystem.share, diploidSystem]

/-- **The cost of sex** for a diploid: a clone carries twice as many copies of the genes of its
    parent as an outcrossed offspring. -/
theorem share_clonal_eq_two_mul (R : Recombination L) (g : DiploidGenotype.MultiLocus L) :
    (diploidSystem R).share .clonal g = 2 * (diploidSystem R).share .outcrossed g := by
  norm_num [diploidSystem_share]

/-- Every offspring of a realized brood is an outcrossed offspring of its two parents, under
    independent assortment (a selfed one when they are the same). -/
theorem Brood.isOffspring {ι κ : Type*} {g : ι → DiploidGenotype.MultiLocus L} (b : Brood g κ)
    (k : κ) :
    (diploidSystem (Recombination.free L)).IsOffspring .outcrossed (g (b.parents k).1)
      (g (b.parents k).2) (b.genome k) :=
  ⟨⟨by simp [diploidSystem], fun _ => ⟨by simp [diploidSystem], trivial⟩, by simp⟩, _, _,
    isGameteOf_iff_gametes_free.mp (b.isGameteOf_fst k),
    isGameteOf_iff_gametes_free.mp (b.isGameteOf_snd k), rfl⟩

/-- Automixis by gamete duplication makes complete homozygotes in one generation. -/
theorem isHomozygous_of_isOffspring_automictic {R : Recombination L}
    {p q c : DiploidGenotype.MultiLocus L} (h : (diploidSystem R).IsOffspring .automictic p q c)
    (l : {x // x ∈ L}) : (c.at l).IsHomozygous := by
  obtain ⟨-, γ, _, -, -, hc⟩ := h
  rw [← Option.some.inj hc, DiploidGenotype.MultiLocus.ofHaplotypes_at]
  exact DiploidGenotype.isHomozygous_mk_self _

/-- A diploid makes no offspring by arrhenotoky. -/
theorem not_isOffspring_arrhenotokous {R : Recombination L} {p q c : DiploidGenotype.MultiLocus L} :
    ¬ (diploidSystem R).IsOffspring .arrhenotokous p q c :=
  fun h => h.1.1 rfl

/-- **Every offspring of a diploid is made of two gametes**: one from each of its parents, or both
    from the parent that reproduces alone. The two gametes of a clone are complementary, and those
    of an automictic offspring are the same one. -/
theorem exists_gametes_of_isOffspring {R : Recombination L} {m : Mode}
    {p q c : DiploidGenotype.MultiLocus L} (h : (diploidSystem R).IsOffspring m p q c) :
    ∃ h₁ h₂ : Haplotype L, IsGameteOf h₁ p ∧ IsGameteOf h₂ (m.secondParent p q) ∧
      c = DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂ := by
  obtain ⟨⟨hm, -⟩, γ₁, γ₂, h₁, h₂, hc⟩ := h
  replace h₁ : IsGameteOf γ₁ p := isGameteOf_of_gametes_pos h₁
  replace h₂ : IsGameteOf γ₂ (m.secondParent p q) := isGameteOf_of_gametes_pos h₂
  cases m
  · induction p using DiploidGenotype.MultiLocus.ind with
    | h k₁ k₂ =>
      exact ⟨k₁, k₂, (isGameteOf_ofHaplotypes_iff _ _ _).mpr fun _ => .inl rfl,
        (isGameteOf_ofHaplotypes_iff _ _ _).mpr fun _ => .inr rfl, (Option.some.inj hc).symm⟩
  · exact ⟨γ₁, γ₁, h₁, h₁, (Option.some.inj hc).symm⟩
  · exact ⟨γ₁, γ₂, h₁, h₂, (Option.some.inj hc).symm⟩
  · exact ⟨γ₁, γ₂, h₁, h₂, (Option.some.inj hc).symm⟩
  · exact ⟨γ₁, γ₂, h₁, h₂, (Option.some.inj hc).symm.trans
      (DiploidGenotype.MultiLocus.ofHaplotypes_comm _ _)⟩
  · exact absurd rfl hm

end Diploid

/-! ### Several species of diploids -/

section DiploidSpecies

variable {S : Type*} [Fintype S] [DecidableEq S] {L : S → Loci}

/-- Species of diploids, each with its own loci `L s`, which recombine by `R s`, and with the modes
    of reproduction that `M s` gives to each of its genomes. When the modes are read from the
    genome, a locus can set the sex of an individual, females that outcross and males that sire. -/
noncomputable def diploidSpecies (R : (s : S) → Recombination (L s))
    (M : (s : S) → DiploidGenotype.MultiLocus (L s) → Set Mode) :
    GeneticSystem (Σ s, DiploidGenotype.MultiLocus (L s)) (Σ s, Haplotype (L s)) :=
  .within fun s => (diploidSystem (R s)).restrict (M s)

/-- The offspring of diploids of a species are of this species, and are made of two gametes: one
    from each of their parents, or both from the parent that reproduces alone. -/
theorem exists_gametes_of_isOffspring_diploidSpecies {R : (s : S) → Recombination (L s)}
    {M : (s : S) → DiploidGenotype.MultiLocus (L s) → Set Mode} {m : Mode} {s : S}
    {p q : DiploidGenotype.MultiLocus (L s)} {c : Σ s, DiploidGenotype.MultiLocus (L s)}
    (h : (diploidSpecies R M).IsOffspring m ⟨s, p⟩ ⟨s, q⟩ c) :
    ∃ h₁ h₂ : Haplotype (L s), IsGameteOf h₁ p ∧ IsGameteOf h₂ (m.secondParent p q) ∧
      c = ⟨s, DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂⟩ := by
  obtain ⟨s', c⟩ := c
  obtain rfl : s' = s := GeneticSystem.species_eq_of_isOffspring_within h
  have hs := (GeneticSystem.isOffspring_within
    (sys := fun s => (diploidSystem (R s)).restrict (M s))).mp h
  obtain ⟨h₁, h₂, hp, hq, hc⟩ :=
    exists_gametes_of_isOffspring (GeneticSystem.isOffspring_of_restrict _ hs)
  exact ⟨h₁, h₂, hp, hq, by rw [hc]⟩

end DiploidSpecies

/-! ## Haplodiploids -/

section Haplodiploid

variable {L : Loci}

/-- The haplodiploid genetic system: females are diploid (`Sum.inl`) and males haploid
    (`Sum.inr`). Females make gametes by meiosis, males by mitosis, passing their whole genome.
    Fertilized eggs become daughters, unfertilized ones sons. Males sire and reproduce in no other
    way. -/
noncomputable def haplodiploidSystem (R : Recombination L) :
    GeneticSystem (DiploidGenotype.MultiLocus L ⊕ Haplotype L) (Haplotype L) where
  gametes
    | .inl g => g.gametes R
    | .inr h => FreqDist.pure h
  gameteShare
    | .inl _ => 1 / 2
    | .inr _ => 1
  gameteShare_mem
    | .inl _ => ⟨by norm_num, by norm_num⟩
    | .inr _ => ⟨zero_le_one, le_rfl⟩
  fuse γ₁ γ₂ := some (.inl (DiploidGenotype.MultiLocus.ofHaplotypes γ₁ γ₂))
  develop γ := some (.inr γ)
  modes
    | .inl _ => {.clonal, .automictic, .outcrossed, .arrhenotokous}
    | .inr _ => {.sired}
  CanMate
    | .inl _, .inr _ => True
    | _, _ => False

/-- A son carries one gamete of his mother. -/
theorem haplodiploid_son_iff {R : Recombination L} {g : DiploidGenotype.MultiLocus L}
    {q c : DiploidGenotype.MultiLocus L ⊕ Haplotype L} :
    (haplodiploidSystem R).IsOffspring .arrhenotokous (.inl g) q c ↔
      ∃ γ, 0 < (g.gametes R).prob γ ∧ c = .inr γ := by
  constructor
  · rintro ⟨-, γ, _, hγ, -, hc⟩
    exact ⟨γ, hγ, (Option.some.inj hc).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨((haplodiploidSystem R).allows_iff_of_mem_solitary (by decide)).mpr
      (by simp [haplodiploidSystem]), γ, γ, hγ, hγ, rfl⟩

/-- A daughter carries one gamete of her mother and the whole genome of her father. -/
theorem haplodiploid_daughter_iff {R : Recombination L} {g : DiploidGenotype.MultiLocus L}
    {h : Haplotype L} {c : DiploidGenotype.MultiLocus L ⊕ Haplotype L} :
    (haplodiploidSystem R).IsOffspring .outcrossed (.inl g) (.inr h) c ↔
      ∃ γ, 0 < (g.gametes R).prob γ ∧
        c = .inl (DiploidGenotype.MultiLocus.ofHaplotypes γ h) := by
  have hpure : ∀ γ : Haplotype L, 0 < (FreqDist.pure h).prob γ ↔ γ = h := fun γ => by
    by_cases hγ : γ = h <;> simp [FreqDist.pure, hγ]
  constructor
  · rintro ⟨-, γ₁, γ₂, h₁, h₂, hc⟩
    obtain rfl := (hpure γ₂).mp h₂
    exact ⟨γ₁, h₁, (Option.some.inj hc).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨by simp [haplodiploidSystem], fun _ => ⟨by simp [haplodiploidSystem], trivial⟩,
      by simp⟩, γ, h, hγ, (hpure h).mpr rfl, rfl⟩

/-- A haploid male has no offspring but those he sires. -/
theorem haplodiploid_male_iff {R : Recombination L} {h : Haplotype L} {m : Mode}
    {q c : DiploidGenotype.MultiLocus L ⊕ Haplotype L}
    (hc : (haplodiploidSystem R).IsOffspring m (.inr h) q c) : m = .sired :=
  hc.1.1

/-- Every allele at every locus is a gene of the haplodiploid system: females carry up to two
    copies of it, males one or none. -/
theorem isGene_haplodiploid (R : Recombination L) (s : (l : {x // x ∈ L}) × Allele l.val) :
    (haplodiploidSystem R).IsGene
      (Sum.elim (DiploidGenotype.MultiLocus.dosage s) fun h => if h s.1 = s.2 then 1 else 0)
      fun h => if h s.1 = s.2 then 1 else 0 where
  segregates
    | .inl g => (isGene_dosage R s).segregates g
    | .inr h => by
      change (FreqDist.pure h).expect _ = 1 * _
      rw [FreqDist.expect_pure, one_mul, Sum.elim_inr]
  fuse h := by
    rw [← Option.some.inj h]
    exact DiploidGenotype.MultiLocus.dosage_ofHaplotypes s _ _
  develop h := by
    rw [← Option.some.inj h, Sum.elim_inr]

/-- A haploid father passes his whole genome to his daughters: his share in them is `1`, twice
    that of their diploid mother. -/
theorem haplodiploidSystem_share_father (R : Recombination L) (h : Haplotype L)
    (g : DiploidGenotype.MultiLocus L) :
    (haplodiploidSystem R).share .sired (.inr h) = 1 ∧
      (haplodiploidSystem R).share .outcrossed (.inl g) = 1 / 2 :=
  ⟨rfl, rfl⟩

end Haplodiploid
