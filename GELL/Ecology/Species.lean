module

public import GELL.Ecology.Community

@[expose] public section

/-!
# Species

The species of a community are classes of its individuals. Most models name them: each individual
carries the name of its species (`Individual.species`), and the members of a species are the
individuals with its name (`Community.members`). To study speciation, species must instead come
from the individuals, from which of them can produce offspring together.

Interbreeding is not transitive: around a ring species, neighbouring populations interbreed but
the two ends of the ring do not. The species of a community under an interbreeding relation `R` are
therefore the connected components of `R` among its individuals (`Community.Conspecific`): two
individuals are conspecific when a chain of individuals of the community, each able to interbreed
with the next, links them. Names are the special case where `R` is carrying the same name
(`Community.conspecific_sameName_iff`). When individuals only interbreed within named species, the
derived species are finer than the names (`Community.species_eq_of_conspecific`).

Species are taken among the individuals present: at time `t`, only individuals possibly alive then
link others (`Community.ConspecificAt`). Without births, species can only split
(`Community.conspecificAt_of_noBirths`). A ring is two species before its intermediate is born
and one after (`RingSpecies.ring_conspecificAt`, `RingSpecies.ring_not_conspecificAt`), and one
species while its intermediate lives and two once it is dead
(`RingSpecies.ringWithDeath_conspecificAt`, `RingSpecies.ringWithDeath_not_conspecificAt`):
speciation without genetic change, by the death of intermediates.

The biological species concept (Mayr 1942) asks for viable, fertile offspring (`CanInterbreed`):
two fertile individuals, an offspring that the genetic system allows, which prezygotic isolation
prevents, and whose genotype is fertile, which postzygotic isolation prevents
(`not_canInterbreed_of_sterile`). The parents must be fertile too: a sterile hybrid could otherwise
link the two species it comes from, a living mule the horses to the donkeys
(`not_canInterbreed_of_sterile_left`). Fertility is any test on genotypes. When it comes from
development, a genotype is fertile in an environment if the individual it develops into there
leaves offspring (`LifeHistoryProgram.FertileIn`), so that isolation depends on the environment.
Two pure lines with a Dobzhansky–Muller incompatibility between two loci, expressed only where it
is cold, are one species where it is warm and two where it is cold, even while one of their
sterile hybrids lives (`EcologicalSpeciation.lines_conspecific_warm`,
`EcologicalSpeciation.lines_not_conspecific_cold`): extrinsic postzygotic isolation, as in
ecological speciation.

Organisms that reproduce alone produce no offspring together; under interbreeding alone each of
them would be its own species (`Community.conspecific_iff_eq_of_forall_not`). Their species are
held together by descent instead: individuals are also linked when one carries a fertile genotype
that the other produces alone (`ReproductivelyContinuous`), so that the species of clonal
organisms are their clones (`Community.conspecific_iff_genotype_eq_of_clonal`,
`Community.conspecific_clonalSystem_iff`).

## References

* Mayr, E. (1942). *Systematics and the Origin of Species*. Columbia University Press.
-/

variable {S D ι : Type*} {G : S → Type*}

namespace Community

variable (C : Community S G D ι) (R : Individual S G D → Individual S G D → Prop)

/-- Individuals `i` and `j` of community `C` are conspecific under the interbreeding relation `R`
    when a chain of individuals of `C`, each able to interbreed with the next, links them. -/
def Conspecific (i j : ι) : Prop :=
  Relation.EqvGen (fun i j => R (C i) (C j)) i j

/-- The species of `C` under `R`, as a partition of its individuals. -/
def speciesSetoid : Setoid ι :=
  Relation.EqvGen.setoid fun i j => R (C i) (C j)

/-- The species of individual `i` under the interbreeding relation `R`: its class among the
    individuals of the community. -/
def speciesOf (i : ι) : Quotient (C.speciesSetoid R) :=
  Quotient.mk _ i

/-- Two individuals have the same species exactly when they are conspecific. -/
theorem speciesOf_eq_iff {i j : ι} :
    C.speciesOf R i = C.speciesOf R j ↔ C.Conspecific R i j :=
  Quotient.eq

/-- Individuals that can interbreed are conspecific. -/
theorem conspecific_of_rel {i j : ι} (h : R (C i) (C j)) : C.Conspecific R i j :=
  Relation.EqvGen.rel _ _ h

/-- With names, the species are the names. -/
theorem conspecific_sameName_iff {i j : ι} :
    C.Conspecific Individual.SameName i j ↔ (C i).species = (C j).species :=
  Equivalence.eqvGen_iff ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- When individuals interbreed only within named species, the derived species are finer than the
    names. -/
theorem species_eq_of_conspecific {R : Individual S G D → Individual S G D → Prop}
    (hR : ∀ x y, R x y → x.species = y.species) {i j : ι} (h : C.Conspecific R i j) :
    (C i).species = (C j).species :=
  C.conspecific_sameName_iff.mp (Relation.EqvGen.mono (fun _ _ hij => hR _ _ hij) _ _ h)

/-- Individuals `i` and `j` are conspecific at time `t` when a chain of individuals possibly
    alive at `t`, each able to interbreed with the next, links them. -/
def ConspecificAt (t : Time) (i j : ι) : Prop :=
  Relation.EqvGen
    (fun i j => 0 < (C i).aliveProb t ∧ 0 < (C j).aliveProb t ∧ R (C i) (C j)) i j

/-- Conspecific at some time, conspecific. -/
theorem conspecific_of_conspecificAt {t : Time} {i j : ι} (h : C.ConspecificAt R t i j) :
    C.Conspecific R i j :=
  Relation.EqvGen.mono (fun _ _ hij => hij.2.2) _ _ h

/-- Without births, species can only split: if no individual is born between times `t₁` and `t₂`,
    individuals conspecific at `t₂` were conspecific at `t₁`. Deaths can only remove links, so
    species merge only through new individuals or new interbreeding. -/
theorem conspecificAt_of_noBirths {t₁ t₂ : Time} (h₁₂ : t₁ ≤ t₂)
    (hb : ∀ k, ¬ (t₁ < (C k).birth ∧ (C k).birth ≤ t₂)) {i j : ι}
    (h : C.ConspecificAt R t₂ i j) : C.ConspecificAt R t₁ i j := by
  have present : ∀ k, 0 < (C k).aliveProb t₂ → 0 < (C k).aliveProb t₁ := fun k hk => by
    have hb₂ := (C k).birth_le_of_aliveProb_pos hk
    have hb₁ : (C k).birth ≤ t₁ := by
      by_contra hlt
      exact hb k ⟨not_le.mp hlt, hb₂⟩
    exact lt_of_lt_of_le hk
      ((C k).aliveProb_antitoneOn (Set.mem_Ici.mpr hb₁) (Set.mem_Ici.mpr hb₂) h₁₂)
  exact Relation.EqvGen.mono
    (fun k l ⟨hk, hl, hkl⟩ => ⟨present k hk, present l hl, hkl⟩) _ _ h

/-- A relation that links individuals only to themselves links nothing: every individual is its
    own species. -/
theorem eq_of_conspecific {R : Individual S G D → Individual S G D → Prop}
    (hR : ∀ i j, R (C i) (C j) → i = j) {i j : ι} (h : C.Conspecific R i j) : i = j :=
  (Equivalence.eqvGen_iff (r := fun i j : ι => i = j) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩).mp
    (Relation.EqvGen.mono (fun i j hij => hR i j hij) _ _ h)

/-- When, among the individuals possibly alive at time `t`, the relation links individuals only to
    themselves, every individual is its own species at time `t`. -/
theorem eq_of_conspecificAt {R : Individual S G D → Individual S G D → Prop} {t : Time}
    (hR : ∀ i j, 0 < (C i).aliveProb t → 0 < (C j).aliveProb t → R (C i) (C j) → i = j)
    {i j : ι} (h : C.ConspecificAt R t i j) : i = j :=
  (Equivalence.eqvGen_iff (r := fun i j : ι => i = j) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩).mp
    (Relation.EqvGen.mono (fun i j hij => hR i j hij.1 hij.2.1 hij.2.2) _ _ h)

end Community

/-! ## The biological species concept -/

section Interbreeding

variable {Γ : Type*} [Fintype Γ]

/-- Two individuals can interbreed: both are fertile, and the genetic system allows an outcrossed
    offspring of theirs, borne by the first and sired by the second, that is fertile. Fertility is
    any test on genotypes, for instance `dev.FertileIn σ` for development `dev` in the environment
    `σ`. The parents must be fertile too: a sterile hybrid links nobody. -/
def CanInterbreed (sys : GeneticSystem (Sigma G) Γ) (Fertile : Sigma G → Prop)
    (x y : Individual S G D) : Prop :=
  Fertile x.genotype ∧ Fertile y.genotype ∧
    ∃ c, sys.IsOffspring .outcrossed x.genotype y.genotype c ∧ Fertile c

variable {sys : GeneticSystem (Sigma G) Γ} {Fertile : Sigma G → Prop} {x y : Individual S G D}

/-- Postzygotic isolation: when no offspring the genetic system allows is fertile (hybrid
    inviability or sterility), two individuals cannot interbreed. -/
theorem not_canInterbreed_of_sterile
    (h : ∀ c, sys.IsOffspring .outcrossed x.genotype y.genotype c → ¬ Fertile c) :
    ¬ CanInterbreed sys Fertile x y :=
  fun ⟨_, _, c, hc, hf⟩ => h c hc hf

/-- A sterile individual interbreeds with nobody: a mule does not link horses to donkeys. -/
theorem not_canInterbreed_of_sterile_left (h : ¬ Fertile x.genotype) :
    ¬ CanInterbreed sys Fertile x y ∧ ¬ CanInterbreed sys Fertile y x :=
  ⟨fun hxy => h hxy.1, fun hyx => h hyx.2.1⟩

/-! ## Organisms that reproduce alone

Asexual organisms and selfers produce no offspring together. Under the biological species concept
alone, each of their individuals would be its own species, and such "species" would outnumber all
the others in most communities. Their species are instead held together by descent: individuals
are linked when one carries a fertile genotype that the other produces alone, clonally, by
automixis, by selfing or by arrhenotoky. The members of a clone are then one species. With
mutation, lineages are clusters of similar genomes rather than identical ones; any similarity
between genomes can be used as the relation, as in the ring below. -/

variable (sys Fertile) in
/-- Individual `x` can produce the genotype `c` alone: `c` is an offspring that the genetic system
    allows by a mode by which `x` reproduces alone. -/
def CanProduceAlone (x : Individual S G D) (c : Sigma G) : Prop :=
  ∃ m ∈ Mode.solitary, x.lifeHistory.reproduction.events m ≠ 0 ∧
    sys.IsOffspring m x.genotype x.genotype c

variable (sys Fertile) in
/-- Reproductive continuity: two individuals can interbreed, or one of them carries a fertile
    genotype that the other can produce alone, as the members of a clone do. -/
def ReproductivelyContinuous (x y : Individual S G D) : Prop :=
  CanInterbreed sys Fertile x y ∨ (Fertile y.genotype ∧ CanProduceAlone sys x y.genotype) ∨
    (Fertile x.genotype ∧ CanProduceAlone sys y x.genotype)

/-- An individual that reproduces clonally produces its own genotype. -/
theorem canProduceAlone_self (hmode : .clonal ∈ sys.modes x.genotype)
    (hev : x.lifeHistory.reproduction.events .clonal ≠ 0) :
    CanProduceAlone sys x x.genotype :=
  ⟨.clonal, by decide, hev, sys.isOffspring_clonal.mpr ⟨hmode, rfl⟩⟩

namespace Community

variable (C : Community S G D ι)

/-- The members of a clone are one species: individuals of the same fertile genotype that reproduce
    clonally. -/
theorem conspecific_of_genotype_eq {i j : ι} (hf : Fertile (C i).genotype)
    (hmode : .clonal ∈ sys.modes (C i).genotype)
    (hev : (C i).lifeHistory.reproduction.events .clonal ≠ 0)
    (h : (C i).genotype = (C j).genotype) :
    C.Conspecific (ReproductivelyContinuous sys Fertile) i j :=
  C.conspecific_of_rel _ (Or.inr (Or.inl (h ▸ ⟨hf, canProduceAlone_self hmode hev⟩)))

/-- **Under interbreeding alone, organisms that reproduce alone are each their own species.** When
    no two individuals can interbreed, the species of the biological species concept are the
    individuals. -/
theorem conspecific_iff_eq_of_forall_not
    (hno : ∀ i j, ¬ CanInterbreed sys Fertile (C i) (C j)) {i j : ι} :
    C.Conspecific (CanInterbreed sys Fertile) i j ↔ i = j :=
  ⟨C.eq_of_conspecific fun i j hij => absurd hij (hno i j), fun h => h ▸ Relation.EqvGen.refl _⟩

/-- **The species of clonal organisms are their clones.** When no two individuals can interbreed and
    each reproduces clonally and produces no other genotype than its own alone, two fertile
    individuals are of the same species, under reproductive continuity, exactly when they carry the
    same genotype: there are as many species as clones, not as individuals. -/
theorem conspecific_iff_genotype_eq_of_clonal
    (hno : ∀ i j, ¬ CanInterbreed sys Fertile (C i) (C j))
    (hclonal : ∀ i, .clonal ∈ sys.modes (C i).genotype ∧
      (C i).lifeHistory.reproduction.events .clonal ≠ 0)
    (halone : ∀ i c, CanProduceAlone sys (C i) c → c = (C i).genotype) {i j : ι}
    (hf : Fertile (C i).genotype) :
    C.Conspecific (ReproductivelyContinuous sys Fertile) i j ↔
      (C i).genotype = (C j).genotype := by
  refine ⟨fun h => ?_,
    fun h => C.conspecific_of_genotype_eq hf (hclonal i).1 (hclonal i).2 h⟩
  refine (Equivalence.eqvGen_iff (r := fun i j : ι => (C i).genotype = (C j).genotype)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩).mp (Relation.EqvGen.mono (fun i j hij => ?_) _ _ h)
  rcases hij with h1 | h2 | h3
  · exact absurd h1 (hno i j)
  · exact (halone _ _ h2.2).symm
  · exact halone _ _ h3.2

/-- In a community of fertile clonal organisms, the species are the clones. -/
theorem conspecific_clonalSystem_iff
    (hev : ∀ i, (C i).lifeHistory.reproduction.events .clonal ≠ 0) {i j : ι}
    (hf : Fertile (C i).genotype) :
    C.Conspecific (ReproductivelyContinuous (clonalSystem (Sigma G)) Fertile) i j ↔
      (C i).genotype = (C j).genotype := by
  refine C.conspecific_iff_genotype_eq_of_clonal (fun i j ⟨_, _, c, hc, _⟩ => ?_)
    (fun i => ⟨rfl, hev i⟩) (fun i c ⟨m, _, _, hc⟩ => (isOffspring_clonalSystem.mp hc).2) hf
  exact absurd (isOffspring_clonalSystem.mp hc).1 (by decide)

end Community

end Interbreeding

/-! ## A ring species -/

namespace RingSpecies

/-- Individuals whose genomes, integers, differ by at most one can interbreed. -/
def WithinOne (x y : Individual Unit (fun _ => ℤ) D) : Prop :=
  |x.genome - y.genome| ≤ 1

/-- A ring of three individuals with genomes `0`, `1` and `2`: the two ends are born at time `0`,
    the intermediate at time `1`. -/
noncomputable def ring : Community Unit (fun _ => ℤ) D (Fin 3) :=
  { individual := fun i => ⟨(), ((i : ℕ) : ℤ), if i = 1 then 1 else 0, LifeHistory.inert⟩ }

/-- Every individual of the ring is alive from its birth on. -/
theorem ring_aliveProb (i : Fin 3) {t : Time} (ht : (if i = 1 then (1 : ℝ) else 0) ≤ t) :
    ((ring (D := D)) i).aliveProb t = 1 := by
  simp [ring, Individual.aliveProb_def, ht, LifeHistory.inert, LifeHistory.constant,
    Survival.constantHazard]

/-- The ends of the ring cannot interbreed... -/
theorem ring_not_withinOne : ¬ WithinOne ((ring (D := D)) 0) ((ring (D := D)) 2) := by
  simp [WithinOne, ring]

/-- An individual that is not the intermediate is one of the two ends. -/
private theorem eq_zero_or_eq_two : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide

/-- ...but while the intermediate is alive, they are of the same species. -/
theorem ring_conspecificAt : (ring (D := D)).ConspecificAt WithinOne 2 0 2 := by
  have h0 := ring_aliveProb (D := D) 0 (t := 2) (by norm_num)
  have h1 := ring_aliveProb (D := D) 1 (t := 2) (by norm_num)
  have h2 := ring_aliveProb (D := D) 2 (t := 2) (by norm_num)
  refine Relation.EqvGen.trans _ 1 _ (Relation.EqvGen.rel _ _ ⟨?_, ?_, ?_⟩)
    (Relation.EqvGen.rel _ _ ⟨?_, ?_, ?_⟩)
  all_goals first
    | simp only [h0, h1, h2]; norm_num
    | simp [WithinOne, ring]

/-- Before the intermediate is born, the ends are two species. -/
theorem ring_not_conspecificAt : ¬ (ring (D := D)).ConspecificAt WithinOne 0 0 2 := by
  have h1 : ((ring (D := D)) 1).aliveProb 0 = 0 :=
    Individual.aliveProb_of_lt_birth _ (by simp [ring])
  have hne : ∀ i : Fin 3, 0 < ((ring (D := D)) i).aliveProb 0 → i ≠ 1 := fun i hi h => by
    rw [h, h1] at hi
    exact lt_irrefl _ hi
  intro h
  refine absurd ((ring (D := D)).eq_of_conspecificAt (fun i j hi hj hij => ?_) h) (by decide)
  rcases eq_zero_or_eq_two i (hne i hi) with rfl | rfl <;>
    rcases eq_zero_or_eq_two j (hne j hj) with rfl | rfl
  · rfl
  · exact absurd hij ring_not_withinOne
  · exact absurd hij (by simp [WithinOne, ring])
  · rfl

/-- The same ring, all born at time `0`, whose intermediate dies at age `1`. -/
noncomputable def ringWithDeath : Community Unit (fun _ => ℤ) D (Fin 3) :=
  { individual := fun i => ⟨(), ((i : ℕ) : ℤ), 0, if i = 1 then
      LifeHistory.inert.mortalityPulse 1 0 zero_le_one le_rfl zero_le_one else LifeHistory.inert⟩ }

/-- While the intermediate lives, the ends are of the same species... -/
theorem ringWithDeath_conspecificAt :
    (ringWithDeath (D := D)).ConspecificAt WithinOne (1 / 2) 0 2 := by
  have alive : ∀ i : Fin 3, 0 < ((ringWithDeath (D := D)) i).aliveProb (1 / 2) := fun i => by
    fin_cases i <;> norm_num [ringWithDeath, Individual.aliveProb_def, Individual.age,
      LifeHistory.inert, LifeHistory.constant, LifeHistory.mortalityPulse, Survival.pulse,
      Survival.constantHazard]
  refine Relation.EqvGen.trans _ 1 _ (Relation.EqvGen.rel _ _ ⟨alive 0, alive 1, ?_⟩)
    (Relation.EqvGen.rel _ _ ⟨alive 1, alive 2, ?_⟩) <;> simp [WithinOne, ringWithDeath]

/-- ...and once it is dead, they are two species, without any genetic change: speciation by the
    death of intermediates. -/
theorem ringWithDeath_not_conspecificAt :
    ¬ (ringWithDeath (D := D)).ConspecificAt WithinOne 2 0 2 := by
  have h1 : ((ringWithDeath (D := D)) 1).aliveProb 2 = 0 := by
    norm_num [ringWithDeath, Individual.aliveProb_def, Individual.age, LifeHistory.mortalityPulse,
      Survival.pulse]
  have hne : ∀ i : Fin 3, 0 < ((ringWithDeath (D := D)) i).aliveProb 2 → i ≠ 1 := fun i hi h => by
    rw [h, h1] at hi
    exact lt_irrefl _ hi
  intro h
  refine absurd ((ringWithDeath (D := D)).eq_of_conspecificAt (fun i j hi hj hij => ?_) h)
    (by decide)
  rcases eq_zero_or_eq_two i (hne i hi) with rfl | rfl <;>
    rcases eq_zero_or_eq_two j (hne j hj) with rfl | rfl
  · rfl
  · exact absurd hij (by simp [WithinOne, ringWithDeath])
  · exact absurd hij (by simp [WithinOne, ringWithDeath])
  · rfl

end RingSpecies

/-! ## Ecological speciation -/

namespace EcologicalSpeciation

open DiploidGenotype

/-- A life history that breeds once, at age `1`, by outcrossing, with one offspring. -/
noncomputable def breedsOnce : LifeHistory D :=
  LifeHistory.constant 0 le_rfl (Reproduction.semelparous .outcrossed 1 one_pos (PMF.pure 1)
    (summable_clutch_pure 1)) 0

/-- An individual that breeds once leaves offspring. -/
theorem lifetimeOffspring_breedsOnce_pos : 0 < (breedsOnce (D := D)).lifetimeOffspring := by
  refine LifeHistory.lifetimeOffspring_pos_of_fitness_pos _ (share := fun _ => 1) (r := 0) ?_
  rw [breedsOnce, LifeHistory.constant, LifeHistory.fitness_semelparous]
  norm_num [Survival.constantHazard]

/-- An individual that never reproduces leaves no offspring. -/
theorem lifetimeOffspring_inert : (LifeHistory.inert (D := D)).lifetimeOffspring = 0 :=
  Finset.sum_eq_zero fun _ _ => LifeHistory.offspring_eq_zero _ rfl

variable {L : Loci} (a b : (l : {x // x ∈ L}) × Allele l.val)

/-- A Dobzhansky–Muller incompatibility between the alleles `a` and `b` of two loci: the genomes
    that carry both have it. Each allele can be common in its own population; they meet only in
    hybrids. -/
def IsIncompatible (g : MultiLocus L) : Prop :=
  0 < g.dosage a ∧ 0 < g.dosage b

open Classical in
/-- Development in which the incompatibility makes sterile where it is cold: an incompatible
    genome born where the driver is not positive never reproduces. -/
noncomputable def coldSterility : LifeHistoryProgram Unit (fun _ => MultiLocus L) Unit Unit D :=
  fun _ g σ => if IsIncompatible a b g ∧ (σ 0).drivers () ≤ 0 then LifeHistory.inert else breedsOnce

/-- An environment whose driver is `x` at every age, without pools or other individuals. -/
def constantDriver (x : ℝ) : Age → Environment Unit Unit Unit D :=
  fun _ => ⟨fun _ => x, fun _ => 0, 0⟩

/-- Where it is warm, every genome is fertile. -/
theorem fertileIn_warm {x : ℝ} (hx : 0 < x) (g : Σ _ : Unit, MultiLocus L) :
    (coldSterility (D := D) a b).FertileIn (constantDriver x) g := by
  have hdev : coldSterility (D := D) a b g.1 g.2 (constantDriver x) = breedsOnce :=
    ite_eq_right fun h => absurd h.2 (not_le.mpr hx)
  rw [LifeHistoryProgram.FertileIn, hdev]
  exact lifetimeOffspring_breedsOnce_pos

/-- Where it is cold, the fertile genomes are those without the incompatibility. -/
theorem fertileIn_cold_iff {x : ℝ} (hx : x ≤ 0) (g : Σ _ : Unit, MultiLocus L) :
    (coldSterility (D := D) a b).FertileIn (constantDriver x) g ↔ ¬ IsIncompatible a b g.2 := by
  by_cases h : IsIncompatible a b g.2
  · have hdev : coldSterility (D := D) a b g.1 g.2 (constantDriver x) = LifeHistory.inert :=
      ite_eq_left ⟨h, hx⟩
    rw [LifeHistoryProgram.FertileIn, hdev, lifetimeOffspring_inert]
    simp [h]
  · have hdev : coldSterility (D := D) a b g.1 g.2 (constantDriver x) = breedsOnce :=
      ite_eq_right fun hc => h hc.1
    rw [LifeHistoryProgram.FertileIn, hdev]
    exact iff_of_true lifetimeOffspring_breedsOnce_pos h

variable (h₁ h₂ : Haplotype L)

/-- Three individuals: one of the pure line `h₁`, one of the pure line `h₂`, and between them a
    hybrid of the two lines. -/
noncomputable def linesAndHybrid : Community Unit (fun _ => MultiLocus L) D (Fin 3) where
  individual i := ⟨(), ![MultiLocus.ofHaplotypes h₁ h₁, MultiLocus.ofHaplotypes h₁ h₂,
    MultiLocus.ofHaplotypes h₂ h₂] i, 0, breedsOnce⟩

/-- A pure line makes a single kind of gamete. -/
theorem gametes_pure_pos_iff (R : Recombination L) (h γ : Haplotype L) :
    0 < ((MultiLocus.ofHaplotypes h h).gametes R).prob γ ↔ γ = h := by
  have key : ∀ γ, 0 < ((MultiLocus.ofHaplotypes h h).gametes R).prob γ → γ = h := fun γ hγ => by
    have hg := (isGameteOf_ofHaplotypes_iff γ h h).mp (isGameteOf_of_gametes_pos hγ)
    exact funext fun l => (or_self_iff.mp (hg l))
  refine ⟨key γ, ?_⟩
  rintro rfl
  obtain ⟨γ', hγ'⟩ := ((MultiLocus.ofHaplotypes γ γ).gametes R).exists_pos
  rwa [key γ' hγ'] at hγ'

/-- Crosses between two pure lines give their hybrid, and only it. -/
theorem isOffspring_lines_iff (R : Recombination L) (h h' : Haplotype L)
    (c : Σ _ : Unit, MultiLocus L) :
    (diploidSystem R).unnamed.IsOffspring .outcrossed ⟨(), MultiLocus.ofHaplotypes h h⟩
      ⟨(), MultiLocus.ofHaplotypes h' h'⟩ c ↔ c.2 = MultiLocus.ofHaplotypes h h' := by
  rw [GeneticSystem.isOffspring_unnamed]
  constructor
  · rintro ⟨-, γ₁, γ₂, hγ₁, hγ₂, hc⟩
    obtain rfl := (gametes_pure_pos_iff R h γ₁).mp hγ₁
    obtain rfl := (gametes_pure_pos_iff R h' γ₂).mp hγ₂
    exact (Option.some.inj hc).symm
  · intro hc
    exact ⟨⟨by simp [diploidSystem], fun _ => ⟨by simp [diploidSystem], trivial⟩, by simp⟩, h, h',
      (gametes_pure_pos_iff R h h).mpr rfl, (gametes_pure_pos_iff R h' h').mpr rfl,
      congrArg some hc.symm⟩

/-- Where it is warm, the hybrids are fertile and the two pure lines are one species... -/
theorem lines_conspecific_warm (R : Recombination L) {x : ℝ} (hx : 0 < x) :
    (linesAndHybrid (D := D) h₁ h₂).Conspecific (CanInterbreed (diploidSystem R).unnamed
      ((coldSterility (D := D) a b).FertileIn (constantDriver x))) 0 2 :=
  Community.conspecific_of_rel _ _ ⟨fertileIn_warm a b hx _, fertileIn_warm a b hx _,
    ⟨(), MultiLocus.ofHaplotypes h₁ h₂⟩, (isOffspring_lines_iff R h₁ h₂ _).mpr rfl,
      fertileIn_warm a b hx _⟩

/-- ...and where it is cold, two: the line fixed for `a` and the line fixed for `b` have sterile
    hybrids only. A living hybrid does not link them, although it could produce genomes of both
    lines if it were fertile. Isolation, and so species, depend on the environment (extrinsic
    postzygotic isolation, as in ecological speciation). -/
theorem lines_not_conspecific_cold (R : Recombination L) (ha : h₁ a.1 = a.2) (hb : h₂ b.1 = b.2)
    {x : ℝ} (hx : x ≤ 0) :
    ¬ (linesAndHybrid (D := D) h₁ h₂).Conspecific (CanInterbreed (diploidSystem R).unnamed
      ((coldSterility (D := D) a b).FertileIn (constantDriver x))) 0 2 := by
  have hhyb : IsIncompatible a b (MultiLocus.ofHaplotypes h₁ h₂) := by
    refine ⟨?_, ?_⟩
    · rw [MultiLocus.dosage_ofHaplotypes, ite_eq_left ha]
      split_ifs <;> norm_num
    · rw [MultiLocus.dosage_ofHaplotypes, ite_eq_left hb]
      split_ifs <;> norm_num
  -- Individuals that interbreed are fertile, so neither is the hybrid.
  have hne : ∀ i : Fin 3, (coldSterility (D := D) a b).FertileIn (constantDriver x)
      ((linesAndHybrid (D := D) h₁ h₂) i).genotype → i ≠ 1 := fun i hi h => by
    subst h
    exact (fertileIn_cold_iff a b hx _).mp hi hhyb
  have hends : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  intro h
  refine absurd ((linesAndHybrid (D := D) h₁ h₂).eq_of_conspecific (fun i j hij => ?_) h)
    (by decide)
  obtain ⟨hi, hj, c, hc, hf⟩ := hij
  rcases hends i (hne i hi) with rfl | rfl <;> rcases hends j (hne j hj) with rfl | rfl
  · rfl
  · refine absurd hhyb ((fertileIn_cold_iff a b hx c).mp hf |> fun hn => ?_)
    rwa [(isOffspring_lines_iff R h₁ h₂ c).mp hc] at hn
  · refine absurd hhyb ((fertileIn_cold_iff a b hx c).mp hf |> fun hn => ?_)
    rwa [(isOffspring_lines_iff R h₂ h₁ c).mp hc, MultiLocus.ofHaplotypes_comm] at hn
  · rfl

/-- The two lines are themselves fertile where it is cold, when neither carries the allele fixed in
    the other. -/
theorem lines_fertile_cold (ha : h₂ a.1 ≠ a.2) (hb : h₁ b.1 ≠ b.2) {x : ℝ} (hx : x ≤ 0) :
    (coldSterility (D := D) a b).FertileIn (constantDriver x)
        ⟨(), MultiLocus.ofHaplotypes h₁ h₁⟩ ∧
      (coldSterility (D := D) a b).FertileIn (constantDriver x)
        ⟨(), MultiLocus.ofHaplotypes h₂ h₂⟩ := by
  rw [fertileIn_cold_iff a b hx, fertileIn_cold_iff a b hx]
  constructor
  · intro h
    have := h.2
    rw [MultiLocus.dosage_ofHaplotypes, ite_eq_right hb] at this
    norm_num at this
  · intro h
    have := h.1
    rw [MultiLocus.dosage_ofHaplotypes, ite_eq_right ha] at this
    norm_num at this

end EcologicalSpeciation
