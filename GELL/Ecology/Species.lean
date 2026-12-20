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
link others (`Community.ConspecificAt`). A ring is one species while its intermediates live, and
two before they are born or once they are gone (`ring_conspecificAt`, `ring_not_conspecificAt`):
speciation by the loss of intermediates.

The biological species concept (Mayr 1942) asks for viable, fertile offspring
(`CanProduceFertileOffspring`): an offspring that the genetic system allows, which prezygotic
isolation prevents, and whose genome is fertile, which postzygotic isolation prevents
(`not_canProduceFertileOffspring_of_sterile`). Fertility is any test on genomes. When it comes from
development, a genome is fertile in an environment if the individual it develops into there
leaves offspring (`LifeHistoryProgram.FertileIn`), so that isolation depends on the environment.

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

end Community

/-! ## The biological species concept -/

/-- Two individuals, with genomes of type `G₀`, can produce viable, fertile offspring: the genetic
    system allows an outcrossed offspring of their genomes that is fertile. Fertility is any test on
    genomes, for instance `dev.FertileIn σ s` for development `dev` in the environment `σ`. -/
def CanProduceFertileOffspring {G₀ Γ : Type*} (sys : GeneticSystem G₀ Γ) (Fertile : G₀ → Prop)
    (x y : Individual S (fun _ => G₀) D) : Prop :=
  ∃ c, sys.IsOffspring .outcrossed x.genome y.genome c ∧ Fertile c

/-- Postzygotic isolation: when no offspring the genetic system allows is fertile (hybrid
    inviability or sterility), two individuals cannot produce fertile offspring. -/
theorem not_canProduceFertileOffspring_of_sterile {G₀ Γ : Type*} {sys : GeneticSystem G₀ Γ}
    {Fertile : G₀ → Prop} {x y : Individual S (fun _ => G₀) D}
    (h : ∀ c, sys.IsOffspring .outcrossed x.genome y.genome c → ¬ Fertile c) :
    ¬ CanProduceFertileOffspring sys Fertile x y :=
  fun ⟨c, hc, hf⟩ => h c hc hf

/-! ## A ring species -/

section Ring

/-- Individuals whose genomes, integers, differ by at most one can interbreed. -/
def WithinOne (x y : Individual Unit (fun _ => ℤ) D) : Prop :=
  |x.genome - y.genome| ≤ 1

/-- A life history that never dies and never reproduces: enough to tell who is present. -/
noncomputable def ringLifeHistory : LifeHistory D :=
  ⟨Survival.constantHazard 0 le_rfl, Reproduction.sterile, fun _ _ => 0⟩

/-- A ring of three individuals with genomes `0`, `1` and `2`: the two ends are born at time `0`,
    the intermediate at time `1`. -/
noncomputable def ring : Community Unit (fun _ => ℤ) D (Fin 3) :=
  ⟨fun i => ⟨(), ((i : ℕ) : ℤ), if i = 1 then 1 else 0, ringLifeHistory⟩⟩

theorem ring_aliveProb (i : Fin 3) {t : Time} (ht : (if i = 1 then (1 : ℝ) else 0) ≤ t) :
    ((ring (D := D)) i).aliveProb t = 1 := by
  simp [ring, Individual.aliveProb, ht, ringLifeHistory, Survival.constantHazard]

/-- The ends of the ring cannot interbreed... -/
theorem ring_not_withinOne : ¬ WithinOne ((ring (D := D)) 0) ((ring (D := D)) 2) := by
  simp [WithinOne, ring]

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
  have hr : ∀ i j : Fin 3, (0 < ((ring (D := D)) i).aliveProb 0 ∧
      0 < ((ring (D := D)) j).aliveProb 0 ∧ WithinOne ((ring (D := D)) i) ((ring (D := D)) j)) →
      i = j := by
    have h1 : ((ring (D := D)) 1).aliveProb 0 = 0 :=
      Individual.aliveProb_of_lt_birth _ (by simp [ring])
    intro i j ⟨hi, hj, hij⟩
    fin_cases i <;> fin_cases j <;> simp_all [WithinOne, ring]
  intro h
  have := (Equivalence.eqvGen_iff (r := fun i j : Fin 3 => i = j)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩).mp (Relation.EqvGen.mono (fun i j hij => hr i j hij) _ _ h)
  exact absurd this (by decide)

end Ring
