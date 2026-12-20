module

public import GELL.Ecology.LifeHistory

@[expose] public section

/-!
# Individuals

An individual is a genotype and a phenotype: its species, its genome, its time of birth, and its
life history, the phenotype it develops over its whole life (`LifeHistory`).

Its species is a value of any type `S`. It can be a name, as in most models; individuals with the
same name are then of the same species (`Individual.SameName`). It can also be nothing (`S = Unit`)
when species are derived from which individuals can produce offspring together
(`GELL.Ecology.Species`). The genome of an individual of species `s` has type `G s`, which can
differ between species; when species are derived, all genomes share one type.

Seen from time `t`, an individual has an age, a probability of being alive (`0` before its birth),
and a trait vector.
-/

/-- An individual: its species, its genome, its time of birth and its life history. -/
structure Individual (S : Type*) (G : S → Type*) (D : Type*) where
  /-- Its species: a name, or anything that decides which individuals are of the same species. -/
  species : S
  /-- Its genome. -/
  genome : G species
  /-- The time at which it is born. -/
  birth : Time
  /-- Its life history: survival, reproduction and traits at every age. -/
  lifeHistory : LifeHistory D

namespace Individual

variable {S D : Type*} {G : S → Type*} (x : Individual S G D)

/-- The age of the individual at time `t`. -/
def age (t : Time) : Age := t - x.birth

/-- The probability that the individual is alive at time `t`: `0` before its birth, its survival
    at its age afterwards. -/
noncomputable def aliveProb (t : Time) : ℝ :=
  if x.birth ≤ t then x.lifeHistory.survival (x.age t) else 0

/-- The trait vector of the individual at time `t`, at its age then. -/
def traitsAt (t : Time) : D → ℝ :=
  x.lifeHistory.traits (x.age t)

/-- The fitness of the individual in a population growing at rate `r`. -/
noncomputable def fitness (r : ℝ) : ℝ :=
  x.lifeHistory.fitness r

/-- Two individuals carry the same species name. -/
def SameName (x y : Individual S G D) : Prop :=
  x.species = y.species

theorem aliveProb_nonneg (t : Time) : 0 ≤ x.aliveProb t := by
  unfold aliveProb
  split_ifs
  · exact x.lifeHistory.survival.nonneg _
  · exact le_rfl

theorem aliveProb_le_one (t : Time) : x.aliveProb t ≤ 1 := by
  unfold aliveProb
  split_ifs
  · exact x.lifeHistory.survival.le_one _
  · exact zero_le_one

theorem aliveProb_of_lt_birth {t : Time} (ht : t < x.birth) : x.aliveProb t = 0 := by
  simp [aliveProb, not_le.mpr ht]

/-- Every individual is alive at birth. -/
@[simp] theorem aliveProb_birth : x.aliveProb x.birth = 1 := by
  simp [aliveProb, age, x.lifeHistory.survival.prob_zero]

/-- After its birth, an individual is ever less likely to be alive. -/
theorem aliveProb_antitoneOn : AntitoneOn x.aliveProb (Set.Ici x.birth) :=
  fun t ht u hu htu => by
    simp only [aliveProb, Set.mem_Ici.mp ht, Set.mem_Ici.mp hu, ↓reduceIte, age]
    exact x.lifeHistory.survival.antitone (by linarith)

end Individual
