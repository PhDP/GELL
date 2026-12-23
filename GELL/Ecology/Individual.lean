module

public import GELL.Ecology.RealizedLife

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
and a trait vector. Its fitness counts its offspring by the shares of a genetic system
(`Individual.fitness`), a system on the genotypes of all the species: the species with the genome.

One life can be drawn for an individual (`Individual.realize`): it is then alive or dead at every
time, and bears its offspring one by one, at given times (`Individual.Bears`).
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
  x.lifeHistory.survival.alive (x.age t)

/-- The trait vector of the individual at time `t`, at its age then. -/
def traitsAt (t : Time) : D → ℝ :=
  x.lifeHistory.traits (x.age t)

/-- The genotype of the individual: its species and its genome. -/
def genotype : Sigma G := ⟨x.species, x.genome⟩

/-- The genome of an individual that is of species `s`, as a genome of this species. -/
def genomeIn {s : S} (h : x.species = s) : G s := h ▸ x.genome

/-- The genotype of an individual of species `s` is this species with its genome. -/
theorem genotype_eq {s : S} (h : x.species = s) : x.genotype = ⟨s, x.genomeIn h⟩ := by
  subst h
  rfl

/-- The entry of the individual in a census at time `t`: its species, its probability of being alive
    and its trait vector. -/
noncomputable def record (t : Time) : S × ℝ × (D → ℝ) :=
  (x.species, x.aliveProb t, x.traitsAt t)

/-- The fitness of the individual in a population growing at rate `r`, with the genetic system
    `sys`: its expected offspring, each counted by the share of the genes of the individual it is
    expected to carry. -/
noncomputable def fitness {Γ : Type*} [Fintype Γ] (sys : GeneticSystem (Sigma G) Γ) (r : ℝ) : ℝ :=
  x.lifeHistory.fitness (fun m => sys.share m x.genotype) r

/-- Two individuals carry the same species name. -/
def SameName (x y : Individual S G D) : Prop :=
  x.species = y.species

/-- The probability of being alive, spelled out. -/
theorem aliveProb_def (t : Time) :
    x.aliveProb t = if x.birth ≤ t then x.lifeHistory.survival (x.age t) else 0 := by
  simp only [aliveProb, Survival.alive, age, sub_nonneg]

/-- A probability of being alive is never negative... -/
theorem aliveProb_nonneg (t : Time) : 0 ≤ x.aliveProb t :=
  x.lifeHistory.survival.alive_nonneg _

/-- ...and never above `1`. -/
theorem aliveProb_le_one (t : Time) : x.aliveProb t ≤ 1 :=
  x.lifeHistory.survival.alive_le_one _

/-- Fitness is never negative. -/
theorem fitness_nonneg {Γ : Type*} [Fintype Γ] (sys : GeneticSystem (Sigma G) Γ) (r : ℝ) :
    0 ≤ x.fitness sys r :=
  x.lifeHistory.fitness_nonneg (fun m => sys.share_nonneg m x.genotype) r

/-- No individual is alive before its birth. -/
theorem aliveProb_of_lt_birth {t : Time} (ht : t < x.birth) : x.aliveProb t = 0 :=
  x.lifeHistory.survival.alive_of_neg (by simp only [age]; linarith)

/-- An individual that may be alive at time `t` is born by then. -/
theorem birth_le_of_aliveProb_pos {t : Time} (h : 0 < x.aliveProb t) : x.birth ≤ t := by
  by_contra hb
  rw [x.aliveProb_of_lt_birth (not_le.mp hb)] at h
  exact lt_irrefl 0 h

/-- Every individual is alive at birth. -/
@[simp] theorem aliveProb_birth : x.aliveProb x.birth = 1 := by
  simp [aliveProb, age]

/-- After its birth, an individual is ever less likely to be alive. -/
theorem aliveProb_antitoneOn : AntitoneOn x.aliveProb (Set.Ici x.birth) :=
  fun t ht u hu htu =>
    x.lifeHistory.survival.alive_antitoneOn
      (Set.mem_Ici.mpr (by simp only [age]; linarith [Set.mem_Ici.mp ht]))
      (Set.mem_Ici.mpr (by simp only [age]; linarith [Set.mem_Ici.mp hu]))
      (by simp only [age]; linarith)

/-- The probability of being alive is measurable in time. -/
theorem measurable_aliveProb : Measurable x.aliveProb :=
  x.lifeHistory.survival.measurable_alive.comp (measurable_id.sub_const _)

/-! ## One life -/

/-- The individual in the life drawn by `ω`. -/
noncomputable def realize (ω : Chance → Draw) : Individual S G D :=
  { x with lifeHistory := x.lifeHistory.realize ω }

/-- **An individual is alive exactly when its draw is at most its probability of being alive.** -/
theorem aliveProb_realize (ω : Chance → Draw) (t : Time) :
    (x.realize ω).aliveProb t = if (ω .death : ℝ) ≤ x.aliveProb t then 1 else 0 := by
  change (x.lifeHistory.realize ω).survival.alive (x.age t) =
    if (ω .death : ℝ) ≤ x.lifeHistory.survival.alive (x.age t) then 1 else 0
  rcases lt_trichotomy (x.age t) 0 with hx | hx | hx
  · rw [Survival.alive_of_neg _ hx, Survival.alive_of_neg _ hx,
      ite_eq_right (not_le.mpr (ω .death).2.1)]
  · rw [hx, Survival.alive_zero, Survival.alive_zero, ite_eq_left (ω .death).2.2]
  · rw [Survival.alive_of_nonneg _ hx.le, Survival.alive_of_nonneg _ hx.le,
      x.lifeHistory.survival_realize ω hx]

/-- Realizing a realized individual again changes nothing. -/
theorem realize_realize (ω ω' : Chance → Draw) : (x.realize ω).realize ω' = x.realize ω :=
  congrArg (fun l => ({ x with lifeHistory := l } : Individual S G D))
    (x.lifeHistory.realize_realize ω ω')

/-- An individual whose life is drawn is alive or dead at every time. -/
theorem aliveProb_realize_eq_zero_or_one (ω : Chance → Draw) (t : Time) :
    (x.realize ω).aliveProb t = 0 ∨ (x.realize ω).aliveProb t = 1 :=
  x.lifeHistory.alive_realize_eq_zero_or_one ω _

/-- An individual can be alive in a life drawn for it only when it is with a positive
    probability. -/
theorem aliveProb_pos_of_realize {ω : Chance → Draw} {t : Time}
    (h : 0 < (x.realize ω).aliveProb t) : 0 < x.aliveProb t :=
  x.lifeHistory.alive_pos_of_alive_realize ω h

/-- In the life drawn by `ω`, the individual bears offspring `k` of its event `n` of mode `m` at
    time `t`: the event happens at its age then, before its death, and has more than `k`
    offspring. -/
def Bears (ω : Chance → Draw) (m : Mode) (n k : ℕ) (t : Time) : Prop :=
  x.lifeHistory.reproduction.eventAge ω m n = x.age t ∧ k < x.lifeHistory.broodSize ω m n

/-- An individual bears offspring after its own birth. -/
theorem Bears.birth_lt {x : Individual S G D} {ω : Chance → Draw} {m : Mode} {n k : ℕ} {t : Time}
    (h : x.Bears ω m n k t) : x.birth < t := by
  have hpos := x.lifeHistory.reproduction.eventAge_pos ω m n
  rw [h.1] at hpos
  have : (0 : ℝ) < x.age t := by exact_mod_cast hpos
  simp only [age] at this
  linarith

/-- An individual is alive when it bears offspring. -/
theorem Bears.aliveProb_realize {x : Individual S G D} {ω : Chance → Draw} {m : Mode} {n k : ℕ}
    {t : Time} (h : x.Bears ω m n k t) : (x.realize ω).aliveProb t = 1 := by
  have hage : 0 < x.age t := sub_pos.mpr h.birth_lt
  have hu : (ω .death : ℝ) ≤ x.lifeHistory.survival (x.age t) := by
    by_contra hu
    have h0 : x.lifeHistory.broodSize ω m n = 0 :=
      ite_eq_right fun hc => hu (by rw [h.1, EReal.toReal_coe] at hc; exact hc.2)
    exact absurd h.2 (by rw [h0]; exact Nat.not_lt_zero k)
  change (x.lifeHistory.realize ω).survival.alive (x.age t) = 1
  rw [Survival.alive_of_nonneg _ hage.le, x.lifeHistory.survival_realize ω hage, ite_eq_left hu]

/-- An individual can bear offspring only when it is alive with a positive probability. -/
theorem Bears.aliveProb_pos {x : Individual S G D} {ω : Chance → Draw} {m : Mode} {n k : ℕ}
    {t : Time} (h : x.Bears ω m n k t) : 0 < x.aliveProb t :=
  x.aliveProb_pos_of_realize (ω := ω) (by rw [h.aliveProb_realize]; exact one_pos)

/-- The offspring that an individual bears between two times are those that its life history counts
    between its ages then. -/
theorem Bears.mem_births {x : Individual S G D} {ω : Chance → Draw} {m : Mode} {n k : ℕ}
    {t t₁ t₂ : Time} (h : x.Bears ω m n k t) (hm : m ∈ Mode.bearing) (h₁ : t₁ < t)
    (h₂ : t ≤ t₂) : (m, n, k) ∈ x.lifeHistory.births ω (x.age t₁) (x.age t₂) := by
  refine ⟨hm, ?_, ?_, h.2⟩
  · dsimp only
    rw [h.1]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_sub_right h₁ _)
  · dsimp only
    rw [h.1]
    exact EReal.coe_le_coe_iff.mpr (sub_le_sub_right h₂ _)

end Individual
