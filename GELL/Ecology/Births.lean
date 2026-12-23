module

public import GELL.Ecology.Parentage
public import GELL.Ecology.Realization

@[expose] public section

/-!
# Births

An ecosystem that generates its own births. Nothing about who lives in it is given but its founders:
the individuals live, breed and die as they develop in the environment that they make, and the
offspring that they bear become individuals, with a genome of their own, that change the
environment in turn. Everything that decides who is born is in the rules (`Genesis`): heredity,
development, mating, the pools, the abiotic drivers and the founders. Chance is in the draws, a few
for each individual (`Chance`), so that a genesis and an outcome of its draws make one ecosystem.

**Names.** An individual is named by its lineage (`Lineage`): a founder, or offspring `k` of event
`n` of mode `m` of the individual that bears it. These are the labels of Ulam and Harris in the
theory of branching processes (Harris 1963; Jagers 1975). Everyone who might be born has a name, so
that the draws can be made beforehand, and only some of them are born.

**From one birth to the next.** Individual `i` is born (`Genesis.newborn`) when its parent has been
born, and event `n` of mode `m` happens, at the age drawn from what the parent develops, before its
death, with more than `k` offspring (`Genesis.offspring`). Three things can still prevent a birth.
* The mode is not open to the parent.
* An outcrossing parent has no mate. The sire is drawn among the individuals alive at conception,
  at an age at which they sire and with which the genetic system lets the mother mate, with a
  probability proportional to her preference (`Genesis.sire`). When mates are rare, broods are
  lost: an Allee effect needs no assumption of its own. Founders that cannot mate with each other
  leave nobody (`Genesis.Born.exists_eq_founder`).
* The gametes, one drawn from each parent, make no genome (`Genesis.zygote`).

The expected events of mode `.outcrossed` belong to the mother and decide when the birth happens.
The events of mode `.sired` in the life history of a male only tell at which ages he can sire: how
many offspring he sires is up to the females that mate with him, so that every outcrossed offspring
has exactly one mother and one father.

**One history.** Responses take time (`Genesis.delay`): development responds to the environment
after a delay and gestation separates conception from birth. Who is alive at a time therefore
depends only on who was alive before (`Genesis.respondsWithDelay_next`), and for each outcome of
the draws there is exactly one history of the living that follows from the founders
(`Genesis.existsUnique_history`). Finitely many individuals are born by any time
(`Genesis.finite_newborn`), because nobody reproduces before an age `maturity`. The number of
individuals has no other limit, and nothing keeps an ecosystem from lasting forever.

**The ecosystem.** Those born, with their lives, the drivers and the pools, are an ecosystem
(`Genesis.ecosystem`) in the sense of `GELL.Ecology.Ecosystem`. Every individual lives the life
drawn from what its genome develops in the environment it meets
(`Genesis.isRealizedDeveloped_ecosystem`), the pools follow the individuals
(`Genesis.followsRule_ecosystem`), and every birth is produced by the individuals under the genetic
system (`Genesis.isProducedBy`). The results of `GELL.Ecology.Parentage` therefore hold: everyone
descends from a founder, offspring are counted by the lives of their parents, and the Price equation
gives the change of any trait from parents to offspring. `GELL.Ecology.Evolution` follows the genes
of a species through these births, `GELL.Ecology.GenomeToPool` builds an ecosystem from the
quantitative genetics of its species, and `GELL.Ecology.Births.Annual` counts the individuals of
ecosystems that are simple enough: which individuals keep their number in bounds
(`GELL.Ecology.Births.Regulation`), and what becomes of those that need a mate
(`GELL.Ecology.Births.Sexes`).

**What was expected and what happened.** `Genesis.lives` has the same individuals with the life
history that each one develops in the environment that it meets: the survival, the events and the
clutches that were expected of it. Its realization by the draws is the generated ecosystem. The
first is what selection acts on; the difference between the two is chance.

**Not covered yet.** A male can sire any number of broods at the same time, so that pairs are not
exclusive. Founders come as newborns (a seed, a larva, an egg), at any time, so that immigrants can
be founders, but an adult cannot arrive.

## References

* Harris, T. E. (1963). *The Theory of Branching Processes*. Springer.
* Jagers, P. (1975). *Branching Processes with Biological Applications*. Wiley.
-/

open Trajectory

/-! ## Names -/

/-- The name of an individual by its lineage: a founder, or offspring `k` of event `n` of mode `m`
    of the individual `p` that bears it. Everyone who might ever be born has a name. -/
inductive Lineage (F : Type*)
  /-- An individual without parents in the ecosystem. -/
  | founder (f : F)
  /-- Offspring `k` of event `n` of mode `m` of `p`. -/
  | offspring (p : Lineage F) (m : Mode) (n k : ℕ)

namespace Lineage

variable {F : Type*}

/-- The number of births that separate an individual from a founder, through the parents that bore
    it. -/
def generation : Lineage F → ℕ
  | .founder _ => 0
  | .offspring p _ _ _ => p.generation + 1

end Lineage

/-! ## Who is alive -/

/-- What can be seen of a living individual: its genotype, its traits, and whether it is at an age
    at which it can sire offspring. -/
structure Present {S : Type*} (G : S → Type*) (D : Type*) where
  /-- Its species and genome. -/
  genotype : Sigma G
  /-- Its traits. -/
  traits : D → ℝ
  /-- It is at an age at which it sires offspring. -/
  sires : Prop

/-- What the census records of a living individual: its species, that it is alive, and its
    traits. -/
def Present.record {S D : Type*} {G : S → Type*} (v : Present G D) : S × ℝ × (D → ℝ) :=
  (v.genotype.1, 1, v.traits)

private theorem filterMap_eq_map {α β : Type*} (s : Multiset α) {f : α → Option β} {h : α → β}
    (hf : ∀ a ∈ s, f a = some (h a)) : s.filterMap f = s.map h := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.filterMap_cons_some f a s (hf a (Multiset.mem_cons_self a s)), Multiset.map_cons,
      ih fun b hb => hf b (Multiset.mem_cons_of_mem hb)]

/-- Who is alive at a given time, by name, with what can be seen of them. -/
abbrev Roster {S : Type*} (G : S → Type*) (D F : Type*) := Lineage F → Option (Present G D)

namespace Roster

variable {S D F : Type*} {G : S → Type*} (y : Roster G D F)

open Classical in
/-- The names of the living. They are finitely many in a generated ecosystem
    (`Genesis.finite_history`); the set is empty by convention when they are not. -/
noncomputable def names : Finset (Lineage F) :=
  if h : {i | y i ≠ none}.Finite then h.toFinset else ∅

variable {y} in
/-- The names on the roster are those of the living. -/
theorem mem_names (h : {i | y i ≠ none}.Finite) {i : Lineage F} : i ∈ y.names ↔ y i ≠ none := by
  rw [names, dite_eq_left h, Set.Finite.mem_toFinset]
  rfl

/-- The census of the living. -/
noncomputable def census : Census S D :=
  y.names.val.filterMap fun i => (y i).map Present.record

open Classical in
/-- The census of the living without individual `i`. -/
noncomputable def others (i : Lineage F) : Census S D :=
  (y.names.erase i).val.filterMap fun j => (y j).map Present.record

variable {y} in
open Classical in
/-- The census of the others lists what it records of each of them. -/
theorem others_eq_map {f : Lineage F → S × ℝ × (D → ℝ)}
    (h : ∀ j ∈ y.names, (y j).map Present.record = some (f j)) (i : Lineage F) :
    y.others i = (y.names.erase i).val.map f :=
  filterMap_eq_map _ fun j hj => h j (Finset.mem_of_mem_erase hj)

end Roster

/-! ## The rules and the beginning -/

/-- What generates an ecosystem: the rules of heredity, development, mating and of the pools, the
    abiotic drivers, and the founders. -/
structure Genesis (S : Type*) (G : S → Type*) (Γ K P D F : Type*) [Fintype Γ] where
  /-- Heredity: the offspring that any genotypes, of any species, can make. -/
  sys : GeneticSystem (Sigma G) Γ
  /-- Development: the life history that a genome develops in the environment it meets. -/
  dev : LifeHistoryProgram S G K P D
  /-- The genotype of each founder. -/
  founder : F → Sigma G
  /-- The time at which each founder is born. -/
  founding : F → Time
  /-- The mean and standard deviation of the drivers among individuals at each time. -/
  drivers : Time → AbioticDistribution K
  /-- The draw of drivers of each individual at each time. -/
  draw : Lineage F → Time → K → ℝ
  /-- The pools that the individuals make over time. -/
  rule : PoolRule S P D
  /-- The time from conception to birth of the outcrossed offspring of a mother. -/
  gestation : Sigma G → ℝ
  /-- The weight of a mate for a mother, given the genotype and the traits of both. -/
  preference : Sigma G × (D → ℝ) → Sigma G × (D → ℝ) → NNReal
  /-- The time that responses take. -/
  delay : ℝ
  /-- Responses take time. -/
  delay_pos : 0 < delay
  /-- Development responds to the environment with this delay. -/
  dev_delay : dev.RespondsWithDelay delay
  /-- The pools depend on the past of the individuals. -/
  rule_causal : rule.IsCausal
  /-- Gestation takes at least this time. -/
  delay_le_gestation : ∀ γ, delay ≤ gestation γ
  /-- An age before which nobody reproduces. -/
  maturity : Age
  /-- Growing up takes time. -/
  maturity_pos : 0 < maturity
  /-- Nobody reproduces before this age. -/
  dev_matures : dev.MaturesAfter maturity
  /-- Finitely many founders are born by any time. -/
  finite_founders : ∀ t, {f | founding f ≤ t}.Finite

/-- An individual at birth: its genotype, the time, and how it came to be. -/
structure Newborn {S : Type*} (G : S → Type*) (F : Type*) where
  /-- Its species and genome. -/
  genotype : Sigma G
  /-- The time of its birth. -/
  birth : Time
  /-- How it came to be. -/
  origin : Birth (Lineage F)

namespace Genesis

variable {S Γ K P D F : Type*} {G : S → Type*} [Fintype Γ]
variable (g : Genesis S G Γ K P D F) (ω : Lineage F → Chance → Draw) (x : Time → Roster G D F)

/-! ## From one birth to the next -/

/-- The environment of individual `i` at time `t` when `x` tells who is alive over time: the drivers
    that it draws, the pools that the individuals make, and the census of the others. -/
noncomputable def environment (i : Lineage F) (t : Time) : Environment S K P D :=
  ⟨(g.drivers t).conditions (g.draw i t), g.rule (fun u => (x u).census) t, (x t).others i⟩

/-- Individual `i`, born as `b`, with the life history that it develops in the environment it
    meets. Its life is what the draws then make of it (`Individual.realize`). -/
noncomputable def individual (i : Lineage F) (b : Newborn G F) : Individual S G D where
  species := b.genotype.1
  genome := b.genotype.2
  birth := b.birth
  lifeHistory := g.dev b.genotype.1 b.genotype.2 fun a => g.environment x i (b.birth + a)

open Classical in
/-- Those who can sire the offspring of `p`, of genotype `γ`, on a roster: anyone but `p` that is
    alive, at an age at which it sires, and that the genetic system lets it mate with. -/
noncomputable def mates (y : Roster G D F) (p : Lineage F) (γ : Sigma G) : Finset (Lineage F) :=
  (y.names.erase p).filter fun q =>
    ∃ v, y q = some v ∧ v.sires ∧ g.sys.Allows .outcrossed γ v.genotype

/-- The weight of `q` as a mate of `p`, born as `b`, at time `t`. -/
noncomputable def mateWeight (p : Lineage F) (b : Newborn G F) (t : Time) (q : Lineage F) : ℝ :=
  (x t q).elim 0 fun v =>
    g.preference (b.genotype, (g.individual x p b).traitsAt t) (v.genotype, v.traits)

/-- The sire of the offspring of outcrossing event `n` of `p`, born as `b`, conceived at time `t`:
    one of its possible mates, drawn with a probability proportional to its weight. All the
    offspring of an event have the same sire. There is none when no one can mate with `p` then. -/
noncomputable def sire (p : Lineage F) (b : Newborn G F) (n : ℕ) (t : Time) :
    Option (Lineage F) :=
  if b.birth < t then pickFrom (g.mates (x t) p b.genotype) (g.mateWeight x p b t) (ω p (.mate n))
  else none

open Classical in
/-- How offspring `k` of event `n` of mode `m` of `p`, born as `b`, comes to be when it is born at
    time `T`, with the genotype that gives its second gamete: that of `p` again when it reproduces
    alone, that of the sire when it outcrosses. -/
noncomputable def conception (p : Lineage F) (b : Newborn G F) (m : Mode) (n k : ℕ) (T : Time) :
    Option (Birth (Lineage F) × Sigma G) :=
  if hm : m ∈ Mode.solitary then
    if m ∈ g.sys.modes b.genotype then some (.alone ⟨m, hm⟩ p n k, b.genotype) else none
  else if m = .outcrossed then
    (g.sire ω x p b n (T - g.gestation b.genotype)).bind fun q =>
      (x (T - g.gestation b.genotype) q).map fun v =>
        (.outcrossed p q (T - g.gestation b.genotype) n k, v.genotype)
  else none

/-- The genotype of offspring `i`, by mode `m`, of parents of genotypes `γ₁` and `γ₂`: the one that
    a gamete drawn from each makes, if they make one. -/
noncomputable def zygote (i : Lineage F) (m : Mode) (γ₁ γ₂ : Sigma G) : Option (Sigma G) :=
  g.sys.zygote m γ₁ ((g.sys.gametes γ₁).draw (ω i .egg)) ((g.sys.gametes γ₂).draw (ω i .sperm))

/-- The time of event `n` of mode `m` of `p`, born as `b`. -/
noncomputable def eventTime (p : Lineage F) (b : Newborn G F) (m : Mode) (n : ℕ) : Time :=
  b.birth + ((g.individual x p b).lifeHistory.reproduction.eventAge (ω p) m n).toReal

/-- Offspring `k` of event `n` of mode `m` of `p`, born as `b`, if there is one: the event happens
    while `p` is alive, with more than `k` offspring, `p` has a mate if it needs one, and the
    gametes make a genotype. -/
noncomputable def offspring (p : Lineage F) (b : Newborn G F) (m : Mode) (n k : ℕ) :
    Option (Newborn G F) :=
  if k < (g.individual x p b).lifeHistory.broodSize (ω p) m n then
    (g.conception ω x p b m n k (g.eventTime ω x p b m n)).bind fun c =>
      (g.zygote ω (.offspring p m n k) m b.genotype c.2).map fun γ =>
        ⟨γ, g.eventTime ω x p b m n, c.1⟩
  else none

/-- **Births, generated.** The individual named `i` as it is born, when `x` tells who is alive over
    time, or `none` when it is never born: a founder is given, and the others are offspring of the
    individual that bears them, if that one is ever born. -/
noncomputable def newborn : Lineage F → Option (Newborn G F)
  | .founder f => some ⟨g.founder f, g.founding f, .founder⟩
  | .offspring p m n k => (newborn p).bind fun b => g.offspring ω x p b m n k

open Classical in
/-- Who is alive at time `t`, and what can be seen of them, when `x` tells who is alive over time:
    those born by then whose life, drawn by `ω`, is not over. -/
noncomputable def next (t : Time) : Roster G D F := fun i =>
  (g.newborn ω x i).bind fun b =>
    if 0 < ((g.individual x i b).realize (ω i)).aliveProb t then
      some ⟨b.genotype, (g.individual x i b).traitsAt t,
        (g.individual x i b).lifeHistory.reproduction.BreedsAt .sired (t - b.birth)⟩
    else none

/-! ### What a birth says -/

variable {g ω x}

/-- What makes offspring `k` of event `n` of mode `m`. -/
theorem offspring_eq_some_iff {p : Lineage F} {b c : Newborn G F} {m : Mode} {n k : ℕ} :
    g.offspring ω x p b m n k = some c ↔
      k < (g.individual x p b).lifeHistory.broodSize (ω p) m n ∧
        c.birth = g.eventTime ω x p b m n ∧
          ∃ γ, g.conception ω x p b m n k c.birth = some (c.origin, γ) ∧
            g.zygote ω (.offspring p m n k) m b.genotype γ = some c.genotype := by
  obtain ⟨γc, T, o⟩ := c
  unfold offspring
  split_ifs with hk
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, hk, true_and]
    constructor
    · rintro ⟨o', γ, hc, γ', hz, he⟩
      cases he
      exact ⟨rfl, γ, hc, hz⟩
    · rintro ⟨rfl, γ, hc, hz⟩
      exact ⟨o, γ, hc, γc, hz, rfl⟩
  · simp [hk]

/-- The two ways in which an offspring comes to be: its parent reproduces alone, by a mode that is
    open to it, or has a sire. -/
theorem conception_eq_some_iff {p : Lineage F} {b : Newborn G F} {m : Mode} {n k : ℕ} {T : Time}
    {o : Birth (Lineage F)} {γ : Sigma G} :
    g.conception ω x p b m n k T = some (o, γ) ↔
      (∃ hm : m ∈ Mode.solitary, m ∈ g.sys.modes b.genotype ∧ o = .alone ⟨m, hm⟩ p n k ∧
        γ = b.genotype) ∨
      (m = .outcrossed ∧ ∃ q v, g.sire ω x p b n (T - g.gestation b.genotype) = some q ∧
        x (T - g.gestation b.genotype) q = some v ∧
          o = .outcrossed p q (T - g.gestation b.genotype) n k ∧ γ = v.genotype) := by
  unfold conception
  split_ifs with hm hopen ho
  · have hne : m ≠ .outcrossed := (Mode.mem_solitary.mp hm).1
    simp only [Option.some_inj, Prod.mk.injEq, hm, hopen, hne, exists_true_left, true_and,
      false_and, or_false, eq_comm]
  · have hne : m ≠ .outcrossed := (Mode.mem_solitary.mp hm).1
    simp [hm, hopen, hne]
  · subst ho
    constructor
    · intro h
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact Or.inr ⟨rfl, q, v, hq, hv, rfl, rfl⟩
    · rintro (⟨hm', -⟩ | ⟨-, q, v, hq, hv, rfl, rfl⟩)
      · exact absurd hm' hm
      · exact Option.bind_eq_some_iff.mpr ⟨q, hq, Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩⟩
  · simp [hm, ho]

/-- A sire is not the mother; it is alive at conception, at an age at which it sires, and the two
    can mate. -/
theorem of_sire_eq_some {p q : Lineage F} {b : Newborn G F} {n : ℕ} {t : Time}
    (h : g.sire ω x p b n t = some q) : b.birth < t ∧ q ≠ p ∧
      ∃ v, x t q = some v ∧ v.sires ∧ g.sys.Allows .outcrossed b.genotype v.genotype := by
  classical
  unfold sire at h
  split_ifs at h with hb
  obtain ⟨hq, -⟩ := mem_and_pos_of_pickFrom h
  obtain ⟨hq, hv⟩ := Finset.mem_filter.mp hq
  exact ⟨hb, Finset.ne_of_mem_erase hq, hv⟩

/-- An offspring is recorded as the one it is, and its parents can have it by its mode. -/
theorem of_offspring_eq_some {p : Lineage F} {b c : Newborn G F} {m : Mode} {n k : ℕ}
    (h : g.offspring ω x p b m n k = some c) :
    c.origin.slot = some (p, m, n, k) ∧ m ∈ Mode.bearing := by
  obtain ⟨-, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp h
  rcases conception_eq_some_iff.mp hγ with ⟨hm, -, ho, -⟩ | ⟨rfl, q, v, -, -, ho, -⟩
  · rw [ho]
    exact ⟨rfl, Mode.solitary_subset_bearing hm⟩
  · rw [ho]
    exact ⟨rfl, by decide⟩

/-- An offspring is borne by its parent, at the time of its birth. -/
theorem bears_of_offspring {p : Lineage F} {b c : Newborn G F} {m : Mode} {n k : ℕ}
    (h : g.offspring ω x p b m n k = some c) : (g.individual x p b).Bears (ω p) m n k c.birth := by
  obtain ⟨hk, hc, -⟩ := offspring_eq_some_iff.mp h
  refine ⟨?_, hk⟩
  have htop := LifeHistory.eventAge_ne_top_of_lt_broodSize _ _ hk
  rw [hc, eventTime, Individual.age, show (g.individual x p b).birth = b.birth from rfl,
    add_sub_cancel_left, Reproduction.coe_toReal_eventAge _ _ htop]

/-- An offspring is born after the parent that bears it, by at least the age at maturity. -/
theorem add_maturity_lt_birth {p : Lineage F} {b c : Newborn G F} {m : Mode} {n k : ℕ}
    (h : g.offspring ω x p b m n k = some c) : b.birth + g.maturity < c.birth := by
  have hev := (bears_of_offspring h).1
  have := Reproduction.lt_eventAge_of_events_eq_zero _ (ω p)
    (g.dev_matures b.genotype.1 b.genotype.2 (fun a => g.environment x p (b.birth + a)) m) n
  rw [show (g.dev b.genotype.1 b.genotype.2 fun a => g.environment x p (b.birth + a)).reproduction =
    (g.individual x p b).lifeHistory.reproduction from rfl, hev, EReal.coe_lt_coe_iff,
    Individual.age, show (g.individual x p b).birth = b.birth from rfl] at this
  linarith

/-- An offspring is born after the parent that bears it. -/
theorem birth_lt_birth {p : Lineage F} {b c : Newborn G F} {m : Mode} {n k : ℕ}
    (h : g.offspring ω x p b m n k = some c) : b.birth < c.birth := by
  linarith [add_maturity_lt_birth h, g.maturity_pos]

/-! ## The past determines who is born -/

section Delay

variable {y : Time → Roster G D F} {t : Time}

/-- Two pasts that agree up to the delay before `t` make the same life of an individual up to
    `t`. -/
private theorem life_congr (hxy : ∀ s ≤ t - g.delay, x s = y s) (i : Lineage F) (b : Newborn G F)
    {T : Time} (hT : T ≤ t) :
    (g.individual x i b).lifeHistory.survival (T - b.birth) =
        (g.individual y i b).lifeHistory.survival (T - b.birth) ∧
      (g.individual x i b).lifeHistory.traits (T - b.birth) =
        (g.individual y i b).lifeHistory.traits (T - b.birth) ∧
      ∀ m, (g.individual x i b).lifeHistory.reproduction.clutch m (T - b.birth) =
          (g.individual y i b).lifeHistory.reproduction.clutch m (T - b.birth) ∧
        ((g.individual x i b).lifeHistory.reproduction.events m).restrict (Set.Iic (T - b.birth)) =
          ((g.individual y i b).lifeHistory.reproduction.events m).restrict
            (Set.Iic (T - b.birth)) := by
  refine g.dev_delay _ _ _ _ _ fun a ha => ?_
  have h : b.birth + a ≤ t - g.delay := by linarith
  have hrule : g.rule (fun u => (x u).census) (b.birth + a) =
      g.rule (fun u => (y u).census) (b.birth + a) :=
    g.rule_causal _ _ _ fun s hs => by rw [hxy s (hs.trans h)]
  simp only [environment, hrule, hxy _ h]

private theorem conception_congr (hxy : ∀ s ≤ t - g.delay, x s = y s) (p : Lineage F)
    (b : Newborn G F) (m : Mode) (n k : ℕ) {T : Time} (hT : T ≤ t) :
    g.conception ω x p b m n k T = g.conception ω y p b m n k T := by
  have hc : T - g.gestation b.genotype ≤ t - g.delay := by
    linarith [g.delay_le_gestation b.genotype]
  have hx := hxy _ hc
  have hz : (g.individual x p b).traitsAt (T - g.gestation b.genotype) =
      (g.individual y p b).traitsAt (T - g.gestation b.genotype) :=
    (life_congr hxy p b (by linarith [g.delay_pos])).2.1
  have hs : g.sire ω x p b n (T - g.gestation b.genotype) =
      g.sire ω y p b n (T - g.gestation b.genotype) := by
    have hw : g.mateWeight x p b (T - g.gestation b.genotype) =
        g.mateWeight y p b (T - g.gestation b.genotype) := by
      funext q
      rw [mateWeight, mateWeight, hx, hz]
    rw [sire, sire, hx, hw]
  simp only [conception, hs, hx]

private theorem offspring_congr (hxy : ∀ s ≤ t - g.delay, x s = y s) {p : Lineage F}
    {b c : Newborn G F} {m : Mode} {n k : ℕ} (h : g.offspring ω x p b m n k = some c)
    (hc : c.birth ≤ t) : g.offspring ω y p b m n k = some c := by
  have hb := bears_of_offspring h
  obtain ⟨hk, -, γ, hγ, hz⟩ := offspring_eq_some_iff.mp h
  obtain ⟨hs, -, hR⟩ := life_congr hxy p b hc
  obtain ⟨he, hbrood⟩ := LifeHistory.broodSize_congr (ω p) hs (hR m).1 (hR m).2 hb.1
  refine offspring_eq_some_iff.mpr ⟨hbrood ▸ hk, ?_, γ, ?_, hz⟩
  · rw [eventTime, he, EReal.toReal_coe]
    ring
  · rw [← conception_congr hxy p b m n k hc, hγ]

private theorem newborn_congr (hxy : ∀ s ≤ t - g.delay, x s = y s) {i : Lineage F}
    {b : Newborn G F} (h : g.newborn ω x i = some b) (hb : b.birth ≤ t) :
    g.newborn ω y i = some b := by
  induction i generalizing b with
  | founder f => exact h
  | offspring p m n k ih =>
    obtain ⟨b', hp, hc⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr
      ⟨b', ih hp ((birth_lt_birth hc).le.trans hb), offspring_congr hxy hc hb⟩

/-- Someone alive has been born, and is not dead yet. -/
theorem next_eq_some_iff {i : Lineage F} {v : Present G D} :
    g.next ω x t i = some v ↔ ∃ b, g.newborn ω x i = some b ∧
      0 < ((g.individual x i b).realize (ω i)).aliveProb t ∧
        v = ⟨b.genotype, (g.individual x i b).traitsAt t,
          (g.individual x i b).lifeHistory.reproduction.BreedsAt .sired (t - b.birth)⟩ := by
  unfold next
  rw [Option.bind_eq_some_iff]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  split_ifs with h
  · simp only [h, true_and, Option.some_inj, eq_comm]
  · simp [h]

private theorem next_congr (hxy : ∀ s ≤ t - g.delay, x s = y s) {i : Lineage F} {v : Present G D}
    (h : g.next ω x t i = some v) : g.next ω y t i = some v := by
  obtain ⟨b, hb, halive, rfl⟩ := next_eq_some_iff.mp h
  have hbt : b.birth ≤ t := Individual.birth_le_of_aliveProb_pos _ halive
  obtain ⟨hs, hz, hR⟩ := life_congr hxy i b le_rfl
  refine next_eq_some_iff.mpr ⟨b, newborn_congr hxy hb hbt, ?_, ?_⟩
  · have hl : (g.individual x i b).aliveProb t = (g.individual y i b).aliveProb t :=
      Survival.alive_congr hs
    rwa [Individual.aliveProb_realize, ← hl, ← Individual.aliveProb_realize]
  · have h₁ : (g.individual x i b).traitsAt t = (g.individual y i b).traitsAt t := hz
    have h₂ := propext (Reproduction.breedsAt_congr (hR .sired).2)
    rw [h₁, h₂]

variable (g ω) in
/-- **Who is alive at a time depends on who was alive before.** The past, up to the time that
    responses take, decides who has been born, with which genotype, who has died, and which traits
    the living have. -/
theorem respondsWithDelay_next : RespondsWithDelay (g.next ω) g.delay := by
  intro x y t hxy
  funext i
  rcases hx : g.next ω x t i with _ | v
  · rcases hy : g.next ω y t i with _ | v
    · rfl
    · rw [next_congr (fun s hs => (hxy s hs).symm) hy] at hx
      cases hx
  · exact (next_congr hxy hx).symm

end Delay

/-! ## The beginning and the numbers -/

variable (g) in
/-- There is a time before which nobody is born. -/
theorem exists_beginning : ∃ t₀ : Time, ∀ f, t₀ < g.founding f := by
  by_cases hF : Nonempty F
  · obtain ⟨f₀⟩ := hF
    obtain ⟨f₁, h₁, hmin⟩ := (g.finite_founders (g.founding f₀)).exists_minimalFor g.founding _
      ⟨f₀, le_refl (g.founding f₀)⟩
    refine ⟨g.founding f₁ - 1, fun f => ?_⟩
    rcases le_total (g.founding f₁) (g.founding f) with h | h
    · linarith
    · linarith [hmin (h.trans h₁) h]
  · exact ⟨0, fun f => (hF ⟨f⟩).elim⟩

/-- Generations take time: an individual that is `n` births away from a founder is born after `n`
    times the age at maturity. -/
theorem add_generation_mul_lt_birth {t₀ : Time} (h₀ : ∀ f, t₀ < g.founding f) {i : Lineage F}
    {b : Newborn G F} (h : g.newborn ω x i = some b) :
    t₀ + i.generation * g.maturity < b.birth := by
  induction i generalizing b with
  | founder f =>
    obtain rfl := Option.some.inj h
    simpa [Lineage.generation] using h₀ f
  | offspring p m n k ih =>
    obtain ⟨b', hp, hc⟩ := Option.bind_eq_some_iff.mp h
    have h₁ := ih hp
    have h₂ := add_maturity_lt_birth hc
    simp only [Lineage.generation, Nat.cast_add, Nat.cast_one]
    linarith

/-- Finitely many individuals of the first `N` generations are born by any time. -/
private theorem finite_newborn_of_generation (t : Time) (N : ℕ) :
    {i : Lineage F | i.generation ≤ N ∧
      ∃ b, g.newborn ω x i = some b ∧ b.birth ≤ t}.Finite := by
  induction N with
  | zero =>
    refine ((g.finite_founders t).image Lineage.founder).subset ?_
    rintro (f | ⟨p, m, n, k⟩) ⟨hi, b, hb, hbt⟩
    · obtain rfl := Option.some.inj hb
      exact ⟨f, hbt, rfl⟩
    · simp [Lineage.generation] at hi
  | succ N ih =>
    -- Founders, and the offspring of the individuals of the first generations.
    have hoff : ∀ p, {i : Lineage F | ∃ m n k, i = .offspring p m n k ∧
        ∃ b, g.newborn ω x i = some b ∧ b.birth ≤ t}.Finite := fun p => by
      rcases hp : g.newborn ω x p with _ | b'
      · refine Set.finite_empty.subset ?_
        rintro _ ⟨m, n, k, rfl, b, hb, -⟩
        simp only [newborn, hp, Option.bind_none] at hb
        cases hb
      · refine (((g.individual x p b').lifeHistory.finite_births (ω p) 0 (t - b'.birth)).image
          fun s => Lineage.offspring p s.1 s.2.1 s.2.2).subset ?_
        rintro _ ⟨m, n, k, rfl, b, hb, hbt⟩
        simp only [newborn, hp, Option.bind_some] at hb
        have hbears := bears_of_offspring hb
        refine ⟨(m, n, k), ⟨(of_offspring_eq_some hb).2, Reproduction.eventAge_pos _ _ _ _, ?_,
          hbears.2⟩, rfl⟩
        dsimp only
        rw [hbears.1]
        exact EReal.coe_le_coe_iff.mpr (sub_le_sub_right hbt _)
    refine ((g.finite_founders t).image Lineage.founder |>.union
      (ih.biUnion fun p _ => hoff p)).subset ?_
    rintro (f | ⟨p, m, n, k⟩) ⟨hi, b, hb, hbt⟩
    · obtain rfl := Option.some.inj hb
      exact Or.inl ⟨f, hbt, rfl⟩
    · refine Or.inr (Set.mem_biUnion (x := p) ?_ ⟨m, n, k, rfl, b, hb, hbt⟩)
      obtain ⟨b', hp, hc⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨by simpa [Lineage.generation] using hi, b', hp, (birth_lt_birth hc).le.trans hbt⟩

variable (g ω x) in
/-- **Finitely many individuals are born by any time.** Generations take time, and each individual
    bears finitely many offspring by any age. -/
theorem finite_newborn (t : Time) :
    {i : Lineage F | ∃ b, g.newborn ω x i = some b ∧ b.birth ≤ t}.Finite := by
  obtain ⟨t₀, h₀⟩ := g.exists_beginning
  obtain ⟨N, hN⟩ := exists_nat_ge ((t - t₀) / g.maturity)
  refine (finite_newborn_of_generation t N).subset fun i ⟨b, hb, hbt⟩ => ⟨?_, b, hb, hbt⟩
  have h₁ := add_generation_mul_lt_birth h₀ hb
  have h₂ := (div_le_iff₀ g.maturity_pos).mp hN
  have : (i.generation : ℝ) * g.maturity ≤ N * g.maturity := by linarith
  exact_mod_cast le_of_mul_le_mul_right this g.maturity_pos

/-! ## One history -/

/-- Nobody is alive before the beginning. -/
theorem next_eq_none {t₀ : Time} (h₀ : ∀ f, t₀ < g.founding f) {t : Time} (ht : t ≤ t₀)
    (i : Lineage F) : g.next ω x t i = none := by
  rcases h : g.next ω x t i with _ | v
  · rfl
  · obtain ⟨b, hb, halive, -⟩ := next_eq_some_iff.mp h
    have h₁ := add_generation_mul_lt_birth h₀ hb
    have h₂ : b.birth ≤ t := Individual.birth_le_of_aliveProb_pos _ halive
    have h₃ : 0 ≤ i.generation * g.maturity := by positivity [g.maturity_pos]
    linarith

variable (g ω) in
/-- **An ecosystem generates its births, in exactly one way.** For each outcome of the draws, there
    is exactly one history of who is alive, with which genotype and traits, that follows from the
    founders: at every time, the living are the founders and the offspring that the individuals
    have borne in the environment that they make, and that have not died. -/
theorem existsUnique_history : ∃! x : Time → Roster G D F, g.next ω x = x := by
  obtain ⟨t₀, h₀⟩ := g.exists_beginning
  have hiff : ∀ x : Time → Roster G D F, g.next ω x = x ↔
      (∀ s ≤ t₀, x s = fun _ => none) ∧ ∀ s, t₀ < s → x s = g.next ω x s := fun x => by
    constructor
    · intro hx
      exact ⟨fun s hs => by rw [← hx]; exact funext fun i => next_eq_none h₀ hs i,
        fun s _ => (congrFun hx s).symm⟩
    · rintro ⟨h₁, h₂⟩
      funext s
      rcases le_or_gt s t₀ with hs | hs
      · rw [h₁ s hs]
        exact funext fun i => next_eq_none h₀ hs i
      · exact (h₂ s hs).symm
  simp only [hiff]
  exact existsUnique_of_respondsWithDelay g.delay_pos (g.respondsWithDelay_next ω)
    (fun _ _ => none) t₀

variable (g ω)

/-- Who is alive at each time, in the outcome `ω` of the draws. -/
noncomputable def history : Time → Roster G D F :=
  (g.existsUnique_history ω).choose

/-- The living at each time are those that the past makes. -/
theorem next_history : g.next ω (g.history ω) = g.history ω :=
  (g.existsUnique_history ω).choose_spec.1

variable {g ω} in
/-- No other history follows from the founders. -/
theorem eq_history (hx : g.next ω x = x) : x = g.history ω :=
  (g.existsUnique_history ω).choose_spec.2 x hx

variable {g ω} in
/-- Who is alive at a time in the history: the individuals born by then whose life is not over. -/
theorem history_eq_some_iff {t : Time} {i : Lineage F} {v : Present G D} :
    g.history ω t i = some v ↔ ∃ b, g.newborn ω (g.history ω) i = some b ∧
      0 < ((g.individual (g.history ω) i b).realize (ω i)).aliveProb t ∧
        v = ⟨b.genotype, (g.individual (g.history ω) i b).traitsAt t,
          (g.individual (g.history ω) i b).lifeHistory.reproduction.BreedsAt .sired
            (t - b.birth)⟩ := by
  conv_lhs => rw [← g.next_history ω]
  exact next_eq_some_iff

/-- Finitely many individuals are alive at any time. -/
theorem finite_history (t : Time) : {i | g.history ω t i ≠ none}.Finite := by
  refine (g.finite_newborn ω (g.history ω) t).subset fun i hi => ?_
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨b, hb, halive, -⟩ := history_eq_some_iff.mp hv
  exact ⟨b, hb, Individual.birth_le_of_aliveProb_pos _ halive⟩

/-! ## The generated ecosystem -/

/-- The individuals that are born, at any time, in the outcome `ω` of the draws. -/
def Born : Type _ :=
  {i : Lineage F // (g.newborn ω (g.history ω) i).isSome}

variable {g ω}

namespace Born

/-- The name of an individual that is born. -/
def name (i : g.Born ω) : Lineage F := i.1

/-- An individual as it is born. -/
noncomputable def newborn (i : g.Born ω) : Newborn G F :=
  (g.newborn ω (g.history ω) i.1).get i.2

/-- What an individual is at birth. -/
theorem newborn_eq (i : g.Born ω) :
    g.newborn ω (g.history ω) i.name = some i.newborn :=
  (Option.some_get i.2).symm

/-- An individual is born once, as one newborn. -/
theorem newborn_eq_of (i : g.Born ω) {b : Newborn G F}
    (h : g.newborn ω (g.history ω) i.name = some b) : i.newborn = b :=
  Option.some.inj (i.newborn_eq.symm.trans h)

/-- Different individuals have different names. -/
theorem name_injective : Function.Injective (name : g.Born ω → Lineage F) :=
  Subtype.val_injective

/-- The individual named `i`, born as `b`. -/
def mk {i : Lineage F} {b : Newborn G F} (h : g.newborn ω (g.history ω) i = some b) : g.Born ω :=
  ⟨i, by rw [h]; rfl⟩

/-- The individual named `i` has the name `i`. -/
@[simp] theorem name_mk {i : Lineage F} {b : Newborn G F}
    (h : g.newborn ω (g.history ω) i = some b) : (mk h).name = i := rfl

/-- The individual born as `b` was born as `b`. -/
@[simp] theorem newborn_mk {i : Lineage F} {b : Newborn G F}
    (h : g.newborn ω (g.history ω) i = some b) : (mk h).newborn = b :=
  (mk h).newborn_eq_of h

end Born

variable (g ω)

/-- The individuals born, with the life histories that they develop in the environment they meet:
    what was expected of each life. The draws then decide what happens (`Genesis.ecosystem`). -/
noncomputable def lives : Community S G D (g.Born ω) where
  individual i := g.individual (g.history ω) i.name i.newborn
  finite_born t := by
    refine Set.Finite.of_finite_image ((g.finite_newborn ω (g.history ω) t).subset ?_)
      Born.name_injective.injOn
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.newborn, i.newborn_eq, hi⟩

/-- **The generated ecosystem**: the individuals born to the founders and their descendants, with
    the lives that the draws give them, the drivers, and the pools that they make. -/
noncomputable def ecosystem : Ecosystem S G K P D (g.Born ω) where
  toCommunity := (g.lives ω).realize fun i => ω i.name
  drivers := g.drivers
  draw i := g.draw i.name
  pools := g.rule fun u => (g.history ω u).census

variable {g ω}

/-- The individuals present in the generated ecosystem are those on the roster. -/
theorem mem_present_ecosystem {t : Time} {i : g.Born ω} :
    i ∈ (g.ecosystem ω).present t ↔ g.history ω t i.name ≠ none := by
  rw [Community.mem_present, Option.ne_none_iff_exists']
  constructor
  · intro h
    exact ⟨_, history_eq_some_iff.mpr ⟨i.newborn, i.newborn_eq, h, rfl⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb, halive, -⟩ := history_eq_some_iff.mp hv
    obtain rfl := i.newborn_eq_of hb
    exact halive

/-- What can be seen of an individual present in the generated ecosystem. -/
theorem history_of_mem_present {t : Time} {i : g.Born ω} (hi : i ∈ (g.ecosystem ω).present t) :
    g.history ω t i.name = some ⟨i.newborn.genotype, ((g.lives ω) i).traitsAt t,
      ((g.lives ω) i).lifeHistory.reproduction.BreedsAt .sired (((g.lives ω) i).age t)⟩ :=
  history_eq_some_iff.mpr ⟨i.newborn, i.newborn_eq, (Community.mem_present _).mp hi, rfl⟩

/-- What the census records of an individual present in the generated ecosystem. -/
private theorem record_of_mem_present {t : Time} {i : g.Born ω}
    (hi : i ∈ (g.ecosystem ω).present t) :
    (g.history ω t i.name).map Present.record = some ((g.ecosystem ω i).record t) := by
  rw [history_of_mem_present hi, Option.map_some]
  have h1 : (g.ecosystem ω i).aliveProb t = 1 :=
    (((g.lives ω) i).aliveProb_realize_eq_zero_or_one (ω i.name) t).resolve_left
      ((Community.mem_present _).mp hi).ne'
  rw [Individual.record, h1]
  rfl

private theorem names_eq (t : Time) :
    (g.history ω t).names =
      ((g.ecosystem ω).present t).map ⟨Born.name, Born.name_injective⟩ := by
  ext i
  rw [Roster.mem_names (g.finite_history ω t), Finset.mem_map]
  constructor
  · intro hi
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨b, hb, -⟩ := history_eq_some_iff.mp hv
    exact ⟨Born.mk hb, mem_present_ecosystem.mpr hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact mem_present_ecosystem.mp hj

/-- The census of the generated ecosystem is that of the living. -/
theorem census_ecosystem (t : Time) : (g.ecosystem ω).census t = (g.history ω t).census := by
  rw [Roster.census, names_eq, Finset.map_val, Multiset.filterMap_map, Community.census]
  exact (filterMap_eq_map _ fun j hj => record_of_mem_present hj).symm

/-- The others that an individual lives with in the generated ecosystem are the other living. -/
theorem others_ecosystem (i : g.Born ω) (t : Time) :
    (g.ecosystem ω).others i t = (g.history ω t).others i.name := by
  classical
  have herase : (g.history ω t).names.erase i.name =
      (((g.ecosystem ω).present t).erase i).map ⟨Born.name, Born.name_injective⟩ := by
    rw [names_eq, Finset.map_erase]
    rfl
  rw [Roster.others, Community.others]
  refine Eq.trans ?_ (congrArg (fun s : Finset (Lineage F) => s.val.filterMap fun j =>
    (g.history ω t j).map Present.record) (by convert herase.symm))
  rw [Finset.map_val, Multiset.filterMap_map]
  refine Eq.trans ?_ (filterMap_eq_map _ fun j hj => record_of_mem_present
    (Finset.mem_of_mem_erase hj)).symm
  congr!

/-- The environment of an individual in the generated ecosystem is the one in which it develops. -/
theorem environment_ecosystem (i : g.Born ω) (t : Time) :
    (g.ecosystem ω).environment i t = g.environment (g.history ω) i.name t := by
  rw [Ecosystem.environment, others_ecosystem]
  rfl

variable (g ω)

/-- **The generated ecosystem is developed**: every individual lives the life drawn from what its
    genome develops in the environment that it actually meets. -/
theorem isRealizedDeveloped_ecosystem :
    (g.ecosystem ω).IsRealizedDeveloped g.dev fun i => ω i.name := by
  intro i
  have h : (g.ecosystem ω).environmentByAge i =
      fun a => g.environment (g.history ω) i.name (i.newborn.birth + a) :=
    funext fun a => environment_ecosystem i _
  rw [h]
  rfl

/-- The pools of the generated ecosystem follow the individuals. -/
theorem followsRule_ecosystem : (g.ecosystem ω).FollowsRule g.rule := by
  change g.rule (fun u => (g.history ω u).census) = g.rule (g.ecosystem ω).census
  exact congrArg g.rule (funext fun t => (census_ecosystem t).symm)

/-! ## Who is whose offspring -/

variable {g ω}

/-- An individual that is offspring `k` of event `n` of mode `m` of `p` bears that name, and `p`
    bore it. -/
theorem Born.eq_offspring_of_slot (c : g.Born ω) {p : Lineage F} {m : Mode} {n k : ℕ}
    (h : c.newborn.origin.slot = some (p, m, n, k)) :
    c.name = .offspring p m n k ∧ ∃ b, g.newborn ω (g.history ω) p = some b ∧
      g.offspring ω (g.history ω) p b m n k = some c.newborn := by
  have hc := c.newborn_eq
  rcases hi : c.name with f | ⟨p', m', n', k'⟩
  · rw [hi] at hc
    rw [← Option.some.inj hc] at h
    cases h
  · rw [hi] at hc
    obtain ⟨b, hb, ho⟩ := Option.bind_eq_some_iff.mp hc
    rw [(of_offspring_eq_some ho).1] at h
    cases h
    exact ⟨rfl, b, hb, ho⟩

/-- The parents of an individual that is born are born. -/
theorem Born.isSome_of_isParent (c : g.Born ω) {a : Lineage F}
    (ha : c.newborn.origin.IsParent a) : (g.newborn ω (g.history ω) a).isSome := by
  rcases ho : c.newborn.origin with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
  · rw [ho] at ha
    exact ha.elim
  · obtain ⟨-, b, hb, -⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    rw [ho] at ha
    obtain rfl : p = a := ha
    rw [hb]
    rfl
  · obtain ⟨-, b, hb, hoff⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    rw [ho] at ha
    rcases ha with rfl | rfl
    · rw [hb]
      rfl
    · -- The sire was alive at conception.
      obtain ⟨-, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp hoff
      rcases conception_eq_some_iff.mp hγ with ⟨_, -, ho', -⟩ | ⟨-, q', v, -, hv, ho', -⟩
      · rw [ho] at ho'
        cases ho'
      · rw [ho] at ho'
        cases ho'
        obtain ⟨b', hb', -⟩ := history_eq_some_iff.mp hv
        rw [hb']
        rfl

variable (g ω) in
/-- The parentage of the individuals that are born. -/
noncomputable def parentage : Parentage (g.Born ω) :=
  fun c => c.newborn.origin.rename fun a ha => ⟨a, c.isSome_of_isParent ha⟩

variable (g ω) in
/-- **The births of the generated ecosystem are produced by its individuals**: each one is borne by
    its parent, in the life drawn for it, with a genotype that its parents can make, and conceived
    with a sire alive then, at an age at which it sires. -/
theorem isProducedBy : (g.lives ω).IsProducedBy g.sys (g.parentage ω) fun i => ω i.name where
  borne := by
    intro c p m n k hc
    obtain ⟨p', hp', rfl, hs⟩ := Birth.slot_rename hc
    obtain ⟨-, b, hb, ho⟩ := c.eq_offspring_of_slot hs
    have hbears := bears_of_offspring ho
    obtain rfl := Born.newborn_eq_of (ω := ω) ⟨p', c.isSome_of_isParent hp'⟩ hb
    exact hbears
  once := by
    intro c c' s hc hc'
    obtain ⟨p, hp, h₁, hs⟩ := Birth.slot_rename hc
    obtain ⟨p', hp', h₂, hs'⟩ := Birth.slot_rename hc'
    have hpp : p = p' := congrArg Born.name (h₁.trans h₂.symm)
    refine Born.name_injective ?_
    rw [(c.eq_offspring_of_slot hs).1, (c'.eq_offspring_of_slot hs').1, hpp]
  genotype_alone := by
    intro c m p n k hc
    obtain ⟨p', hp', rfl, ho⟩ := Birth.rename_eq_alone hc
    obtain ⟨-, b, hb, hoff⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    obtain rfl := Born.newborn_eq_of (ω := ω) ⟨p', c.isSome_of_isParent hp'⟩ hb
    obtain ⟨-, -, γ, hγ, hz⟩ := offspring_eq_some_iff.mp hoff
    rcases conception_eq_some_iff.mp hγ with ⟨hm, hopen, -, rfl⟩ | ⟨-, q, v, -, -, ho', -⟩
    · refine ⟨(g.sys.allows_iff_of_mem_solitary hm).mpr hopen, _, _, FreqDist.draw_pos _ _, ?_, hz⟩
      have hs : ∀ γ' : Sigma G, m.1.secondParent γ' γ' = γ' := fun _ => by cases m.1 <;> rfl
      exact (hs _).symm ▸ FreqDist.draw_pos _ _
    · rw [ho] at ho'
      cases ho'
  genotype_outcrossed := by
    intro c p q t n k hc
    obtain ⟨p', hp', q', hq', rfl, rfl, ho⟩ := Birth.rename_eq_outcrossed hc
    obtain ⟨-, b, hb, hoff⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    obtain rfl := Born.newborn_eq_of (ω := ω) ⟨p', c.isSome_of_isParent hp'⟩ hb
    obtain ⟨-, -, γ, hγ, hz⟩ := offspring_eq_some_iff.mp hoff
    rcases conception_eq_some_iff.mp hγ with ⟨_, -, ho', -⟩ | ⟨-, q, v, hsire, hv, ho', rfl⟩
    · rw [ho] at ho'
      cases ho'
    · rw [ho] at ho'
      cases ho'
      obtain ⟨-, -, v', hv', -, hallows⟩ := of_sire_eq_some hsire
      obtain rfl := Option.some.inj (hv.symm.trans hv')
      obtain ⟨b', hb', -, rfl⟩ := history_eq_some_iff.mp hv
      obtain rfl := Born.newborn_eq_of (ω := ω) ⟨q', c.isSome_of_isParent hq'⟩ hb'
      exact ⟨hallows, _, _, FreqDist.draw_pos _ _, FreqDist.draw_pos _ _, hz⟩
  conceived := by
    intro c p q t n k hc
    obtain ⟨p', hp', q', hq', rfl, rfl, ho⟩ := Birth.rename_eq_outcrossed hc
    obtain ⟨-, b, hb, hoff⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    obtain rfl := Born.newborn_eq_of (ω := ω) ⟨p', c.isSome_of_isParent hp'⟩ hb
    obtain ⟨-, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp hoff
    rcases conception_eq_some_iff.mp hγ with ⟨_, -, ho', -⟩ | ⟨-, q, v, hsire, -, ho', -⟩
    · rw [ho] at ho'
      cases ho'
    · rw [ho] at ho'
      cases ho'
      refine ⟨(of_sire_eq_some hsire).1, sub_le_self _ ?_⟩
      exact g.delay_pos.le.trans (g.delay_le_gestation _)
  sire := by
    intro c p q t n k hc
    obtain ⟨p', hp', q', hq', rfl, rfl, ho⟩ := Birth.rename_eq_outcrossed hc
    obtain ⟨-, b, hb, hoff⟩ := c.eq_offspring_of_slot (by rw [ho]; rfl)
    obtain ⟨-, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp hoff
    rcases conception_eq_some_iff.mp hγ with ⟨_, -, ho', -⟩ | ⟨-, q, v, hsire, hv, ho', -⟩
    · rw [ho] at ho'
      cases ho'
    · rw [ho] at ho'
      cases ho'
      obtain ⟨-, -, v', hv', hsires, -⟩ := of_sire_eq_some hsire
      obtain rfl := Option.some.inj (hv.symm.trans hv')
      obtain ⟨b', hb', halive, rfl⟩ := history_eq_some_iff.mp hv
      obtain rfl := Born.newborn_eq_of (ω := ω) ⟨q', c.isSome_of_isParent hq'⟩ hb'
      exact ⟨halive, hsires⟩

/-! ## Without a mate -/

/-- **Nobody breeds without a mate.** When no founder reproduces alone, because the modes to do so
    are not open to it or because it never uses them, and no two founders can mate with each other,
    nobody but the founders is ever born, whatever the draws. -/
theorem Born.exists_eq_founder
    (halone : ∀ f, ∀ m ∈ Mode.solitary, m ∈ g.sys.modes (g.founder f) →
      ∀ σ, (g.dev (g.founder f).1 (g.founder f).2 σ).reproduction.events m = 0)
    (hmate : ∀ f f', f ≠ f' → ¬ g.sys.Allows .outcrossed (g.founder f) (g.founder f'))
    (i : g.Born ω) : ∃ f, i.name = .founder f := by
  by_contra hi
  -- The first of the others to be born, by the time `i` is.
  obtain ⟨c, ⟨hc, hcf⟩, hmin⟩ := Set.exists_min_image
    {j : g.Born ω | ((g.lives ω) j).birth ≤ ((g.lives ω) i).birth ∧ ¬ ∃ f, j.name = .founder f}
    (fun j => ((g.lives ω) j).birth)
    (((g.lives ω).finite_born _).subset fun j hj => hj.1) ⟨i, le_rfl, hi⟩
  have hbefore : ∀ j : g.Born ω, j.newborn.birth < c.newborn.birth → ∃ f, j.name = .founder f :=
    fun j hj => by
      by_contra hjf
      exact absurd (hmin j ⟨hj.le.trans hc, hjf⟩) (not_le.mpr hj)
  have hfounder : ∀ {j : g.Born ω} {f}, j.name = .founder f → j.newborn.genotype = g.founder f :=
    fun {j f} hj => by
      rw [j.newborn_eq_of (b := ⟨g.founder f, g.founding f, .founder⟩) (by rw [hj]; rfl)]
  rcases hname : c.name with f | ⟨p, m, n, k⟩
  · exact hcf ⟨f, hname⟩
  -- Its parents were born before, so they are founders.
  have hnew := c.newborn_eq
  rw [hname] at hnew
  obtain ⟨b, hb, ho⟩ := Option.bind_eq_some_iff.mp hnew
  obtain ⟨f, hf⟩ := hbefore (.mk hb) (by rw [Born.newborn_mk]; exact birth_lt_birth ho)
  have hbf : b.genotype = g.founder f := by rw [← hfounder hf, Born.newborn_mk]
  obtain ⟨hk, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp ho
  rcases conception_eq_some_iff.mp hγ with ⟨hm, hopen, -⟩ | ⟨-, q, v, hsire, hv, -⟩
  · have hev : (g.individual (g.history ω) p b).lifeHistory.reproduction.events m = 0 := by
      change (g.dev b.genotype.1 b.genotype.2 _).reproduction.events m = 0
      rw [hbf]
      exact halone f m hm (hbf ▸ hopen) _
    rw [LifeHistory.broodSize_eq_zero _ _ hev] at hk
    exact absurd hk (Nat.not_lt_zero k)
  · obtain ⟨-, hne, v', hv', -, hallows⟩ := of_sire_eq_some hsire
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    obtain ⟨b', hb', halive, rfl⟩ := history_eq_some_iff.mp hv
    have hlt : (Born.mk hb').newborn.birth < c.newborn.birth := by
      rw [Born.newborn_mk]
      have h₁ : b'.birth ≤ _ := Individual.birth_le_of_aliveProb_pos _ halive
      have h₂ := g.delay_pos.trans_le (g.delay_le_gestation b.genotype)
      linarith
    obtain ⟨f', hf'⟩ := hbefore _ hlt
    have hbf' : b'.genotype = g.founder f' := by rw [← hfounder hf', Born.newborn_mk]
    refine hmate f f' (fun h => hne ?_) (hbf ▸ hbf' ▸ hallows)
    rw [Born.name_mk] at hf hf'
    rw [hf, hf', h]

end Genesis
