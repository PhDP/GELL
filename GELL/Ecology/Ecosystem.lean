module

public import GELL.Ecology.Community
public import GELL.Mathematics.Delay
public import GELL.Mathematics.Relaxation

@[expose] public section

/-!
# Ecosystems

An ecosystem is a community and its abiotic environment (Tansley 1935; Chapin et al. 2011). The
abiotic environment has two kinds of variables.
* *Drivers* `K` (temperature, precipitation, ...), which individuals do not affect. At each time
  they are described by a mean and a standard deviation for each driver (`AbioticDistribution`),
  and each individual experiences its own draw. When the draws are standardized among the
  individuals that are alive (`Ecosystem.IsStandardized`), the mean and the standard deviation are
  those of the conditions that they experience (`Ecosystem.expectedTotal_driversOf`,
  `Ecosystem.expectedTotal_sq_driversOf_sub_mean`).
* *Pools* `P` (resources, soil nutrients, chemistry, ...), which individuals change: they take
  resources, excrete, change the soil. The pools change at the rate of their supply plus the
  impacts of the individuals, each counted with the probability that it is alive
  (`Ecosystem.FollowsPools`). Impacts depend on the traits, on the levels of the pools and on the
  mean drivers, so that an individual takes less from a pool that is nearly empty: a pool that
  nothing is taken from when it is empty stays nonnegative (`Ecosystem.FollowsPools.nonneg`). A
  pool that no individual affects follows its supply alone (`Ecosystem.pools_of_isUnaffected`):
  Hutchinson's (1978) distinction between scenopoetic and bionomic axes becomes a property of the
  dynamics.

At each time, an ecosystem gives each individual its environment (`Ecosystem.environment`): the
drivers it draws, the pools, and the census of the other individuals that are present, with their
species, probability of being alive and traits.

**Development.** A genome develops into a life history by reading the environment the individual
meets at each age (`LifeHistoryProgram`, in `GELL.Ecology.LifeHistory`). An ecosystem is developed
when every individual has the life history its genome develops in the environment it meets
(`Ecosystem.IsDevelopedBy`; `Ecosystem.IsDeveloped` when all individuals have the same program).
Programs differ between individuals in a realization, where each individual has its own draws.
Since the environment includes the others, this is a fixed point, which may not exist or be
unique, even with causal development (`Ecosystem.pair_not_isDeveloped`,
`Ecosystem.pair_isDeveloped`). When development responds with a delay, as responses that take time
do, the past determines it: there is nothing to solve. The pools follow the individuals by a causal
rule (`PoolRule`), given pools being the simplest case, and the ecosystem is well posed. Any
history of who was alive with which traits has exactly one continuation that development produces
(`Ecosystem.existsUnique_perceived_of_respondsWithDelay`); and a history that development
reproduces is the past of exactly one developed ecosystem
(`Ecosystem.existsUnique_isDevelopedBy_of_respondsWithDelay`). When development ignores the others,
each life history is what the genome develops in the abiotic environment alone
(`Ecosystem.lifeHistory_eq_of_ignoresOthers`).

**A rule that solves the pool equations.** When every gain of a pool is at a given rate and every
loss is proportional to its level, as when individuals search a given volume per unit of time, the
equations can be solved for any individuals (`LinearPools`). The solution is a causal rule
(`LinearPools.isCausal_rule`), whose pools stay nonnegative (`LinearPools.rule_nonneg`), and an
ecosystem that follows it follows its pool equations (`LinearPools.followsPools`).

**Realizations and births.** An ecosystem describes expected dynamics; its realizations, in which
every individual is alive or dead, are ecosystems too (`GELL.Ecology.Realization`). Here the
individuals and their births are given. In `GELL.Ecology.Births` the individuals generate them,
with the genomes of the newborns, which closes the loop with evolution.

**Not covered yet.**
* The draws are given, not random: averaging over random draws is left for later, as are drivers
  with other distributions than location and scale (exponential, gamma, ...).
* Space. A spatial ecosystem would give each individual a position in two or three dimensions,
  make the abiotic variables fields over that space, and let the others act according to their
  distance. For many species the large-scale features of an ecosystem matter more than the exact
  position of an individual, so for now each driver has a distribution among individuals.

## References

* Chapin, F. S. III, Matson, P. A. & Vitousek, P. M. (2011). *Principles of Terrestrial Ecosystem
  Ecology* (2nd ed.). Springer.
* Hutchinson, G. E. (1978). *An Introduction to Population Ecology*. Yale University Press.
* Tansley, A. G. (1935). The use and abuse of vegetational concepts and terms. *Ecology* 16,
  284–307.
-/

open Trajectory

/-! ## The abiotic environment -/

/-- The drivers `K → ℝ` (temperature, precipitation, ...) among the individuals of an ecosystem,
    described by the mean and the standard deviation of each driver. -/
structure AbioticDistribution (K : Type*) where
  /-- The mean of each driver: the large-scale conditions of the ecosystem. -/
  mean : K → ℝ
  /-- The standard deviation of each driver among individuals. -/
  sd : K → ℝ
  /-- A standard deviation is never negative. -/
  sd_nonneg : ∀ k, 0 ≤ sd k

namespace AbioticDistribution

variable {K : Type*}

/-- The conditions of an individual whose draw is `u`, in standard deviations from the mean:
    `mean + sd · u`. -/
def conditions (α : AbioticDistribution K) (u : K → ℝ) : K → ℝ :=
  fun k => α.mean k + α.sd k * u k

end AbioticDistribution

/-! ## The ecosystem -/

/-- An ecosystem: a community and its abiotic environment, the mean and standard deviation of the
    drivers among individuals, the draw of each individual, and the level of each pool, at every
    time. -/
structure Ecosystem (S : Type*) (G : S → Type*) (K P D : Type*) (ι : Type*) extends
    Community S G D ι where
  /-- The mean and standard deviation of the drivers among individuals at each time. -/
  drivers : Time → AbioticDistribution K
  /-- The draw of each individual at each time, in standard deviations from the mean. -/
  draw : ι → Time → K → ℝ
  /-- The level of each pool at each time. -/
  pools : Time → P → ℝ

variable {S K P D ι : Type*} {G : S → Type*}

namespace Ecosystem

instance : CoeFun (Ecosystem S G K P D ι) fun _ => ι → Individual S G D :=
  ⟨fun E => E.individual⟩

variable (E : Ecosystem S G K P D ι)

/-- The drivers individual `i` experiences at time `t`: its draw from their distribution. -/
def driversOf (i : ι) (t : Time) : K → ℝ :=
  (E.drivers t).conditions (E.draw i t)

/-- The draws are standardized at time `t`: among the individuals that are alive, each counted with
    the probability that it is, the draws of each driver have mean `0` and variance `1`. -/
def IsStandardized (t : Time) : Prop :=
  ∀ k, E.expectedTotal t (fun i => E.draw i t k) = 0 ∧
    E.expectedTotal t (fun i => E.draw i t k ^ 2) = E.expectedTotal t 1

/-- With standardized draws, the mean of the conditions that living individuals experience is the
    mean of the driver. -/
theorem expectedTotal_driversOf {t : Time} (h : E.IsStandardized t) (k : K) :
    E.expectedTotal t (fun i => E.driversOf i t k) =
      E.expectedTotal t 1 * (E.drivers t).mean k := by
  have hsplit : (fun i => E.driversOf i t k) =
      (fun i => (E.drivers t).mean k * (1 : ι → ℝ) i) +
        fun i => (E.drivers t).sd k * E.draw i t k := by
    funext i
    simp [driversOf, AbioticDistribution.conditions]
  rw [hsplit, E.expectedTotal_add, E.expectedTotal_const_mul, E.expectedTotal_const_mul, (h k).1]
  ring

/-- With standardized draws, the variance of the conditions that living individuals experience is
    the square of the standard deviation of the driver. -/
theorem expectedTotal_sq_driversOf_sub_mean {t : Time} (h : E.IsStandardized t) (k : K) :
    E.expectedTotal t (fun i => (E.driversOf i t k - (E.drivers t).mean k) ^ 2) =
      E.expectedTotal t 1 * (E.drivers t).sd k ^ 2 := by
  have hsplit : (fun i => (E.driversOf i t k - (E.drivers t).mean k) ^ 2) =
      fun i => (E.drivers t).sd k ^ 2 * E.draw i t k ^ 2 := by
    funext i
    simp only [driversOf, AbioticDistribution.conditions, add_sub_cancel_left, mul_pow]
  rw [hsplit, E.expectedTotal_const_mul, (h k).2]
  ring

/-- The environment of individual `i` at time `t`: the drivers it draws, the pools, and the census
    of the other individuals present then. -/
noncomputable def environment (i : ι) (t : Time) : Environment S K P D :=
  ⟨E.driversOf i t, E.pools t, E.others i t⟩

/-- The environment of individual `i` at each of its ages. -/
noncomputable def environmentByAge (i : ι) : Age → Environment S K P D :=
  fun a => E.environment i ((E i).birth + a)

/-- The abiotic environment of individual `i` at each of its ages: the drivers it draws and the
    pools, without any other individual. -/
def abioticByAge (i : ι) : Age → Environment S K P D :=
  fun a => ⟨E.driversOf i ((E i).birth + a), E.pools ((E i).birth + a), 0⟩

/-! ## Development of life histories -/

/-- An ecosystem is developed by the programs `devs`, one for each individual, when every
    individual has the life history its program develops from its genome in the environment it
    meets. Since the environment includes the others, this is a fixed point. -/
def IsDevelopedBy (devs : ι → LifeHistoryProgram S G K P D) (E : Ecosystem S G K P D ι) : Prop :=
  ∀ i, (E i).lifeHistory = devs i (E i).species (E i).genome (E.environmentByAge i)

/-- An ecosystem is developed when all its individuals are developed by the same program. -/
abbrev IsDeveloped (dev : LifeHistoryProgram S G K P D) (E : Ecosystem S G K P D ι) : Prop :=
  E.IsDevelopedBy fun _ => dev

/-- When development ignores the other individuals, there is nothing to solve: in a developed
    ecosystem, each life history is what the genome develops in the abiotic environment alone,
    the drivers its individual draws and the pools. -/
theorem lifeHistory_eq_of_ignoresOthers {devs : ι → LifeHistoryProgram S G K P D}
    {E : Ecosystem S G K P D ι} (hE : E.IsDevelopedBy devs) {i : ι} (hi : (devs i).IgnoresOthers) :
    (E i).lifeHistory = devs i (E i).species (E i).genome (E.abioticByAge i) := by
  rw [hE i]
  exact hi _ _ _ _ fun _ => ⟨rfl, rfl⟩

end Ecosystem

/-! ### Pools that follow the individuals -/

/-- A pool rule gives the pools over time from the census of the individuals over time: for
    instance the solution of the pool equations (`LinearPools.rule`). -/
abbrev PoolRule (S P D : Type*) := (Time → Census S D) → Time → P → ℝ

/-- A pool rule is causal when the pools at each time depend only on the individuals up to that
    time. -/
def PoolRule.IsCausal (rule : PoolRule S P D) : Prop :=
  ∀ c c' t, (∀ s ≤ t, c s = c' s) → rule c t = rule c' t

/-- Pools that are given, whatever the individuals do. -/
def PoolRule.given (S D : Type*) (p : Time → P → ℝ) : PoolRule S P D := fun _ => p

/-- Given pools are causal. -/
theorem PoolRule.isCausal_given (p : Time → P → ℝ) : (PoolRule.given S D p).IsCausal :=
  fun _ _ _ _ => rfl

namespace Ecosystem

variable (E : Ecosystem S G K P D ι)

/-- The pools of the ecosystem follow `rule`. -/
def FollowsRule (rule : PoolRule S P D) : Prop :=
  E.pools = rule E.census

/-- Every ecosystem follows the rule that gives its own pools. -/
theorem followsRule_given : E.FollowsRule (.given S D E.pools) := rfl

/-! ### Development over time -/

/-- What the others perceive of each individual at time `t`: the probability that it is alive and
    its trait vector. -/
noncomputable def perceived (t : Time) (j : ι) : ℝ × (D → ℝ) :=
  ((E j).aliveProb t, (E j).traitsAt t)

/-- The individuals present at time `t` when they are perceived as `x`. -/
noncomputable def presentFrom (x : ι → ℝ × (D → ℝ)) (t : Time) : Finset ι :=
  (E.bornBy t).filter fun j => 0 < (x j).1

/-- The census at time `t` when the individuals are perceived as `x`. -/
noncomputable def censusFrom (x : ι → ℝ × (D → ℝ)) (t : Time) : Census S D :=
  (E.presentFrom x t).val.map fun j => ((E j).species, x j)

open Classical in
/-- The environment of individual `i` at time `t` when the individuals are perceived as `x` over
    time and the pools follow `rule`. -/
noncomputable def environmentAlong (rule : PoolRule S P D) (x : Time → ι → ℝ × (D → ℝ)) (i : ι)
    (t : Time) : Environment S K P D :=
  ⟨E.driversOf i t, rule (fun u => E.censusFrom (x u) u) t,
    ((E.presentFrom (x t) t).erase i).val.map fun j => ((E j).species, x t j)⟩

/-- Sums over the census that a trajectory makes are sums over everyone born so far, for any
    quantity that the dead do not have. -/
theorem sum_map_censusFrom {M : Type*} [AddCommMonoid M] {x : ι → ℝ × (D → ℝ)} (t : Time)
    (hx : ∀ j, 0 ≤ (x j).1) {f : S × ℝ × (D → ℝ) → M} (hf : ∀ s z, f (s, 0, z) = 0) :
    ((E.censusFrom x t).map f).sum = ∑ j ∈ E.bornBy t, f ((E j).species, x j) := by
  rw [censusFrom, Multiset.map_map, Finset.sum_map_val]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => ?_
  have h0 : ¬ 0 < (x j).1 := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
  change f ((E j).species, x j) = 0
  rw [show x j = (0, (x j).2) from Prod.ext (le_antisymm (not_lt.mp h0) (hx j)) rfl, hf]

/-- Sums over the others in the environment that a trajectory makes are sums over everyone born so
    far but oneself, for any quantity that the dead do not have. -/
theorem sum_map_others_environmentAlong {M : Type*} [AddCommMonoid M] (rule : PoolRule S P D)
    {x : Time → ι → ℝ × (D → ℝ)} (i : ι) {t : Time} (hx : ∀ j, 0 ≤ (x t j).1)
    {f : S × ℝ × (D → ℝ) → M} (hf : ∀ s z, f (s, 0, z) = 0) :
    ((E.environmentAlong rule x i t).others.map f).sum =
      ∑ j ∈ E.othersBornBy i t, f ((E j).species, x t j) := by
  classical
  rw [environmentAlong, Multiset.map_map, Finset.sum_map_val]
  refine Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_
  · obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact E.mem_othersBornBy.mpr ⟨hji, E.mem_bornBy.mp (Finset.mem_filter.mp hj).1⟩
  · obtain ⟨hji, hj⟩ := E.mem_othersBornBy.mp hj
    have h0 : ¬ 0 < (x t j).1 := fun h =>
      hj' (Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨E.mem_bornBy.mpr hj, h⟩⟩)
    change f ((E j).species, x t j) = 0
    rw [show x t j = (0, (x t j).2) from Prod.ext (le_antisymm (not_lt.mp h0) (hx j)) rfl, hf]

/-- The life history that individual `i` develops, by its own program, when the individuals are
    perceived as `x` over time and the pools follow `rule`. -/
noncomputable def lifeAlong (devs : ι → LifeHistoryProgram S G K P D) (rule : PoolRule S P D)
    (x : Time → ι → ℝ × (D → ℝ)) (i : ι) : LifeHistory D :=
  devs i (E i).species (E i).genome fun a => E.environmentAlong rule x i ((E i).birth + a)

/-- Development over time: what each individual is perceived as at time `t` when every individual
    develops, by its own program, in the environment that the trajectory `x` makes, with pools that
    follow `rule`. -/
noncomputable def develop (devs : ι → LifeHistoryProgram S G K P D) (rule : PoolRule S P D)
    (x : Time → ι → ℝ × (D → ℝ)) (t : Time) (j : ι) : ℝ × (D → ℝ) :=
  ((E.lifeAlong devs rule x j).survival.alive (t - (E j).birth),
    (E.lifeAlong devs rule x j).traits (t - (E j).birth))

/-- **Development over time responds with the delay of development**, when the pools follow a causal
    rule. -/
theorem respondsWithDelay_develop {devs : ι → LifeHistoryProgram S G K P D} {δ : ℝ}
    (hdev : ∀ i, (devs i).RespondsWithDelay δ) {rule : PoolRule S P D} (hrule : rule.IsCausal) :
    RespondsWithDelay (E.develop devs rule) δ := by
  intro x y t hxy
  funext j
  obtain ⟨hs, htr, -⟩ := hdev j (E j).species (E j).genome
    (fun a => E.environmentAlong rule x j ((E j).birth + a))
    (fun a => E.environmentAlong rule y j ((E j).birth + a)) (t - (E j).birth)
    fun b hb => by
      have h₁ : x ((E j).birth + b) = y ((E j).birth + b) := hxy _ (by linarith)
      have h₂ : rule (fun u => E.censusFrom (x u) u) ((E j).birth + b) =
          rule (fun u => E.censusFrom (y u) u) ((E j).birth + b) :=
        hrule _ _ _ fun s hs => by simp only [hxy s (by linarith)]
      simp only [environmentAlong, h₁, h₂]
  exact Prod.ext (Survival.alive_congr hs) htr

/-- The ecosystem with the life histories `h` and the pools `p`: the same individuals, born at the
    same times, with the same drivers. -/
def withLives (h : ι → LifeHistory D) (p : Time → P → ℝ) : Ecosystem S G K P D ι :=
  { E with individual := fun i => { E i with lifeHistory := h i }, pools := p }

/-- An ecosystem is itself with its own life histories and pools. -/
theorem withLives_self : E.withLives (fun i => (E i).lifeHistory) E.pools = E := rfl

/-- In a developed ecosystem whose pools follow `rule`, what the individuals are perceived as is a
    fixed point of development over time. -/
theorem develop_perceived {devs : ι → LifeHistoryProgram S G K P D} {rule : PoolRule S P D}
    {h : ι → LifeHistory D} {p : Time → P → ℝ} (hh : (E.withLives h p).IsDevelopedBy devs)
    (hp : (E.withLives h p).FollowsRule rule) :
    E.develop devs rule (E.withLives h p).perceived = (E.withLives h p).perceived := by
  have hp' : p = rule fun u => E.censusFrom ((E.withLives h p).perceived u) u := hp
  have hj : ∀ j, E.lifeAlong devs rule (E.withLives h p).perceived j = h j := fun j => by
    refine Eq.trans (congrArg (devs j (E j).species (E j).genome) (funext fun a => ?_)) (hh j).symm
    simp only [environmentAlong, ← hp']
    rfl
  funext t j
  simp only [develop, hj]
  rfl

/-- **Uniqueness.** When development responds with a delay and the pools follow a causal rule, the
    past determines the whole ecosystem: two developed ecosystems with the same individuals and
    drivers, whose pools follow the rule, and in which every individual is equally likely to be
    alive and has the same traits up to some time, have the same life histories and the same
    pools. There is no simultaneous fixed point to solve. Without a delay, the life histories of
    interacting individuals may not exist or may not be unique (`Ecosystem.pair_not_isDeveloped`,
    `Ecosystem.pair_isDeveloped`). -/
theorem eq_of_isDevelopedBy_of_respondsWithDelay {devs : ι → LifeHistoryProgram S G K P D}
    {δ : ℝ} (hδ : 0 < δ) (hdev : ∀ i, (devs i).RespondsWithDelay δ) {rule : PoolRule S P D}
    (hrule : rule.IsCausal) {h h' : ι → LifeHistory D} {p p' : Time → P → ℝ}
    (hh : (E.withLives h p).IsDevelopedBy devs) (hh' : (E.withLives h' p').IsDevelopedBy devs)
    (hp : (E.withLives h p).FollowsRule rule) (hp' : (E.withLives h' p').FollowsRule rule)
    {t₀ : Time}
    (hpast : ∀ t ≤ t₀, (E.withLives h p).perceived t = (E.withLives h' p').perceived t) :
    h = h' ∧ p = p' := by
  have hx := eq_of_respondsWithDelay hδ (E.respondsWithDelay_develop hdev hrule)
    (E.develop_perceived hh hp) (E.develop_perceived hh' hp') hpast
  have hpp : p = p' := by
    have e₁ : p = rule fun u => E.censusFrom ((E.withLives h p).perceived u) u := hp
    have e₂ : p' = rule fun u => E.censusFrom ((E.withLives h' p').perceived u) u := hp'
    rw [e₁, e₂, hx]
  refine ⟨funext fun i => ?_, hpp⟩
  refine (hh i).trans (Eq.trans ?_ (hh' i).symm)
  refine congrArg (devs i (E i).species (E i).genome) (funext fun a => ?_)
  have hx' := congrFun hx ((E i).birth + a)
  change E.environmentAlong (.given S D p) (E.withLives h p).perceived i ((E i).birth + a) =
    E.environmentAlong (.given S D p') (E.withLives h' p').perceived i ((E i).birth + a)
  rw [hx, hpp]

/-- **Existence.** When development responds with a delay and the pools follow a causal rule, every
    history that development reproduces up to time `t₀` is the past of a developed ecosystem whose
    pools follow the rule. -/
theorem exists_isDevelopedBy_of_respondsWithDelay {devs : ι → LifeHistoryProgram S G K P D}
    {δ : ℝ} (hδ : 0 < δ) (hdev : ∀ i, (devs i).RespondsWithDelay δ) {rule : PoolRule S P D}
    (hrule : rule.IsCausal) {φ : Time → ι → ℝ × (D → ℝ)} {t₀ : Time}
    (hφ : ∀ t ≤ t₀, E.develop devs rule φ t = φ t) :
    ∃ (h : ι → LifeHistory D) (p : Time → P → ℝ), (E.withLives h p).IsDevelopedBy devs ∧
      (E.withLives h p).FollowsRule rule ∧ ∀ t ≤ t₀, (E.withLives h p).perceived t = φ t := by
  obtain ⟨x, hx, hxφ⟩ :=
    exists_eq_of_respondsWithDelay hδ (E.respondsWithDelay_develop hdev hrule) hφ
  obtain ⟨h, hdef⟩ : ∃ h, h = E.lifeAlong devs rule x := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = rule fun u => E.censusFrom (x u) u := ⟨_, rfl⟩
  have hper : (E.withLives h p).perceived = x := by
    rw [← hx, hdef]
    rfl
  refine ⟨h, p, fun i => ?_, ?_, fun t ht => by rw [hper]; exact hxφ t ht⟩
  · refine (congrFun hdef i).trans
      (congrArg (devs i (E i).species (E i).genome) (funext fun a => ?_))
    change E.environmentAlong rule x i ((E i).birth + a) =
      E.environmentAlong (.given S D p) (E.withLives h p).perceived i ((E i).birth + a)
    rw [hper]
    simp only [environmentAlong, PoolRule.given, hpdef]
  · change p = rule fun u => E.censusFrom ((E.withLives h p).perceived u) u
    rw [hper, hpdef]

/-- **A developed ecosystem is determined by its past.** When development responds with a delay
    and the pools follow a causal rule, a history that development reproduces up to time `t₀` is
    the past of exactly one developed ecosystem whose pools follow the rule. -/
theorem existsUnique_isDevelopedBy_of_respondsWithDelay
    {devs : ι → LifeHistoryProgram S G K P D} {δ : ℝ} (hδ : 0 < δ)
    (hdev : ∀ i, (devs i).RespondsWithDelay δ) {rule : PoolRule S P D} (hrule : rule.IsCausal)
    {φ : Time → ι → ℝ × (D → ℝ)} {t₀ : Time} (hφ : ∀ t ≤ t₀, E.develop devs rule φ t = φ t) :
    ∃! hp : (ι → LifeHistory D) × (Time → P → ℝ),
      (E.withLives hp.1 hp.2).IsDevelopedBy devs ∧ (E.withLives hp.1 hp.2).FollowsRule rule ∧
        ∀ t ≤ t₀, (E.withLives hp.1 hp.2).perceived t = φ t := by
  obtain ⟨h, p, hh, hp, hpast⟩ := E.exists_isDevelopedBy_of_respondsWithDelay hδ hdev hrule hφ
  refine ⟨(h, p), ⟨hh, hp, hpast⟩, fun ⟨h', p'⟩ ⟨hh', hp', hpast'⟩ => ?_⟩
  obtain ⟨e₁, e₂⟩ := E.eq_of_isDevelopedBy_of_respondsWithDelay hδ hdev hrule hh' hh hp' hp
    fun t ht => by rw [hpast' t ht, hpast t ht]
  exact Prod.ext e₁ e₂

/-- **An ecosystem is well posed as an initial-value problem.** When development responds with a
    delay and the pools follow a causal rule, any history of who was alive, with which
    probability and which traits, up to a time `t₀` has exactly one continuation that development
    produces after `t₀`. The history itself need not be something development reproduces. -/
theorem existsUnique_perceived_of_respondsWithDelay {devs : ι → LifeHistoryProgram S G K P D}
    {δ : ℝ} (hδ : 0 < δ) (hdev : ∀ i, (devs i).RespondsWithDelay δ) {rule : PoolRule S P D}
    (hrule : rule.IsCausal) (φ : Time → ι → ℝ × (D → ℝ)) (t₀ : Time) :
    ∃! x : Time → ι → ℝ × (D → ℝ),
      (∀ t ≤ t₀, x t = φ t) ∧ ∀ t, t₀ < t → x t = E.develop devs rule x t :=
  existsUnique_of_respondsWithDelay hδ (E.respondsWithDelay_develop hdev hrule) φ t₀

/-! ### Development without delay -/

section NoDelay

variable {D : Type*}

/-- Development in which every trait follows, without delay, the summed traits of the others,
    each counted with its probability of being alive, plus `k`. Survival and reproduction do not
    respond: no one dies or reproduces. -/
noncomputable def instantResponse (k : ℝ) : LifeHistoryProgram Unit (fun _ => Unit) Unit Unit D :=
  fun _ _ σ => ⟨Survival.constantHazard 0 le_rfl, Reproduction.sterile,
    fun a d => ((σ a).others.map fun o => o.2.1 * o.2.2 d).sum + k⟩

/-- Responding to the others without delay is causal. -/
theorem isCausal_instantResponse (k : ℝ) : (instantResponse (D := D) k).IsCausal := by
  intro s g σ σ' a hσ
  refine ⟨rfl, ?_, fun m => ⟨rfl, rfl⟩⟩
  simp only [instantResponse, hσ a (by simp)]

/-- Two individuals of one species, born at time `0`, with life histories `h`, in a constant
    abiotic environment. -/
def pair (h : Fin 2 → LifeHistory D) : Ecosystem Unit (fun _ => Unit) Unit Unit D (Fin 2) where
  individual i := ⟨(), (), 0, h i⟩
  drivers _ := ⟨0, 0, fun _ => le_rfl⟩
  draw _ _ := 0
  pools _ := 0

/-- In `pair h`, the summed traits of the other individual at any age. -/
private theorem pair_others (h : Fin 2 → LifeHistory D) (i : Fin 2) (a : Age) (d : D) :
    (((pair h).environmentByAge i a).others.map fun o => o.2.1 * o.2.2 d).sum =
      (h 0).survival.alive a * (h 0).traits a d + (h 1).survival.alive a * (h 1).traits a d -
        (h i).survival.alive a * (h i).traits a d := by
  refine ((pair h).toCommunity.sum_map_others_univ i ((pair h i).birth + a)
    (f := fun o => o.2.1 * o.2.2 d) fun s z => zero_mul _).trans ?_
  rw [Fin.sum_univ_two]
  simp [pair, Individual.record, Individual.aliveProb, Individual.traitsAt, Individual.age]

/-- Without a delay, an ecosystem may have no developed state, even with causal development: two
    individuals that each develop every trait one unit above the other's. -/
theorem pair_not_isDeveloped [Nonempty D] (h : Fin 2 → LifeHistory D) :
    ¬ (pair h).IsDeveloped (instantResponse 1) := by
  intro hd
  obtain ⟨d⟩ := ‹Nonempty D›
  have hz : ∀ i, (h i).traits 0 d = (((pair h).environmentByAge i 0).others.map
      fun o => o.2.1 * o.2.2 d).sum + 1 := fun i => congrArg (fun l => l.traits 0 d) (hd i)
  have h0 := hz 0
  have h1 := hz 1
  rw [pair_others] at h0 h1
  simp only [Survival.alive_zero, one_mul] at h0 h1
  linarith

/-- ...or infinitely many: two individuals that each develop the other's traits are developed
    whenever they share a constant trait vector that is `0` before birth, whichever it is. -/
theorem pair_isDeveloped (v : D → ℝ) :
    (pair fun _ => ⟨Survival.constantHazard 0 le_rfl, Reproduction.sterile,
      fun a => if a < 0 then 0 else v⟩).IsDeveloped (instantResponse 0) := by
  intro i
  refine LifeHistory.ext rfl rfl ?_
  funext a d
  change (if a < 0 then 0 else v) d = (((pair fun _ => _).environmentByAge i a).others.map
    fun o => o.2.1 * o.2.2 d).sum + 0
  rw [pair_others]
  rcases lt_or_ge a 0 with ha | ha
  · simp [ha]
  · rw [Survival.alive_of_nonneg _ ha]
    simp [Survival.constantHazard, not_lt.mpr ha]

end NoDelay

end Ecosystem

/-! ## Pools and impacts -/

/-- How the pools change: their supply (inflow, decay, regeneration) given the pool levels and the
    mean drivers, and the impact of an individual of species `s` with traits `z`, the rate at which
    it changes each pool (negative when it takes from the pool), given the same. -/
structure PoolDynamics (S K P D : Type*) where
  /-- The rate of change of the pools without individuals. -/
  supply : (P → ℝ) → (K → ℝ) → P → ℝ
  /-- The rate at which an individual changes each pool. -/
  impact : (P → ℝ) → (K → ℝ) → S → (D → ℝ) → P → ℝ

namespace PoolDynamics

variable (pd : PoolDynamics S K P D)

/-- A pool that no individual affects, which behaves as a driver. -/
def IsUnaffected (p : P) : Prop :=
  ∀ R κ s z, pd.impact R κ s z p = 0

/-- Nothing is taken from pool `p` when it is empty: neither its supply nor an individual lowers a
    level that is not positive. -/
def SparesEmpty (p : P) : Prop :=
  ∀ R κ, R p ≤ 0 → 0 ≤ pd.supply R κ p ∧ ∀ s z, 0 ≤ pd.impact R κ s z p

end PoolDynamics

namespace Ecosystem

variable (E : Ecosystem S G K P D ι) (pd : PoolDynamics S K P D)

/-- The expected rate at which the individuals change pool `p` at time `t`: each counts with the
    probability that it is alive. -/
noncomputable def totalImpact (t : Time) (p : P) : ℝ :=
  E.expectedTotal t fun i =>
    pd.impact (E.pools t) (E.drivers t).mean (E i).species ((E i).traitsAt t) p

/-- The rate at which pool `p` changes at time `t`: its supply and the impacts of the
    individuals. -/
noncomputable def poolRate (t : Time) (p : P) : ℝ :=
  pd.supply (E.pools t) (E.drivers t).mean p + E.totalImpact pd t p

/-- The pools follow their dynamics from time `t₀` on: the rate of supply and impacts can be
    accumulated over time, and each level is its level at `t₀` plus what accumulated since. The
    levels at `t₀` can come from anywhere. -/
def FollowsPools (t₀ : Time) : Prop :=
  ∀ t, t₀ ≤ t → ∀ p,
    IntervalIntegrable (fun u => E.poolRate pd u p) MeasureTheory.volume t₀ t ∧
      E.pools t p = E.pools t₀ p + ∫ u in t₀..t, E.poolRate pd u p

variable {E pd}

/-- The individuals have no impact on a pool that no individual affects. -/
theorem totalImpact_of_isUnaffected {p : P} (hp : pd.IsUnaffected p) (t : Time) :
    E.totalImpact pd t p = 0 :=
  Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hp _ _ _ _)

/-- A pool that no individual affects follows its supply alone. -/
theorem pools_of_isUnaffected {t₀ : Time} (h : E.FollowsPools pd t₀) {p : P}
    (hp : pd.IsUnaffected p) {t : Time} (ht : t₀ ≤ t) :
    E.pools t p = E.pools t₀ p + ∫ u in t₀..t, pd.supply (E.pools u) (E.drivers u).mean p := by
  rw [(h t ht p).2]
  simp only [poolRate, totalImpact_of_isUnaffected hp, add_zero]

/-- **Pools stay nonnegative.** When nothing is taken from a pool that is empty, its level never
    falls below `0`. What individuals take can depend on the level in any other way, for instance
    saturate when there is more than they can take. -/
theorem FollowsPools.nonneg {t₀ : Time} (h : E.FollowsPools pd t₀) {p : P}
    (hp : pd.SparesEmpty p) (h₀ : 0 ≤ E.pools t₀ p) {t : Time} (ht : t₀ ≤ t) :
    0 ≤ E.pools t p :=
  nonneg_of_eq_add_integral (fun u hu => h u hu p) (fun _ _ hR =>
    add_nonneg (hp _ _ hR).1 (E.expectedTotal_nonneg fun _ _ => (hp _ _ hR).2 _ _)) h₀ ht

end Ecosystem

/-! ## Pools that can be solved -/

/-- Pools with linear dynamics: each pool gains at given rates and loses a share of its level per
    unit of time. An individual releases into a pool at a rate set by its species and traits, and
    takes from it in proportion to its level, as when it clears a given volume per unit of time.
    The mean drivers can change all the rates. -/
structure LinearPools (S K P D : Type*) where
  /-- The rate at which each pool is supplied. -/
  inflow : (K → ℝ) → P → ℝ
  /-- The share of each pool that is lost per unit of time without individuals. -/
  decay : (K → ℝ) → P → ℝ
  /-- The rate at which an individual releases into each pool. -/
  release : (K → ℝ) → S → (D → ℝ) → P → ℝ
  /-- The share of each pool that an individual takes per unit of time. -/
  uptake : (K → ℝ) → S → (D → ℝ) → P → ℝ

namespace LinearPools

variable (lp : LinearPools S K P D)

/-- The dynamics of linear pools. -/
def dynamics : PoolDynamics S K P D where
  supply R κ p := lp.inflow κ p - lp.decay κ p * R p
  impact R κ s z p := lp.release κ s z p - lp.uptake κ s z p * R p

/-- The rate at which pool `p` gains: its supply and what the individuals in the census release. -/
noncomputable def gain (κ : K → ℝ) (c : Census S D) (p : P) : ℝ :=
  lp.inflow κ p + (c.map fun o => o.2.1 * lp.release κ o.1 o.2.2 p).sum

/-- The share of pool `p` lost per unit of time: its decay and what the individuals in the census
    take. -/
noncomputable def loss (κ : K → ℝ) (c : Census S D) (p : P) : ℝ :=
  lp.decay κ p + (c.map fun o => o.2.1 * lp.uptake κ o.1 o.2.2 p).sum

/-- **The rule that solves the pool equations.** The pools have the levels `R₀` up to time `t₀`, a
    history that can be anything, and follow their dynamics from then on, with the mean drivers
    `κ` and whichever individuals there are. -/
noncomputable def rule (κ : Time → K → ℝ) (t₀ : Time) (R₀ : Time → P → ℝ) : PoolRule S P D :=
  fun c t p => if t ≤ t₀ then R₀ t p else
    relaxation (fun u => lp.gain (κ u) (c u) p) (fun u => lp.loss (κ u) (c u) p) t₀ (R₀ t₀ p) t

variable (κ : Time → K → ℝ) (t₀ : Time) (R₀ : Time → P → ℝ)

/-- Up to the initial time, the levels are those of the history. -/
theorem rule_of_le (c : Time → Census S D) {t : Time} (ht : t ≤ t₀) :
    lp.rule κ t₀ R₀ c t = R₀ t :=
  funext fun _ => ite_eq_left ht

/-- From the initial time on, the levels are the solution of the pool equations. -/
theorem rule_of_ge (c : Time → Census S D) {t : Time} (ht : t₀ ≤ t) (p : P) :
    lp.rule κ t₀ R₀ c t p = relaxation (fun u => lp.gain (κ u) (c u) p)
      (fun u => lp.loss (κ u) (c u) p) t₀ (R₀ t₀ p) t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [lp.rule_of_le κ t₀ R₀ c le_rfl, relaxation_self]
  · exact ite_eq_right ht.not_ge

/-- The solution of the pool equations depends only on the past of the individuals. -/
theorem isCausal_rule : (lp.rule κ t₀ R₀).IsCausal := by
  intro c c' t hc
  rcases le_total t t₀ with ht | ht
  · rw [lp.rule_of_le κ t₀ R₀ c ht, lp.rule_of_le κ t₀ R₀ c' ht]
  · funext p
    rw [lp.rule_of_ge κ t₀ R₀ c ht, lp.rule_of_ge κ t₀ R₀ c' ht]
    exact relaxation_congr ht (fun u _ hu => by rw [hc u hu]) fun u _ hu => by rw [hc u hu]

/-- With nonnegative supply and releases, the solution stays nonnegative, however much the
    individuals take. -/
theorem rule_nonneg (hinflow : ∀ κ p, 0 ≤ lp.inflow κ p)
    (hrelease : ∀ κ s z p, 0 ≤ lp.release κ s z p) {R₀ : Time → P → ℝ}
    (hR₀ : ∀ t p, 0 ≤ R₀ t p) {c : Time → Census S D} (hc : ∀ t, ∀ o ∈ c t, 0 ≤ o.2.1) (t : Time)
    (p : P) : 0 ≤ lp.rule κ t₀ R₀ c t p := by
  rcases le_total t t₀ with ht | ht
  · rw [lp.rule_of_le κ t₀ R₀ c ht]
    exact hR₀ t p
  rw [lp.rule_of_ge κ t₀ R₀ c ht]
  refine relaxation_nonneg ht (fun u _ _ => add_nonneg (hinflow _ _) ?_) (hR₀ t₀ p)
  refine Multiset.sum_nonneg fun r hr => ?_
  obtain ⟨o, ho, rfl⟩ := Multiset.mem_map.mp hr
  exact mul_nonneg (hc u o ho) (hrelease _ _ _ _)

variable {lp t₀ R₀} {E : Ecosystem S G K P D ι}

/-- Rates that individuals have over their lives add up to a rate that can be accumulated over
    time. -/
theorem _root_.Community.intervalIntegrable_expectedTotal (C : Community S G D ι)
    {f : ι → Time → ℝ} {t₀ t : Time} (ht : t₀ ≤ t)
    (hf : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume t₀ t) :
    IntervalIntegrable (fun u => C.expectedTotal u fun i => f i u) MeasureTheory.volume t₀ t := by
  have hone : ∀ i, IntervalIntegrable (fun u => (C i).aliveProb u * f i u)
      MeasureTheory.volume t₀ t := fun i => by
    have hi := hf i
    rw [intervalIntegrable_iff] at hi ⊢
    refine hi.bdd_mul (c := 1) (C i).measurable_aliveProb.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg ((C i).aliveProb_nonneg u)]
    exact (C i).aliveProb_le_one u
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ C.bornBy t, (C i).aliveProb u * f i u)
      MeasureTheory.volume t₀ t := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (μ := MeasureTheory.volume) (C.bornBy t) fun i _ => hone i
  refine hsum.congr fun u hu => ?_
  rw [Set.uIoc_of_le ht] at hu
  exact (C.expectedTotal_eq_sum_of_subset (C.bornBy_mono hu.2) _).symm

/-- **An ecosystem that follows the rule follows its pool equations**, when the rates of supply and
    decay, and the rates of release and uptake of each individual over its life, can be accumulated
    over time. -/
theorem followsPools (h : E.FollowsRule (lp.rule (fun t => (E.drivers t).mean) t₀ R₀))
    (hinflow : ∀ p t, t₀ ≤ t → IntervalIntegrable (fun u => lp.inflow (E.drivers u).mean p)
      MeasureTheory.volume t₀ t)
    (hdecay : ∀ p t, t₀ ≤ t → IntervalIntegrable (fun u => lp.decay (E.drivers u).mean p)
      MeasureTheory.volume t₀ t)
    (hrelease : ∀ i p t, t₀ ≤ t → IntervalIntegrable
      (fun u => lp.release (E.drivers u).mean (E i).species ((E i).traitsAt u) p)
      MeasureTheory.volume t₀ t)
    (huptake : ∀ i p t, t₀ ≤ t → IntervalIntegrable
      (fun u => lp.uptake (E.drivers u).mean (E i).species ((E i).traitsAt u) p)
      MeasureTheory.volume t₀ t) :
    E.FollowsPools lp.dynamics t₀ := by
  intro t ht p
  have hgain : ∀ u, lp.gain (E.drivers u).mean (E.census u) p = lp.inflow (E.drivers u).mean p +
      E.expectedTotal u fun i =>
        lp.release (E.drivers u).mean (E i).species ((E i).traitsAt u) p := fun u => by
    rw [gain, E.sum_map_census u fun s z => lp.release (E.drivers u).mean s z p]
  have hloss : ∀ u, lp.loss (E.drivers u).mean (E.census u) p = lp.decay (E.drivers u).mean p +
      E.expectedTotal u fun i =>
        lp.uptake (E.drivers u).mean (E i).species ((E i).traitsAt u) p := fun u => by
    rw [loss, E.sum_map_census u fun s z => lp.uptake (E.drivers u).mean s z p]
  have hpools : ∀ u, t₀ ≤ u → E.pools u p =
      relaxation (fun u => lp.gain (E.drivers u).mean (E.census u) p)
        (fun u => lp.loss (E.drivers u).mean (E.census u) p) t₀ (R₀ t₀ p) u := fun u hu => by
    rw [show E.pools = _ from h]
    exact lp.rule_of_ge _ _ _ _ hu p
  have hrate : ∀ u, t₀ ≤ u → E.poolRate lp.dynamics u p =
      lp.gain (E.drivers u).mean (E.census u) p - lp.loss (E.drivers u).mean (E.census u) p *
        relaxation (fun u => lp.gain (E.drivers u).mean (E.census u) p)
          (fun u => lp.loss (E.drivers u).mean (E.census u) p) t₀ (R₀ t₀ p) u := fun u hu => by
    have hsplit : (fun i => lp.dynamics.impact (E.pools u) (E.drivers u).mean (E i).species
        ((E i).traitsAt u) p) =
          (fun i => lp.release (E.drivers u).mean (E i).species ((E i).traitsAt u) p) +
            fun i => -E.pools u p *
              lp.uptake (E.drivers u).mean (E i).species ((E i).traitsAt u) p := by
      funext i
      simp only [dynamics, Pi.add_apply]
      ring
    rw [← hpools u hu, hgain, hloss, Ecosystem.poolRate, Ecosystem.totalImpact, hsplit,
      E.expectedTotal_add, E.expectedTotal_const_mul]
    simp only [dynamics]
    ring
  have ha : IntervalIntegrable (fun u => lp.gain (E.drivers u).mean (E.census u) p)
      MeasureTheory.volume t₀ t := by
    simp only [hgain]
    exact (hinflow p t ht).add (E.intervalIntegrable_expectedTotal ht fun i => hrelease i p t ht)
  have hμ : IntervalIntegrable (fun u => lp.loss (E.drivers u).mean (E.census u) p)
      MeasureTheory.volume t₀ t := by
    simp only [hloss]
    exact (hdecay p t ht).add (E.intervalIntegrable_expectedTotal ht fun i => huptake i p t ht)
  obtain ⟨hint, heq⟩ := relaxation_eq (R₀ := R₀ t₀ p) ha hμ
  have hcongr : ∀ u ∈ Set.uIoc t₀ t, _ := fun u hu =>
    (hrate u (by rw [Set.uIoc_of_le ht] at hu; exact hu.1.le)).symm
  refine ⟨hint.congr hcongr, ?_⟩
  rw [hpools t ht, heq, hpools t₀ le_rfl, relaxation_self]
  refine congrArg (R₀ t₀ p + ·) (intervalIntegral.integral_congr fun u hu => ?_)
  rw [Set.uIcc_of_le ht] at hu
  exact (hrate u hu.1).symm

end LinearPools
