module

public import GELL.Ecology.Community
public import GELL.Genetics.Quantitative.Development

@[expose] public section

/-!
# Ecosystems

An ecosystem is a community and its abiotic environment (Tansley 1935; Chapin et al. 2011). The
abiotic environment has two kinds of variables.
* *Drivers* `K` (temperature, precipitation, ...), which individuals do not affect. At each time
  they have a distribution among individuals (`AbioticDistribution`, a mean and a standard
  deviation for each driver), and each individual experiences its own draw from it.
* *Pools* `P` (resources, soil nutrients, chemistry, ...), which individuals change: they take
  resources, excrete, change the soil. The pools change at the rate of their supply plus the
  impacts of the individuals, each counted with the probability that it is alive
  (`Ecosystem.FollowsPools`). A pool that no individual affects follows its supply alone
  (`Ecosystem.pools_of_isUnaffected`): Hutchinson's (1978) distinction between scenopoetic and
  bionomic axes becomes a property of the dynamics.

At each time, an ecosystem gives each individual its environment (`Ecosystem.environment`): the
drivers it draws, the pools, and the other individuals with their species, probability of being
alive and traits.

**Development.** A genome develops into a life history by reading the environment the individual
meets at each age (`LifeHistoryProgram`, in `GELL.Ecology.LifeHistory`). An ecosystem is developed
when every individual has the life history its genome develops in the environment it meets
(`Ecosystem.IsDeveloped`). Since the environment includes the others, this is a fixed point,
which may not exist or be unique. When development responds with a delay, as responses that take
time do, the past determines it: there is nothing to solve
(`Ecosystem.lifeHistories_eq_of_respondsWithDelay`). When
development ignores the others, each life history is what the genome develops in the abiotic
environment alone (`Ecosystem.lifeHistory_eq_of_ignoresOthers`).

**Not covered yet.**
* The draws are given, not random: averaging over random draws is left for later, as are drivers
  with other distributions than location and scale (exponential, gamma, ...).
* Space. A spatial ecosystem would give each individual a position in two or three dimensions,
  make the abiotic variables fields over that space, and let the others act according to their
  distance. For many species the large-scale features of an ecosystem matter more than the exact
  position of an individual, so for now each driver has a distribution among individuals.
* Births: the genomes and times of birth of new individuals are given, not yet produced by the
  individuals of the ecosystem (`GELL.Genetics.Population.Offspring` covers offspring genomes).

## References

* Chapin, F. S. III, Matson, P. A. & Vitousek, P. M. (2011). *Principles of Terrestrial Ecosystem
  Ecology* (2nd ed.). Springer.
* Hutchinson, G. E. (1978). *An Introduction to Population Ecology*. Yale University Press.
* Tansley, A. G. (1935). The use and abuse of vegetational concepts and terms. *Ecology* 16,
  284–307.
-/

/-! ## The abiotic environment -/

/-- The distribution of drivers `K → ℝ` (temperature, precipitation, ...) among the individuals of
    an ecosystem, given by the mean and the standard deviation of each driver. -/
structure AbioticDistribution (K : Type*) where
  /-- The mean of each driver: the large-scale conditions of the ecosystem. -/
  mean : K → ℝ
  /-- The standard deviation of each driver among individuals. -/
  sd : K → ℝ

namespace AbioticDistribution

variable {K : Type*}

/-- The conditions of an individual whose draw is `u`, in standard deviations from the mean:
    `mean + sd · u`. -/
def conditions (α : AbioticDistribution K) (u : K → ℝ) : K → ℝ :=
  fun k => α.mean k + α.sd k * u k

end AbioticDistribution

/-! ## The ecosystem -/

/-- An ecosystem: a community and its abiotic environment, the distribution of the drivers among
    individuals, the draw of each individual, and the level of each pool, at every time. -/
structure Ecosystem (S : Type*) (G : S → Type*) (K P D : Type*) (ι : Type*) extends
    Community S G D ι where
  /-- The distribution of the drivers among individuals at each time. -/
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

variable [Fintype ι] [DecidableEq ι]

/-- The environment of individual `i` at time `t`. -/
noncomputable def environment (i : ι) (t : Time) : Environment S K P D :=
  ⟨E.driversOf i t, E.pools t, E.others i t⟩

/-- The environment of individual `i` at each of its ages. -/
noncomputable def environmentByAge (i : ι) : Age → Environment S K P D :=
  fun a => E.environment i ((E i).birth + a)

end Ecosystem

/-! ## Development of life histories -/

namespace Ecosystem

variable [Fintype ι] [DecidableEq ι]

/-- An ecosystem is developed when every individual has the life history its genome develops in
    the environment it meets. Since the environment includes the others, this is a fixed point. -/
def IsDeveloped (dev : LifeHistoryProgram S G K P D) (E : Ecosystem S G K P D ι) : Prop :=
  ∀ i, (E i).lifeHistory = dev (E i).species (E i).genome (E.environmentByAge i)

/-- When development ignores the other individuals, there is nothing to solve: in a developed
    ecosystem, each life history is what the genome develops in the abiotic environment alone,
    the drivers its individual draws and the pools. -/
theorem lifeHistory_eq_of_ignoresOthers {dev : LifeHistoryProgram S G K P D}
    (hdev : dev.IgnoresOthers) {E : Ecosystem S G K P D ι} (hE : E.IsDeveloped dev) (i : ι) :
    (E i).lifeHistory = dev (E i).species (E i).genome
      (fun a => ⟨E.driversOf i ((E i).birth + a), E.pools ((E i).birth + a), 0⟩) := by
  rw [hE i]
  exact hdev _ _ _ _ fun _ => ⟨rfl, rfl⟩

variable (E : Ecosystem S G K P D ι)

/-- The ecosystem with the life histories `h`: the same individuals, born at the same times, in
    the same abiotic environment, with other life histories. -/
def withLifeHistories (h : ι → LifeHistory D) : Ecosystem S G K P D ι :=
  { E with individual := fun i => { E i with lifeHistory := h i } }

/-- What the others perceive of each individual at time `t`: the probability that it is alive and
    its trait vector. -/
noncomputable def perceived (t : Time) (j : ι) : ℝ × (D → ℝ) :=
  ((E j).aliveProb t, (E j).traitsAt t)

/-- The environment of individual `i` at time `t` when the individuals are perceived as `x`. -/
noncomputable def environmentFrom (x : ι → ℝ × (D → ℝ)) (i : ι) (t : Time) :
    Environment S K P D :=
  ⟨E.driversOf i t, E.pools t, (Finset.univ.erase i).val.map fun j => ((E j).species, x j)⟩

/-- Development over time: what each individual is perceived as at time `t` when every individual
    develops in the environment that the trajectory `x` makes. -/
noncomputable def developOverTime (dev : LifeHistoryProgram S G K P D)
    (x : Time → ι → ℝ × (D → ℝ)) (t : Time) (j : ι) : ℝ × (D → ℝ) :=
  ((if (E j).birth ≤ t then
      (dev (E j).species (E j).genome fun a =>
        E.environmentFrom (x ((E j).birth + a)) j ((E j).birth + a)).survival (t - (E j).birth)
    else 0),
    (dev (E j).species (E j).genome fun a =>
      E.environmentFrom (x ((E j).birth + a)) j ((E j).birth + a)).traits (t - (E j).birth))

/-- In a developed ecosystem, what the individuals are perceived as is a fixed point of development
    over time. -/
theorem developOverTime_perceived {dev : LifeHistoryProgram S G K P D} {h : ι → LifeHistory D}
    (hh : (E.withLifeHistories h).IsDeveloped dev) :
    E.developOverTime dev (E.withLifeHistories h).perceived =
      (E.withLifeHistories h).perceived := by
  funext t j
  have hj : dev (E j).species (E j).genome (fun a =>
      E.environmentFrom ((E.withLifeHistories h).perceived ((E j).birth + a)) j
        ((E j).birth + a)) = h j :=
    (hh j).symm
  simp only [developOverTime, hj]
  rfl

/-- Development over time responds with the delay of development. -/
theorem respondsWithDelay_developOverTime {dev : LifeHistoryProgram S G K P D} {δ : ℝ}
    (hdev : dev.RespondsWithDelay δ) : RespondsWithDelay (E.developOverTime dev) δ := by
  intro x y t hxy
  funext j
  obtain ⟨hs, htr, -⟩ := hdev (E j).species (E j).genome
    (fun a => E.environmentFrom (x ((E j).birth + a)) j ((E j).birth + a))
    (fun a => E.environmentFrom (y ((E j).birth + a)) j ((E j).birth + a)) (t - (E j).birth)
    fun b hb => by
      show E.environmentFrom (x ((E j).birth + b)) j ((E j).birth + b) =
        E.environmentFrom (y ((E j).birth + b)) j ((E j).birth + b)
      rw [hxy _ (by linarith)]
  simp only [developOverTime, hs, htr]

/-- The past determines an ecosystem whose development responds with a delay: two developed
    ecosystems with the same individuals and abiotic environment, in which every individual is
    equally likely to be alive and has the same traits up to some time, have the same life
    histories. There is no simultaneous fixed point to solve. Without a delay, the life
    histories of interacting individuals may not exist or may not be unique
    (`developmentalEquilibrium_may_not_exist`, `developmentalEquilibrium_may_not_be_unique`). -/
theorem lifeHistories_eq_of_respondsWithDelay {dev : LifeHistoryProgram S G K P D} {δ : ℝ}
    (hδ : 0 < δ) (hdev : dev.RespondsWithDelay δ) {h h' : ι → LifeHistory D}
    (hh : (E.withLifeHistories h).IsDeveloped dev) (hh' : (E.withLifeHistories h').IsDeveloped dev)
    {t₀ : Time}
    (hpast : ∀ t ≤ t₀, (E.withLifeHistories h).perceived t = (E.withLifeHistories h').perceived t) :
    h = h' := by
  have hx := _root_.eq_of_respondsWithDelay hδ (E.respondsWithDelay_developOverTime hdev)
    (E.developOverTime_perceived hh) (E.developOverTime_perceived hh') hpast
  funext i
  have hi : h i = dev (E i).species (E i).genome (fun a =>
      E.environmentFrom ((E.withLifeHistories h).perceived ((E i).birth + a)) i
        ((E i).birth + a)) := hh i
  have hi' : h' i = dev (E i).species (E i).genome (fun a =>
      E.environmentFrom ((E.withLifeHistories h').perceived ((E i).birth + a)) i
        ((E i).birth + a)) := hh' i
  rw [hi, hi', hx]

end Ecosystem

/-! ## Pools and impacts -/

/-- How the pools change: their supply (inflow, decay, regeneration) given the pool levels and the
    mean drivers, and the impact of an individual of species `s` with traits `z`, the rate at which
    it changes each pool (negative when it takes from the pool). -/
structure PoolDynamics (S K P D : Type*) where
  /-- The rate of change of the pools without individuals. -/
  supply : (P → ℝ) → (K → ℝ) → P → ℝ
  /-- The rate at which an individual changes each pool. -/
  impact : S → (D → ℝ) → P → ℝ

/-- A pool that no individual affects, which behaves as a driver. -/
def PoolDynamics.IsUnaffected (pd : PoolDynamics S K P D) (p : P) : Prop :=
  ∀ s z, pd.impact s z p = 0

namespace Ecosystem

variable (E : Ecosystem S G K P D ι) [Fintype ι]

/-- The expected rate at which the individuals change pool `p` at time `t`: each counts with the
    probability that it is alive. -/
noncomputable def totalImpact (pd : PoolDynamics S K P D) (t : Time) (p : P) : ℝ :=
  ∑ i, (E i).aliveProb t * pd.impact (E i).species ((E i).traitsAt t) p

/-- The pools follow their dynamics from time `t₀`: each level is its level at `t₀` plus the
    accumulated supply and impacts. -/
def FollowsPools (pd : PoolDynamics S K P D) (t₀ : Time) : Prop :=
  ∀ t p, E.pools t p =
    E.pools t₀ p + ∫ u in t₀..t, (pd.supply (E.pools u) (E.drivers u).mean p + E.totalImpact pd u p)

theorem totalImpact_of_isUnaffected {pd : PoolDynamics S K P D} {p : P}
    (hp : pd.IsUnaffected p) (t : Time) : E.totalImpact pd t p = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [hp, mul_zero]

/-- A pool that no individual affects follows its supply alone. -/
theorem pools_of_isUnaffected {pd : PoolDynamics S K P D} {t₀ : Time} (h : E.FollowsPools pd t₀)
    {p : P} (hp : pd.IsUnaffected p) (t : Time) :
    E.pools t p = E.pools t₀ p + ∫ u in t₀..t, pd.supply (E.pools u) (E.drivers u).mean p := by
  rw [h t p]
  simp [E.totalImpact_of_isUnaffected hp]

end Ecosystem
