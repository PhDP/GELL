module

public import GELL.Ecology.Stability.Ladder
public import GELL.Ecology.Realization
public import GELL.Genetics.Quantitative.Development

@[expose] public section

/-!
# Sensitivities that development produces

The structures of sensitivities of the stability ladder (`GELL.Ecology.Stability.Ladder`) are
produced here by development, in the ecosystem itself. The results are about traits: those of the
individuals alive, which respond to each other. Who is alive changes with time, but does not
respond (`Ecosystem.HasFixedSurvival`), and nothing is said of the number of individuals.

**Who counts.** An individual responds to the others that are alive: every other individual counts
with the probability that it is alive, so that those not yet born and the dead do not count
(`LifeHistoryProgram.responseToOthers`). The number of individuals in the thresholds below is the
expected number alive when the response was made (`Ecosystem.partnersAlive`), not the size of the
family, and the sensitivities change with time as individuals are born and die
(`Ecosystem.responseSensitivity`). Each individual has its own program, so the results hold for
the realizations of an ecosystem, in which everyone is alive or not
(`LifeHistoryProgram.realize_responseToOthers`, `Ecosystem.onlyAlive_livingAt_realize`).

**Perturbations.** A perturbation changes the traits in the history of the ecosystem up to a time
`t₀`, by any amount. After `t₀` development produces the rest: every history has one continuation
(`Ecosystem.Continues`, `Ecosystem.exists_continues`), and a developed ecosystem continues its own
(`Ecosystem.continues_perceived`). Stability is whether the continuations converge, among those
alive.

**One rule, the rungs of the ladder.** A response rule (`ResponseRule`) holds the value an
individual develops by itself, a sensitivity read from the genome and the drivers drawn, a
division of the response among the partners alive, how much each species responds to each
species, and how much each trait responds to each trait of the others. When the sensitivities
contract at rate `r ≤ 1` at every time (`Ecosystem.Contracts`), a perturbation never grows
(`Ecosystem.dist_le_of_contracts`), and when `r < 1` it is forgotten
(`Ecosystem.eventually_dist_le_of_contracts`). It is enough that, for everyone alive,
`strength * channels * partners alive ≤ r` (`Ecosystem.contracts_of_le`).
* *Identical individuals*: the sensitivity to each other individual alive is the same
  (`Ecosystem.responseSensitivity_toSum`), and the rate is `|κ|` times the number of others. This is
  exact: a perturbation of any size `ε`, whatever the state of the ecosystem, becomes
  `(|κ| (N - 1))ⁿ ε` after `n` delays (`Ecosystem.exists_dist_eq_sumResponse`). Once
  `|κ| (N - 1) ≥ 1` it is never forgotten, whatever the sign of the response
  (`Ecosystem.exists_not_converging_sumResponse`).
* *Budgets*: responding to the mean of the others alive gives the rate `|κ|`, whatever their
  number (`Ecosystem.contracts_toMean`).
* *Variation in sensitivity and effect*: among individuals that respond and are responded to more
  or less, the rate is `r` as soon as a sum over those alive is at most `1`
  (`Ecosystem.contracts_of_sum_le`), and for a given mean, identical individuals are the least
  stable (`Ecosystem.contracts_of_mean`).
* *Environmental variance*: the sensitivity is read from the drivers drawn, so the strength of the
  response varies among individuals and through time. It never destabilizes when plasticity is
  concave (`Ecosystem.OnlyAlive.contracts_of_concaveOn`), and can when it is convex
  (`Ecosystem.exists_not_converging_of_convexPlasticity`).
* *Compartments*: species that do not respond to each other are not partners
  (`Ecosystem.responseSensitivity_within`), and only the partners alive count
  (`Ecosystem.OnlyAlive.partnersAlive_within`). Classes here are sets of species, since individuals
  do not perceive the age or stage of the others.
* *Channels*: traits that respond to all the traits of the others multiply the rate by the number
  of traits (`Ecosystem.responseSensitivity_channels`).
* *Pools*: see `GELL.Ecology.Stability.Pools`.

**Interacting phenotypes.** The static model `z = c + Ψ z̄₋ᵢ` (Moore, Brodie & Wolf 1997) is the
rule `ResponseRule.social` without its delay. Trajectories whose traits no longer change sit at
its equilibrium (`Ecosystem.isDevelopmentalEquilibrium_of_constant_traits`), and when `Ψ`
contracts the delayed dynamics converge to it (`Ecosystem.tendsto_dist_socialEquilibrium`), as
long as the same individuals are alive.

## References

* Moore, A. J., Brodie, E. D. III & Wolf, J. B. (1997). Interacting phenotypes and the
  evolutionary process: I. Direct and indirect genetic effects of social interactions.
  *Evolution* 51, 1352–1362.
-/

open Trajectory Filter Topology

variable {S K P D ι : Type*} {G : S → Type*}

/-! ## Rules of response -/

/-- How the traits of an individual respond to the other individuals. -/
structure ResponseRule (S : Type*) (G : S → Type*) (K D : Type*) where
  /-- The value of each trait that the individual develops by itself, read from its genome and
      the drivers it draws: its norm of reaction, to which the response to the others is
      added. -/
  own : (s : S) → G s → (K → ℝ) → D → ℝ
  /-- The sensitivity of the individual, read from its genome and the drivers it draws: a norm of
      reaction. -/
  sensitivity : (s : S) → G s → (K → ℝ) → ℝ
  /-- How the response is divided: a factor read from the expected number of partners alive, `1`
      to respond to their sum and `1 / n` to respond to their mean. -/
  division : ℝ → ℝ
  /-- How much an individual of the first species responds to an individual of the second: `0`
      for species that are not partners. -/
  partner : S → S → ℝ
  /-- How much each trait responds to each trait of the others. -/
  channel : Matrix D D ℝ

namespace ResponseRule

/-- The expected number of partners alive in an environment, for an individual of species `s`:
    every other individual counts with the probability that it is alive, times how much `s`
    responds to its species. -/
def partners (R : ResponseRule S G K D) (s : S) (e : Environment S K P D) : ℝ :=
  (e.others.map fun o => o.2.1 * R.partner s o.1).sum

/-- Respond to the summed traits of all the others alive: `own` is what the individual develops by
    itself, `κ` its sensitivity, and `Ψ d d'` the effect of the others' trait `d'` on trait `d`.
    With `Ψ = 1`, each trait responds to the same trait of the others. -/
def toSum (own : (s : S) → G s → (K → ℝ) → D → ℝ) (κ : (s : S) → G s → (K → ℝ) → ℝ)
    (Ψ : Matrix D D ℝ) : ResponseRule S G K D :=
  ⟨own, κ, fun _ => 1, fun _ _ => 1, Ψ⟩

/-- Respond to the mean trait vector of the others alive: the response is divided among them. -/
noncomputable def toMean (own : (s : S) → G s → (K → ℝ) → D → ℝ)
    (κ : (s : S) → G s → (K → ℝ) → ℝ) (Ψ : Matrix D D ℝ) : ResponseRule S G K D :=
  ⟨own, κ, fun n => 1 / n, fun _ _ => 1, Ψ⟩

/-- The rule of linear interacting phenotypes (Moore, Brodie & Wolf 1997): the individual's own
    value, plus the response `Ψ` to the mean trait vector of the others alive. -/
noncomputable def social (own : (s : S) → G s → (K → ℝ) → D → ℝ) (Ψ : Matrix D D ℝ) :
    ResponseRule S G K D :=
  toMean own (fun _ _ _ => 1) Ψ

/-- The same rule, when only species of the same class are partners, such as species that share a
    niche. -/
def within {κ : Type*} [DecidableEq κ] (R : ResponseRule S G K D) (c : S → κ) :
    ResponseRule S G K D :=
  { R with partner := fun s s' => if c s = c s' then R.partner s s' else 0 }

end ResponseRule

namespace LifeHistoryProgram

/-- Development in which every trait responds, with delay `δ`, to the others alive, by the rule
    `R`. At age `a`, each trait is the individual's own value, plus the sensitivity read from the
    genome and the drivers drawn at age `a - δ`, times the division factor for the partners alive
    then, times the sum, over the others met then, of the probability that they are alive, times
    how much their species is a partner, times their traits weighted by the channels. Survival and
    reproduction are those of `base`. -/
noncomputable def responseToOthers [Fintype D] (base : LifeHistoryProgram S G K P D)
    (R : ResponseRule S G K D) (δ : ℝ) : LifeHistoryProgram S G K P D :=
  fun s g σ => { base s g σ with
    traits := fun a d =>
      R.own s g (σ (a - δ)).drivers d +
        R.sensitivity s g (σ (a - δ)).drivers * R.division (R.partners s (σ (a - δ))) *
          ((σ (a - δ)).others.map fun o =>
            o.2.1 * (R.partner s o.1 * ∑ d', R.channel d d' * o.2.2 d')).sum }

/-- Responding to the others with a delay responds with that delay, when the rest of development
    does. -/
theorem respondsWithDelay_responseToOthers [Fintype D] {base : LifeHistoryProgram S G K P D}
    {δ : ℝ} (hbase : base.RespondsWithDelay δ) (R : ResponseRule S G K D) :
    (base.responseToOthers R δ).RespondsWithDelay δ := by
  intro s g σ σ' a hσ
  obtain ⟨hs, -, hr⟩ := hbase s g σ σ' a hσ
  refine ⟨hs, ?_, hr⟩
  funext d
  simp only [responseToOthers, hσ (a - δ) le_rfl]

/-- Drawing the lives of individuals that respond to the others draws the lives of `base`: their
    traits respond in the same way, to those who are alive. -/
theorem realize_responseToOthers [Fintype D] (base : LifeHistoryProgram S G K P D)
    (R : ResponseRule S G K D) (δ : ℝ) (ω : Chance → Draw) :
    (base.responseToOthers R δ).realize ω = (base.realize ω).responseToOthers R δ :=
  rfl

end LifeHistoryProgram

namespace Ecosystem

variable (E : Ecosystem S G K P D ι) (base : ι → LifeHistoryProgram S G K P D)

/-! ## Who is alive -/

/-- The probability that individual `j` is alive at time `t` when it develops by its program in its
    abiotic environment. When nobody's survival depends on the others, it is the probability that
    `j` is alive whatever the others do. -/
noncomputable def aliveIn (t : Time) (j : ι) : ℝ :=
  (base j (E j).species (E j).genome (E.abioticByAge j)).survival.alive (t - (E j).birth)

/-- A probability of being alive is never negative. -/
theorem aliveIn_nonneg (t : Time) (j : ι) : 0 ≤ E.aliveIn base t j :=
  Survival.alive_nonneg _ _

/-- A probability of being alive is never above `1`. -/
theorem aliveIn_le_one (t : Time) (j : ι) : E.aliveIn base t j ≤ 1 :=
  Survival.alive_le_one _ _

/-- Nobody is alive before birth. -/
theorem birth_le_of_aliveIn_pos {t : Time} {j : ι} (h : 0 < E.aliveIn base t j) :
    (E j).birth ≤ t := by
  by_contra hlt
  rw [aliveIn, Survival.alive_of_neg _ (by linarith)] at h
  exact lt_irrefl _ h

/-- In a realization, an individual is alive or not: it is when its draw is at most the probability
    that it is alive. -/
theorem aliveIn_realize (ω : ι → Chance → Draw) (t : Time) (j : ι) :
    E.aliveIn (fun i => (base i).realize (ω i)) t j =
      if (ω j .death : ℝ) ≤ E.aliveIn base t j then 1 else 0 :=
  Individual.aliveProb_realize
    { E j with lifeHistory := base j (E j).species (E j).genome (E.abioticByAge j) } (ω j) t

open Classical in
/-- The individuals that may be alive at time `t`. -/
noncomputable def livingAt (t : Time) : Finset ι :=
  (E.bornBy t).filter fun j => 0 < E.aliveIn base t j

/-- An individual may be alive when its probability of being alive is positive. -/
@[simp] theorem mem_livingAt {t : Time} {j : ι} :
    j ∈ E.livingAt base t ↔ 0 < E.aliveIn base t j := by
  simp only [livingAt, Finset.mem_filter, Community.mem_bornBy, and_iff_right_iff_imp]
  exact E.birth_le_of_aliveIn_pos base

/-- At time `t`, the individuals of `J` are alive for certain and nobody else is, as at any time of
    a realization for those alive. -/
def OnlyAlive (J : Finset ι) (t : Time) : Prop :=
  (∀ j ∈ J, E.aliveIn base t j = 1) ∧ ∀ j ∉ J, E.aliveIn base t j = 0

/-- In a realization, those who are alive at some time are alive for certain. -/
theorem onlyAlive_livingAt_realize (ω : ι → Chance → Draw) (t : Time) :
    E.OnlyAlive (fun i => (base i).realize (ω i))
      (E.livingAt (fun i => (base i).realize (ω i)) t) t := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> rw [mem_livingAt, E.aliveIn_realize] at hj <;>
    rw [E.aliveIn_realize] <;> split_ifs at hj ⊢ with h <;> simp_all

/-- Nobody's survival depends on the others: along every trajectory, with pools that follow `rule`,
    everyone survives as in its abiotic environment. -/
def HasFixedSurvival (rule : PoolRule S P D) : Prop :=
  ∀ x i, (E.lifeAlong base rule x i).survival =
    (base i (E i).species (E i).genome (E.abioticByAge i)).survival

variable {base}

/-- Survival is fixed when development ignores the others and the pools are given. -/
theorem hasFixedSurvival_of_ignoresOthers (h : ∀ i, (base i).IgnoresOthers) :
    E.HasFixedSurvival base (.given S D E.pools) := fun _ i =>
  congrArg LifeHistory.survival (h i _ _ _ _ fun _ => ⟨rfl, rfl⟩)

/-- Survival is fixed when it responds to the drivers only, whatever the pools do. -/
theorem hasFixedSurvival_of_followsDrivers (h : ∀ i, (base i).SurvivalFollowsDrivers)
    (rule : PoolRule S P D) : E.HasFixedSurvival base rule := fun _ i =>
  h i _ _ _ _ fun _ => rfl

/-- Responding to the others leaves survival fixed. -/
theorem HasFixedSurvival.responseToOthers [Fintype D] {E : Ecosystem S G K P D ι}
    {rule : PoolRule S P D} (h : E.HasFixedSurvival base rule) {R : ResponseRule S G K D} {δ : ℝ} :
    E.HasFixedSurvival (fun i => (base i).responseToOthers R δ) rule :=
  h

variable (base)

/-! ## Histories and their continuations -/

/-- Along the trajectory `x`, everyone is alive with the probability that its program gives: `x`
    differs from the ecosystem in traits only. -/
def SurvivesAs (x : Time → ι → ℝ × (D → ℝ)) : Prop :=
  ∀ t j, (x t j).1 = E.aliveIn base t j

/-- The trajectory `x` continues its history up to time `t₀`: everyone survives as its program says,
    and after `t₀` the traits are what development produces. The history itself can be anything,
    such as what a perturbation left. -/
structure Continues (devs : ι → LifeHistoryProgram S G K P D) (rule : PoolRule S P D) (t₀ : Time)
    (x : Time → ι → ℝ × (D → ℝ)) : Prop where
  /-- Everyone survives as its program says. -/
  survives : E.SurvivesAs devs x
  /-- After `t₀`, the trajectory is what development produces. -/
  develops : ∀ t, t₀ < t → E.develop devs rule x t = x t

variable {base} {devs : ι → LifeHistoryProgram S G K P D} {rule : PoolRule S P D}

/-- When survival is fixed, development over time gives every individual the probability of being
    alive of `Ecosystem.aliveIn`. -/
theorem develop_fst (hdevs : E.HasFixedSurvival devs rule) (x : Time → ι → ℝ × (D → ℝ))
    (t : Time) (j : ι) : (E.develop devs rule x t j).1 = E.aliveIn devs t j :=
  congrArg (fun l : Survival => l.alive (t - (E j).birth)) (hdevs x j)

/-- When survival is fixed, a trajectory that development produces after `t₀` continues its history
    as soon as everyone survives as its program says up to `t₀`. -/
theorem continues_of_le (hdevs : E.HasFixedSurvival devs rule) {x : Time → ι → ℝ × (D → ℝ)}
    {t₀ : Time} (hx : ∀ t, t₀ < t → E.develop devs rule x t = x t)
    (hxa : ∀ t ≤ t₀, ∀ j, (x t j).1 = E.aliveIn devs t j) : E.Continues devs rule t₀ x := by
  refine ⟨fun t j => ?_, hx⟩
  rcases le_or_gt t t₀ with h | h
  · exact hxa t h j
  · rw [← hx t h, E.develop_fst hdevs]

/-- **Every history has a continuation**, when survival is fixed, development responds with a delay
    and the pools follow a causal rule. -/
theorem exists_continues (hdevs : E.HasFixedSurvival devs rule) {δ : ℝ} (hδ : 0 < δ)
    (hdelay : ∀ i, (devs i).RespondsWithDelay δ) (hrule : rule.IsCausal)
    {φ : Time → ι → ℝ × (D → ℝ)} {t₀ : Time}
    (hφ : ∀ t ≤ t₀, ∀ j, (φ t j).1 = E.aliveIn devs t j) :
    ∃ x, E.Continues devs rule t₀ x ∧ ∀ t ≤ t₀, x t = φ t := by
  obtain ⟨x, ⟨hxφ, hx⟩, -⟩ :=
    E.existsUnique_perceived_of_respondsWithDelay hδ hdelay hrule φ t₀
  exact ⟨x, E.continues_of_le hdevs (fun t ht => (hx t ht).symm) fun t ht j => by
    rw [hxφ t ht, hφ t ht], hxφ⟩

/-- A developed ecosystem whose pools follow the rule continues its own history, whichever the time:
    the results below compare it with the continuations of perturbed histories. -/
theorem continues_perceived (hdevs : E.HasFixedSurvival devs rule) (hE : E.IsDevelopedBy devs)
    (hp : E.FollowsRule rule) (t₀ : Time) : E.Continues devs rule t₀ E.perceived := by
  have h : E.develop devs rule E.perceived = E.perceived :=
    E.develop_perceived (h := fun i => (E i).lifeHistory) (p := E.pools) hE hp
  exact ⟨fun t j => by rw [← h, E.develop_fst hdevs], fun t _ => congrFun h t⟩

/-! ## Responses to the others -/

section Others

variable [Fintype D] {R : ResponseRule S G K D} {δ : ℝ}

variable (base R) in
/-- The expected number of partners of individual `i` alive at time `t`: every other individual
    counts with the probability that it is alive, times how much `i`'s species responds to its
    species. -/
noncomputable def partnersAlive (t : Time) (i : ι) : ℝ :=
  ∑ k ∈ E.othersBornBy i t, E.aliveIn base t k * R.partner (E i).species (E k).species

/-- **Traits that respond to the others.** The traits that development over time gives when traits
    respond to the others by `R`. -/
theorem develop_responseToOthers_snd {x : Time → ι → ℝ × (D → ℝ)} (hx : E.SurvivesAs base x)
    (R : ResponseRule S G K D) (δ : ℝ) (rule : PoolRule S P D) (t : Time) (i : ι) (d : D) :
    (E.develop (fun i => (base i).responseToOthers R δ) rule x t i).2 d =
      R.own (E i).species (E i).genome (E.driversOf i (t - δ)) d +
        R.sensitivity (E i).species (E i).genome (E.driversOf i (t - δ)) *
          R.division (E.partnersAlive base R (t - δ) i) *
          ∑ k ∈ E.othersBornBy i (t - δ), E.aliveIn base (t - δ) k *
            (R.partner (E i).species (E k).species *
              ∑ d', R.channel d d' * (x (t - δ) k).2 d') := by
  have htime : (E i).birth + (t - (E i).birth - δ) = t - δ := by ring
  have hx0 : ∀ j, 0 ≤ (x (t - δ) j).1 := fun j => by
    rw [hx]
    exact E.aliveIn_nonneg base _ _
  simp only [develop, lifeAlong, LifeHistoryProgram.responseToOthers, ResponseRule.partners,
    htime]
  rw [E.sum_map_others_environmentAlong rule i hx0 (f := fun o =>
      o.2.1 * R.partner (E i).species o.1) (fun _ _ => zero_mul _),
    E.sum_map_others_environmentAlong rule i hx0 (f := fun o => o.2.1 *
      (R.partner (E i).species o.1 * ∑ d', R.channel d d' * o.2.2 d')) (fun _ _ => zero_mul _)]
  simp only [hx _ _]
  rfl

variable (base R) in
/-- The strength of the response of individual `i` to what it meets at time `t`: the magnitude of
    its sensitivity, read from its genome and the drivers it draws then, times the division
    factor for the partners alive then. -/
noncomputable def responseStrength (t : Time) (i : ι) : ℝ :=
  |R.sensitivity (E i).species (E i).genome (E.driversOf i t) *
    R.division (E.partnersAlive base R t i)|

open Classical in
variable (base R) in
/-- The sensitivity of individual `i` to individual `j`, for what `i` meets at time `t`, when each
    trait responds to the traits of another with total magnitude at most `m`: the strength of
    `i`'s response, times the probability that `j` is alive and how much it is a partner. -/
noncomputable def responseSensitivity (m : ℝ) (t : Time) (i j : ι) : ℝ :=
  if i = j then 0 else
    E.responseStrength base R t i *
      (E.aliveIn base t j * R.partner (E i).species (E j).species) * m

omit [Fintype D] in
/-- The sensitivities of an individual, weighted: its strength, the channels, and the weighted
    sum over its partners alive. -/
theorem sum_responseSensitivity_mul (R : ResponseRule S G K D) (m : ℝ) (t : Time) (i : ι)
    (c : ι → ℝ) :
    ∑ j ∈ E.livingAt base t, E.responseSensitivity base R m t i j * c j =
      E.responseStrength base R t i * m * ∑ k ∈ E.othersBornBy i t,
        E.aliveIn base t k * R.partner (E i).species (E k).species * c k := by
  have h₁ : ∑ j ∈ E.livingAt base t, E.responseSensitivity base R m t i j * c j =
      ∑ j ∈ E.bornBy t, E.responseSensitivity base R m t i j * c j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have h0 : E.aliveIn base t j = 0 :=
      le_antisymm (not_lt.mp ((E.mem_livingAt base).not.mp hj)) (E.aliveIn_nonneg base t j)
    simp [responseSensitivity, h0]
  have h₂ : ∑ j ∈ E.othersBornBy i t, E.responseSensitivity base R m t i j * c j =
      ∑ j ∈ E.bornBy t, E.responseSensitivity base R m t i j * c j := by
    refine Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_
    · exact E.mem_bornBy.mpr (E.mem_othersBornBy.mp hj).2
    · have hij : j = i := by
        by_contra h
        exact hj' (E.mem_othersBornBy.mpr ⟨h, E.mem_bornBy.mp hj⟩)
      simp [responseSensitivity, hij]
  rw [h₁, ← h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [responseSensitivity, ite_eq_right (E.mem_othersBornBy.mp hk).1.symm]
  ring

/-- **Development produces sensitivities.** When survival is fixed and traits respond to the others
    alive by the rule `R`, with partners weighted nonnegatively and channels of total magnitude at
    most `m`, development over time has the sensitivities `Ecosystem.responseSensitivity` to those
    alive one delay earlier, among trajectories in which everyone survives as its program says. -/
theorem hasSensitivityOn_responseToOthers [Nonempty D] (hbase : E.HasFixedSurvival base rule)
    (hpartner : ∀ s s', 0 ≤ R.partner s s') {m : ℝ} (hm : ∀ d, ∑ d', |R.channel d d'| ≤ m)
    (δ : ℝ) :
    HasSensitivityOn (fun x y => E.SurvivesAs base x ∧ E.SurvivesAs base y)
      (E.develop (fun i => (base i).responseToOthers R δ) rule)
      (fun t => E.livingAt base (t - δ)) (fun t => E.responseSensitivity base R m (t - δ))
      δ δ := by
  rintro x y ⟨hxa, hya⟩ t c hc i
  have hm0 : 0 ≤ m := by
    obtain ⟨d⟩ := ‹Nonempty D›
    exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hm d)
  rw [E.sum_responseSensitivity_mul]
  -- What individual `k` contributes to the difference.
  have hterm : ∀ k, 0 ≤ E.aliveIn base (t - δ) k *
        R.partner (E i).species (E k).species * c k ∧
      ∀ d, |E.aliveIn base (t - δ) k * (R.partner (E i).species (E k).species *
          ∑ d', R.channel d d' * (x (t - δ) k).2 d') -
        E.aliveIn base (t - δ) k * (R.partner (E i).species (E k).species *
          ∑ d', R.channel d d' * (y (t - δ) k).2 d')| ≤
        m * (E.aliveIn base (t - δ) k * R.partner (E i).species (E k).species * c k) := by
    intro k
    rcases (E.aliveIn_nonneg base (t - δ) k).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hk := hc k ((E.mem_livingAt base).mpr hpos) (t - δ) le_rfl le_rfl
    have hw := mul_nonneg hpos.le (hpartner (E i).species (E k).species)
    refine ⟨mul_nonneg hw (dist_nonneg.trans hk), fun d => ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw, ← Finset.sum_sub_distrib,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hw
    calc |∑ d', (R.channel d d' * (x (t - δ) k).2 d' - R.channel d d' * (y (t - δ) k).2 d')|
        ≤ ∑ d', |R.channel d d'| * c k := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d' _ => ?_)
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact ((dist_le_pi_dist (x (t - δ) k).2 (y (t - δ) k).2 d').trans
            (le_max_right _ _)).trans hk
      _ ≤ m * c k := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hm d) (dist_nonneg.trans hk)
  have hbound : 0 ≤ E.responseStrength base R (t - δ) i * m * ∑ k ∈ E.othersBornBy i (t - δ),
      E.aliveIn base (t - δ) k * R.partner (E i).species (E k).species * c k :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hm0) (Finset.sum_nonneg fun k _ => (hterm k).1)
  rw [Prod.dist_eq]
  refine max_le ?_ ((dist_pi_le_iff hbound).mpr fun d => ?_)
  · rw [E.develop_fst hbase.responseToOthers, E.develop_fst hbase.responseToOthers, dist_self]
    exact hbound
  · rw [E.develop_responseToOthers_snd hxa, E.develop_responseToOthers_snd hya, Real.dist_eq,
      add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hterm k).2 d)

/-! ## Forgetting a perturbation -/

variable (base R) in
/-- For what the individuals meet at time `t`, their sensitivities contract the weights `v` at rate
    `r`: the weighted sum of the sensitivities of each individual that will be alive to develop its
    response, one delay later, is at most `r` times its own weight. -/
def Contracts (m δ : ℝ) (v : ι → ℝ) (r : ℝ) (t : Time) : Prop :=
  ∀ i, 0 < E.aliveIn base (t + δ) i →
    ∑ j ∈ E.livingAt base t, E.responseSensitivity base R m t i j * v j ≤ r * v i

/-- **Perturbations of the traits fade.** Take two histories up to a time `t₀`, continued by
    development, with traits that respond to the others alive by the rule `R`. As long as the
    sensitivities contract nonnegative weights `v` at rate `r ≤ 1`, up to time `T`, histories that
    differ by at most `B * v i` over the delay before `t₀` have continuations that never differ by
    more, and that differ by at most `r ^ n * B * v i` after `n` delays. Only the individuals alive
    are compared, at each time. -/
theorem dist_le_of_contracts [Nonempty D] (hbase : E.HasFixedSurvival base rule)
    (hpartner : ∀ s s', 0 ≤ R.partner s s') {m : ℝ} (hm : ∀ d, ∑ d', |R.channel d d'| ≤ m)
    (hδ : 0 < δ) {v : ι → ℝ} (hv0 : ∀ i, 0 ≤ v i) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {t₀ T : Time} (hv : ∀ t, t₀ - δ < t → t ≤ T - δ → E.Contracts base R m δ v r t)
    {x y : Time → ι → ℝ × (D → ℝ)}
    (hx : E.Continues (fun i => (base i).responseToOthers R δ) rule t₀ x)
    (hy : E.Continues (fun i => (base i).responseToOthers R δ) rule t₀ y) {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ ≤ t → t ≤ t₀ → ∀ i, 0 < E.aliveIn base t i →
      dist (x t i) (y t i) ≤ B * v i) :
    ∀ n : ℕ, ∀ t, t₀ + n * δ ≤ t → t ≤ T → ∀ i, 0 < E.aliveIn base t i →
      dist (x t i) (y t i) ≤ r ^ n * B * v i :=
  dist_le_of_hasSensitivityOn (A := fun t => {i | 0 < E.aliveIn base t i})
    (E.hasSensitivityOn_responseToOthers hbase hpartner hm δ) hδ hδ hv0 hr hr1
    (fun t _ _ j hj s h₁ h₂ => by
      rw [le_antisymm h₂ h₁]
      exact (E.mem_livingAt base).mp hj)
    (fun t h₁ h₂ i hi => hv (t - δ) (by linarith) (by linarith) i (by
      rw [sub_add_cancel]
      exact hi))
    ⟨hx.survives, hy.survives⟩ (fun t h _ => hx.develops t h) (fun t h _ => hy.develops t h) hB
    hpast

/-- **Perturbations of the traits are forgotten.** When the sensitivities contract nonnegative
    weights at a rate `r < 1` at all times after `t₀ - δ`, the difference between the continuations
    of two histories ends up below any `ε > 0`, in units of the weights, among those alive, however
    many individuals are born and die meanwhile. -/
theorem eventually_dist_le_of_contracts [Nonempty D] (hbase : E.HasFixedSurvival base rule)
    (hpartner : ∀ s s', 0 ≤ R.partner s s') {m : ℝ} (hm : ∀ d, ∑ d', |R.channel d d'| ≤ m)
    (hδ : 0 < δ) {v : ι → ℝ} (hv0 : ∀ i, 0 ≤ v i) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {t₀ : Time}
    (hv : ∀ t, t₀ - δ < t → E.Contracts base R m δ v r t) {x y : Time → ι → ℝ × (D → ℝ)}
    (hx : E.Continues (fun i => (base i).responseToOthers R δ) rule t₀ x)
    (hy : E.Continues (fun i => (base i).responseToOthers R δ) rule t₀ y) {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ ≤ t → t ≤ t₀ → ∀ i, 0 < E.aliveIn base t i →
      dist (x t i) (y t i) ≤ B * v i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i, 0 < E.aliveIn base t i → dist (x t i) (y t i) ≤ ε * v i :=
  eventually_dist_le_of_hasSensitivityOn (A := fun t => {i | 0 < E.aliveIn base t i})
    (E.hasSensitivityOn_responseToOthers hbase hpartner hm δ) hδ hδ hv0 hr hr1
    (fun t _ j hj s h₁ h₂ => by
      rw [le_antisymm h₂ h₁]
      exact (E.mem_livingAt base).mp hj)
    (fun t h i hi => hv (t - δ) (by linarith) i (by
      rw [sub_add_cancel]
      exact hi))
    ⟨hx.survives, hy.survives⟩ hx.develops hy.develops hB hpast hε

omit [Fintype D] in
/-- **The rate, from the partners alive.** The sensitivities contract uniform weights at rate `r`
    when, for every individual, the strength of its response times the channels times the expected
    number of its partners alive is at most `r`. The number that matters is the number of partners
    alive, not the number of individuals that ever live. -/
theorem contracts_of_le {m r : ℝ} {t : Time}
    (h : ∀ i, 0 < E.aliveIn base (t + δ) i →
      E.responseStrength base R t i * m * E.partnersAlive base R t i ≤ r) :
    E.Contracts base R m δ (fun _ => 1) r t := fun i hi => by
  rw [E.sum_responseSensitivity_mul]
  simpa only [mul_one, partnersAlive] using h i hi

/-! ## The rungs of the ladder -/

/-! ### Identical individuals -/

omit [Fintype D] in
/-- When the individuals of `J` are alive for certain and nobody else is, sums over the others
    weighted by their probability of being alive are sums over the others in `J`. -/
theorem OnlyAlive.sum_aliveIn_mul [DecidableEq ι] {E : Ecosystem S G K P D ι} {J : Finset ι}
    {t : Time} (hJ : E.OnlyAlive base J t) (i : ι) (f : ι → ℝ) :
    ∑ k ∈ E.othersBornBy i t, E.aliveIn base t k * f k = ∑ k ∈ J.erase i, f k := by
  have hsub : J.erase i ⊆ E.othersBornBy i t := fun j hj => by
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact E.mem_othersBornBy.mpr ⟨hji, E.birth_le_of_aliveIn_pos base (by
      rw [hJ.1 j hj]
      exact one_pos)⟩
  rw [← Finset.sum_subset hsub fun j hj hj' => ?_]
  · exact Finset.sum_congr rfl fun j hj => by rw [hJ.1 j (Finset.mem_of_mem_erase hj), one_mul]
  · rw [hJ.2 j fun h => hj' (Finset.mem_erase.mpr ⟨(E.mem_othersBornBy.mp hj).1, h⟩), zero_mul]

/-- The size of `J` without one of its members. -/
private theorem card_erase_cast [DecidableEq ι] {J : Finset ι} {i : ι} (hi : i ∈ J) :
    ((J.erase i).card : ℝ) = J.card - 1 := by
  rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]

omit [Fintype D] in
/-- When everyone is a partner, each of `N` individuals alive has `N - 1` partners. -/
theorem OnlyAlive.partnersAlive {E : Ecosystem S G K P D ι} {J : Finset ι} {t : Time}
    (hJ : E.OnlyAlive base J t) (hR : ∀ s s', R.partner s s' = 1) {i : ι} (hi : i ∈ J) :
    E.partnersAlive base R t i = J.card - 1 := by
  classical
  rw [Ecosystem.partnersAlive, hJ.sum_aliveIn_mul]
  simp only [hR, Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_cast hi]

variable {own : (s : S) → G s → (K → ℝ) → D → ℝ} {κ : (s : S) → G s → (K → ℝ) → ℝ}
  {Ψ : Matrix D D ℝ}

omit [Fintype D] in
/-- **Rung 0: identical individuals.** Individuals that respond to the summed traits of the others
    have the same sensitivity to everyone alive: `identicalSensitivity`, with the magnitude of
    their own sensitivity times the channels `m`. -/
theorem responseSensitivity_toSum [DecidableEq ι] {t : Time} (m : ℝ) (i : ι) {j : ι}
    (hj : E.aliveIn base t j = 1) :
    E.responseSensitivity base (.toSum own κ Ψ) m t i j =
      identicalSensitivity (|κ (E i).species (E i).genome (E.driversOf i t)| * m) i j := by
  simp only [responseSensitivity, identicalSensitivity, responseStrength, ResponseRule.toSum, hj,
    mul_one]

/-! ### Budgets -/

omit [Fintype D] in
/-- **Rung 1: budgets.** Individuals that respond to the mean of the `N - 1` others alive divide
    their sensitivity among them: `identicalSensitivity` with a budget. -/
theorem OnlyAlive.responseSensitivity_toMean [DecidableEq ι] {E : Ecosystem S G K P D ι}
    {J : Finset ι} {t : Time} (hJ : E.OnlyAlive base J t) (m : ℝ) {i j : ι} (hi : i ∈ J)
    (hj : j ∈ J) :
    E.responseSensitivity base (.toMean own κ Ψ) m t i j = identicalSensitivity
      (|κ (E i).species (E i).genome (E.driversOf i t)| * m / (J.card - 1)) i j := by
  have hN : (0 : ℝ) ≤ J.card - 1 := by
    have : (1 : ℝ) ≤ J.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    linarith
  simp only [responseSensitivity, identicalSensitivity, responseStrength,
    hJ.partnersAlive (R := .toMean own κ Ψ) (fun _ _ => rfl) hi, hJ.1 j hj]
  simp only [ResponseRule.toMean, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hN), mul_one]
  split_ifs
  · rfl
  · ring

omit [Fintype D] in
/-- **Budgets.** When every trait responds to the mean traits of the others alive, so that
    individuals divide their response among those they meet, the sensitivities contract uniform
    weights at rate `r` as soon as every individual's own sensitivity, times the channels, is at
    most `r`, whatever the number of individuals. -/
theorem contracts_toMean {m r : ℝ} (hr : 0 ≤ r) {t : Time}
    (h : ∀ i, |κ (E i).species (E i).genome (E.driversOf i t)| * m ≤ r) :
    E.Contracts base (.toMean own κ Ψ) m δ (fun _ => 1) r t := by
  refine E.contracts_of_le fun i _ => ?_
  have hn : 0 ≤ E.partnersAlive base (.toMean own κ Ψ) t i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (E.aliveIn_nonneg base t k) zero_le_one
  change |κ (E i).species (E i).genome (E.driversOf i t) *
      (1 / E.partnersAlive base (.toMean own κ Ψ) t i)| * m *
    E.partnersAlive base (.toMean own κ Ψ) t i ≤ r
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hr
  · rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
    refine le_trans (le_of_eq ?_) (h i)
    field_simp

/-! ### Variation in sensitivity and effect -/

omit [Fintype D] in
/-- **Rung 2: variation.** When individuals differ in their sensitivities, set by their genomes and
    the drivers they draw, and in how much they count, set by their species and their probability
    of being alive, the sensitivities are products of a sensitivity and an effect:
    `sensitivityEffect`. -/
theorem responseSensitivity_eq_sensitivityEffect [DecidableEq ι] {p : S → ℝ}
    (hR : ∀ s s', R.partner s s' = p s') (m : ℝ) (t : Time) (i j : ι) :
    E.responseSensitivity base R m t i j = sensitivityEffect
      (fun i => E.responseStrength base R t i * m)
      (fun j => E.aliveIn base t j * p (E j).species) i j := by
  simp only [responseSensitivity, sensitivityEffect, hR]
  split_ifs
  · rfl
  · ring

omit [Fintype D] in
/-- From a structure of sensitivities and effects that contracts weights, to the individuals: `s i`
    bounds the strength of the response of individual `i`, and `e j` how much `j` counts for the
    others, nothing outside `J`. -/
private theorem contracts_of_sensitivityEffect [DecidableEq ι] {m : ℝ} {t : Time} {J : Finset ι}
    {s e : ι → ℝ} (hpartner : ∀ s s', 0 ≤ R.partner s s') (hs0 : ∀ i, 0 ≤ s i)
    (hJ : ∀ j ∉ J, e j = 0) (hs : ∀ i, E.responseStrength base R t i * m ≤ s i)
    (he : ∀ i j, E.aliveIn base t j * R.partner (E i).species (E j).species ≤ e j)
    {v : ι → ℝ} (hv0 : ∀ i, 0 ≤ v i) {r : ℝ}
    (hv : ∀ i, ∑ j ∈ J, sensitivityEffect s e i j * v j ≤ r * v i) :
    E.Contracts base R m δ v r t := by
  intro i _
  have hcount : ∀ j, 0 ≤ E.aliveIn base t j * R.partner (E i).species (E j).species := fun j =>
    mul_nonneg (E.aliveIn_nonneg base t j) (hpartner _ _)
  have he0 : ∀ j, 0 ≤ e j := fun j => (hcount j).trans (he i j)
  have hle : ∀ j, E.responseSensitivity base R m t i j ≤ sensitivityEffect s e i j := fun j => by
    simp only [responseSensitivity, sensitivityEffect]
    split_ifs
    · exact le_rfl
    · calc E.responseStrength base R t i *
            (E.aliveIn base t j * R.partner (E i).species (E j).species) * m
          = E.responseStrength base R t i * m *
            (E.aliveIn base t j * R.partner (E i).species (E j).species) := by ring
        _ ≤ s i * e j := mul_le_mul (hs i) (he i j) (hcount j) (hs0 i)
  have h0 : ∀ j, 0 ≤ sensitivityEffect s e i j * v j := fun j => by
    refine mul_nonneg ?_ (hv0 j)
    simp only [sensitivityEffect]
    split_ifs
    exacts [le_rfl, mul_nonneg (hs0 i) (he0 j)]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hv0 j)).trans ?_
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (· ∈ E.livingAt base t) J) fun j _ _ => h0 j).trans (hv i))
  rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
  refine (Finset.sum_filter_of_ne fun j _ hne => ?_).symm
  by_contra hj
  exact hne (by simp [sensitivityEffect, hJ j hj])

omit [Fintype D] in
/-- **Genome diversity: who counts.** Let `s i` bound the strength of the response of individual
    `i`, set by its genome and the drivers it draws, and `e j` bound how much `j` counts for the
    others, at most the probability that it is alive. The sensitivities contract the weights
    `s i / (r + s i e i)` at rate `r` when `∑ j, s j e j / (r + s j e j) ≤ 1` over the individuals
    `J` that count. Those that are not alive have `e j = 0`, and add nothing. -/
theorem contracts_of_sum_le [DecidableEq ι] {m : ℝ} {t : Time} {J : Finset ι} {s e : ι → ℝ}
    (hpartner : ∀ s s', 0 ≤ R.partner s s') (hs0 : ∀ i, 0 ≤ s i) (he0 : ∀ j, 0 ≤ e j)
    (hJ : ∀ j ∉ J, e j = 0) (hs : ∀ i, E.responseStrength base R t i * m ≤ s i)
    (he : ∀ i j, E.aliveIn base t j * R.partner (E i).species (E j).species ≤ e j) {r : ℝ}
    (hr : 0 < r) (hF : ∑ j ∈ J, s j * e j / (r + s j * e j) ≤ 1) :
    E.Contracts base R m δ (sensitivityWeight s e r) r t :=
  E.contracts_of_sensitivityEffect hpartner hs0 hJ hs he
    (sensitivityWeight_nonneg hs0 he0 hr.le) (sensitivityEffect_contracts hs0 he0 hJ hr hF)

omit [Fintype D] in
/-- **Genome diversity stabilizes developed ecosystems.** If `N` identical individuals with the
    mean product `s e` of sensitivity and effect would forget perturbations at rate `r`,
    `(N - 1) * mean (s e) ≤ r`, so do the varied individuals. For a given mean, an ecosystem of
    identical genomes is the least stable. -/
theorem contracts_of_mean [DecidableEq ι] {m : ℝ} {t : Time} {J : Finset ι} {s e : ι → ℝ}
    (hpartner : ∀ s s', 0 ≤ R.partner s s') (hs0 : ∀ i, 0 ≤ s i) (he0 : ∀ j, 0 ≤ e j)
    (hJ : ∀ j ∉ J, e j = 0) (hs : ∀ i, E.responseStrength base R t i * m ≤ s i)
    (he : ∀ i j, E.aliveIn base t j * R.partner (E i).species (E j).species ≤ e j) {r : ℝ}
    (hr : 0 < r) (hmean : (J.card - 1) * ((∑ i ∈ J, s i * e i) / J.card) ≤ r) :
    E.Contracts base R m δ (sensitivityWeight s e r) r t :=
  E.contracts_of_sensitivityEffect hpartner hs0 hJ hs he
    (sensitivityWeight_nonneg hs0 he0 hr.le)
    (sensitivityEffect_contracts_of_mean hs0 he0 hJ hr hmean)

/-! ### Environmental variance -/

omit [Fintype D] in
/-- **Rung 3: environmental variance, with concave plasticity.** Let `N` individuals alive respond
    to the summed traits of the others with a sensitivity read from the driver `w i` that each
    draws, through a concave, nonnegative plasticity `g`. If individuals all at the mean draw would
    forget perturbations at rate `r`, `(N - 1) * g (mean w) ≤ r`, so do individuals with varied
    draws: variance in the draws does not destabilize. -/
theorem OnlyAlive.contracts_of_concaveOn [DecidableEq ι] {E : Ecosystem S G K P D ι}
    {J : Finset ι} {t : Time} (hJ : E.OnlyAlive base J t) (hne : J.Nonempty) {m : ℝ}
    {g : ℝ → ℝ} {C : Set ℝ} (hconc : ConcaveOn ℝ C g) (hg : ∀ x ∈ C, 0 ≤ g x) {w : ι → ℝ}
    (hw : ∀ i, w i ∈ C)
    (hκ : ∀ i, |κ (E i).species (E i).genome (E.driversOf i t)| * m = g (w i)) {r : ℝ}
    (hr : 0 < r) (hmean : (J.card - 1) * g ((∑ i ∈ J, w i) / J.card) ≤ r) :
    E.Contracts base (.toSum own κ Ψ) m δ
      (sensitivityWeight (fun i => g (w i)) (fun j => if j ∈ J then 1 else 0) r) r t := by
  have he₁ : ∀ j ∈ J, (if j ∈ J then (1 : ℝ) else 0) = 1 := fun j hj => ite_eq_left hj
  have he₀ : ∀ j ∉ J, (if j ∈ J then (1 : ℝ) else 0) = 0 := fun j hj => ite_eq_right hj
  have he : ∀ j, (0 : ℝ) ≤ if j ∈ J then 1 else 0 := fun j => by split_ifs <;> simp
  refine E.contracts_of_sensitivityEffect (fun _ _ => zero_le_one) (fun i => hg _ (hw i)) he₀
    (fun i => ?_) (fun i j => ?_)
    (sensitivityWeight_nonneg (fun i => hg _ (hw i)) he hr.le)
    (concavePlasticity_contracts_of_concaveOn hne he₁ he₀ hr hconc hg hw hmean)
  · simp only [responseStrength, ResponseRule.toSum, mul_one, hκ, le_refl]
  · simp only [ResponseRule.toSum, mul_one]
    split_ifs with hj
    · exact (hJ.1 j hj).le
    · exact (hJ.2 j hj).le

/-! ### Compartments -/

omit [Fintype D] in
/-- **Rung 4: compartments.** When individuals respond only to those whose species is of their own
    class, their sensitivities are those of `compartmentSensitivity`. Classes are sets of species,
    since individuals do not perceive the age or the stage of the others. -/
theorem responseSensitivity_within [DecidableEq ι] {C : Type*} [DecidableEq C] (c : S → C)
    {t : Time} (m : ℝ) (i : ι) {j : ι} (hj : E.aliveIn base t j = 1) :
    E.responseSensitivity base (ResponseRule.within (.toSum own κ Ψ) c) m t i j =
      compartmentSensitivity (fun i => c (E i).species)
        (|κ (E i).species (E i).genome (E.driversOf i t)| * m) i j := by
  simp only [responseSensitivity, compartmentSensitivity, responseStrength, ResponseRule.within,
    ResponseRule.toSum, hj, mul_one, one_mul]
  by_cases hij : i = j <;> by_cases hc : c (E i).species = c (E j).species <;> simp [hij, hc]

omit [Fintype D] in
/-- Within classes, the partners alive are the other individuals alive in the class. -/
theorem OnlyAlive.partnersAlive_within {E : Ecosystem S G K P D ι} {J : Finset ι} {t : Time}
    (hJ : E.OnlyAlive base J t) (hR : ∀ s s', R.partner s s' = 1) {C : Type*} [DecidableEq C]
    (c : S → C) {i : ι} (hi : i ∈ J) :
    E.partnersAlive base (R.within c) t i =
      (J.filter fun j => c (E j).species = c (E i).species).card - 1 := by
  classical
  have hmem : i ∈ J.filter fun j => c (E j).species = c (E i).species :=
    Finset.mem_filter.mpr ⟨hi, rfl⟩
  rw [Ecosystem.partnersAlive, hJ.sum_aliveIn_mul]
  simp only [ResponseRule.within, hR, eq_comm (a := c (E i).species)]
  rw [Finset.sum_boole, Finset.filter_erase, card_erase_cast hmem]

/-! ### Channels -/

/-- **Rung 5: channels.** When each of `D` traits responds to every trait of the others, the
    sensitivity of an individual to another is the sum of its channels, those of
    `channelSensitivity`: the number of traits multiplies the rate. -/
theorem responseSensitivity_channels [DecidableEq ι] {t : Time} (i : ι) {j : ι}
    (hj : E.aliveIn base t j = 1) (d : D) :
    E.responseSensitivity base (.toSum own κ (Matrix.of fun _ _ => 1)) (Fintype.card D) t i j =
      ∑ d', channelSensitivity (|κ (E i).species (E i).genome (E.driversOf i t)|) (i, d)
        (j, d') := by
  rw [E.responseSensitivity_toSum _ i hj, sum_channelSensitivity]

/-! ### The rate is exact -/

/-- **How a perturbation grows or fades, exactly.** Let the individuals of `J`, `N` of them, be the
    only ones alive over a window, and respond, one delay later, to the summed traits of the
    others, all with the same sensitivity `k` and with effects that sum to `m` over the traits of
    another. Whatever the ecosystem does (`y`), the history that differs from its own by `ε` in
    every trait has a continuation whose distance from it is multiplied by `|k m (N - 1)|` at every
    delay. -/
theorem exists_dist_eq_sumResponse [Nonempty D] (hbase : E.HasFixedSurvival base rule)
    (hδ : 0 < δ) (hdelay : ∀ i, (base i).RespondsWithDelay δ) (hrule : rule.IsCausal)
    {J : Finset ι} {t₀ T : Time}
    (hJ : ∀ t, t₀ - δ < t → t ≤ T - δ → E.OnlyAlive base J t) {k m : ℝ}
    (hκ : ∀ t, t₀ - δ < t → t ≤ T - δ → ∀ i ∈ J,
      κ (E i).species (E i).genome (E.driversOf i t) = k)
    (hΨ : ∀ d, ∑ d', Ψ d d' = m) {y : Time → ι → ℝ × (D → ℝ)}
    (hy : E.Continues (fun i => (base i).responseToOthers (.toSum own κ Ψ) δ) rule t₀ y) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ x, E.Continues (fun i => (base i).responseToOthers (.toSum own κ Ψ) δ) rule t₀ x ∧
      (∀ t ≤ t₀, ∀ i, dist (x t i) (y t i) = ε) ∧
        ∀ t ≤ T, ∀ i ∈ J,
          dist (x t i) (y t i) = |k * m * (J.card - 1)| ^ ⌈(t - t₀) / δ⌉₊ * ε := by
  classical
  -- The perturbed history, and its continuation.
  obtain ⟨x, hx, hxφ⟩ := E.exists_continues (t₀ := t₀)
    (φ := fun t j => (E.aliveIn base t j, fun d => (y t j).2 d + ε))
    (hbase.responseToOthers (R := .toSum own κ Ψ) (δ := δ)) hδ
    (fun i => LifeHistoryProgram.respondsWithDelay_responseToOthers (hdelay i) _) hrule
    fun _ _ _ => rfl
  have hxa : E.SurvivesAs base x := hx.survives
  have hya : E.SurvivesAs base y := hy.survives
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = k * m * ((J.card : ℝ) - 1) := ⟨_, rfl⟩
  have hdist : ∀ {t i c}, (∀ d, (x t i).2 d = (y t i).2 d + c) → dist (x t i) (y t i) = |c| :=
    fun {t i c} h => by
      have h₁ : (x t i).2 = fun d => (y t i).2 d + c := funext h
      rw [Prod.dist_eq, hxa t i, hya t i, dist_self, h₁,
        max_eq_right dist_nonneg]
      refine le_antisymm ((dist_pi_le_iff (abs_nonneg c)).mpr fun d => ?_) ?_
      · rw [Real.dist_eq, add_sub_cancel_left]
      · obtain ⟨d⟩ := ‹Nonempty D›
        calc |c| = dist ((y t i).2 d + c) ((y t i).2 d) := by
              rw [Real.dist_eq, add_sub_cancel_left]
          _ ≤ _ := dist_le_pi_dist (fun d => (y t i).2 d + c) (y t i).2 d
  -- The difference is multiplied by `ρ` at every delay.
  have key : ∀ t, t₀ - δ < t → t ≤ T → ∀ i ∈ J, ∀ d,
      (x t i).2 d = (y t i).2 d + ρ ^ ⌈(t - t₀) / δ⌉₊ * ε := by
    refine forall_of_delay_step hδ (fun t _ ht i _ d => ?_) fun t ht htT ih i hi d => ?_
    · rw [hxφ t ht, Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        pow_zero, one_mul]
    · have hJt := hJ (t - δ) (by linarith) (by linarith)
      obtain ⟨n, hn⟩ : ∃ n, ⌈(t - t₀) / δ⌉₊ = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos (by linarith) hδ)).ne'
      have hn' : ⌈(t - δ - t₀) / δ⌉₊ = n := by
        rw [show (t - δ - t₀) / δ = (t - t₀) / δ - 1 by field_simp; ring, Nat.ceil_sub_one, hn,
          Nat.add_sub_cancel]
      rw [hn'] at ih
      rw [← hx.develops t ht, ← hy.develops t ht, E.develop_responseToOthers_snd hxa,
        E.develop_responseToOthers_snd hya, hJt.sum_aliveIn_mul, hJt.sum_aliveIn_mul, hn]
      have hsum : ∑ j ∈ J.erase i, ∑ d', Ψ d d' * (x (t - δ) j).2 d' =
          ∑ j ∈ J.erase i, ∑ d', Ψ d d' * (y (t - δ) j).2 d' +
            (J.card - 1) * (m * (ρ ^ n * ε)) := by
        have hj : ∀ j ∈ J.erase i, ∑ d', Ψ d d' * (x (t - δ) j).2 d' =
            ∑ d', Ψ d d' * (y (t - δ) j).2 d' + m * (ρ ^ n * ε) := fun j hj => by
          rw [← hΨ d, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d' _ => by
            rw [ih j (Finset.mem_of_mem_erase hj) d', mul_add]
        rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          card_erase_cast hi]
      simp only [ResponseRule.toSum, one_mul, mul_one, hsum,
        hκ (t - δ) (by linarith) (by linarith) i hi]
      rw [pow_succ, hρ]
      ring
  refine ⟨x, hx, fun t ht i => ?_, fun t ht i hi => ?_⟩
  · rw [hdist (c := ε) fun d => by rw [hxφ t ht], abs_of_nonneg hε]
  · rcases le_or_gt t (t₀ - δ) with h | h
    · rw [hdist (c := ε) fun d => by rw [hxφ t (by linarith)], abs_of_nonneg hε,
        Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), pow_zero,
        one_mul]
    · rw [hdist (key t h ht i hi), abs_mul, abs_pow, abs_of_nonneg hε, hρ]

/-- **May's instability, for traits, in the ecosystem itself.** Let `N` individuals, of any species,
    be the only ones alive over a window, and respond to the summed traits of the others with the
    same sensitivity `k`, of either sign. As soon as `|k m| (N - 1) ≥ 1`, whatever the ecosystem
    does, there are perturbations of its history, as small as one likes, that never fade while
    these individuals live: everyone's traits differ by at least the initial perturbation. Adding
    individuals that are alive destabilizes. -/
theorem exists_not_converging_sumResponse [Nonempty D] (hbase : E.HasFixedSurvival base rule)
    (hδ : 0 < δ) (hdelay : ∀ i, (base i).RespondsWithDelay δ) (hrule : rule.IsCausal)
    {J : Finset ι} {t₀ T : Time}
    (hJ : ∀ t, t₀ - δ < t → t ≤ T - δ → E.OnlyAlive base J t) {k m : ℝ}
    (hκ : ∀ t, t₀ - δ < t → t ≤ T - δ → ∀ i ∈ J,
      κ (E i).species (E i).genome (E.driversOf i t) = k)
    (hΨ : ∀ d, ∑ d', Ψ d d' = m) (hk : 1 ≤ |k * m * (J.card - 1)|)
    {y : Time → ι → ℝ × (D → ℝ)}
    (hy : E.Continues (fun i => (base i).responseToOthers (.toSum own κ Ψ) δ) rule t₀ y) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ x, E.Continues (fun i => (base i).responseToOthers (.toSum own κ Ψ) δ) rule t₀ x ∧
      (∀ t ≤ t₀, ∀ i, dist (x t i) (y t i) = ε) ∧
        ∀ t ≤ T, ∀ i ∈ J, ε ≤ dist (x t i) (y t i) := by
  obtain ⟨x, hx, hpast, h⟩ :=
    E.exists_dist_eq_sumResponse hbase hδ hdelay hrule hJ hκ hΨ hy hε
  refine ⟨x, hx, hpast, fun t ht i hi => ?_⟩
  rw [h t ht i hi]
  exact le_mul_of_one_le_left hε (one_le_pow₀ hk)

/-- **Rung 3, with convex plasticity: variance can destabilize.** Let `N` individuals alive respond
    to the summed traits of the others with the sensitivity `c x ^ 2` in the driver `x` that each
    draws. At the draw `0` nobody responds, and a perturbation is forgotten after one delay. When
    everyone draws a value at distance `w` from `0`, half of them on each side, the mean draw is
    the same, and once `c w ^ 2 (N - 1) ≥ 1` there are perturbations that never fade. -/
theorem exists_not_converging_of_convexPlasticity [Nonempty D] [DecidableEq D]
    (hbase : E.HasFixedSurvival base rule) (hδ : 0 < δ)
    (hdelay : ∀ i, (base i).RespondsWithDelay δ) (hrule : rule.IsCausal) {J : Finset ι}
    {t₀ T : Time} (hJ : ∀ t, t₀ - δ < t → t ≤ T - δ → E.OnlyAlive base J t) {c w : ℝ} {k₀ : K}
    (hw : ∀ t, t₀ - δ < t → t ≤ T - δ → ∀ i ∈ J, |E.driversOf i t k₀| = w)
    (hk : 1 ≤ c * w ^ 2 * (J.card - 1)) {y : Time → ι → ℝ × (D → ℝ)}
    (hy : E.Continues (fun i => (base i).responseToOthers
      (.toSum own (fun _ _ x => c * x k₀ ^ 2) 1) δ) rule t₀ y) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ x, E.Continues (fun i => (base i).responseToOthers
        (.toSum own (fun _ _ x => c * x k₀ ^ 2) 1) δ) rule t₀ x ∧
      (∀ t ≤ t₀, ∀ i, dist (x t i) (y t i) = ε) ∧
        ∀ t ≤ T, ∀ i ∈ J, ε ≤ dist (x t i) (y t i) :=
  E.exists_not_converging_sumResponse hbase hδ hdelay hrule hJ (k := c * w ^ 2) (m := 1)
    (fun t h₁ h₂ i hi => by rw [← hw t h₁ h₂ i hi, sq_abs])
    (fun d => by simp [Matrix.one_apply]) (by rwa [mul_one, abs_of_nonneg (by linarith)]) hy hε

/-! ### Interacting phenotypes, with a delay

The linear model of interacting phenotypes (`socialMap`, in
`GELL.Genetics.Quantitative.Development`) solves `z = c + Ψ z̄₋ᵢ` at once. The same response with
a delay is the rule `ResponseRule.social`: among the individuals alive over a window, traits that
no longer change sit at the equilibrium of the static model, and when `Ψ` contracts every
continuation converges to it. -/

/-- While the individuals of `J` are the only ones alive, development by the social rule applies the
    map of interacting phenotypes to their traits one delay earlier. -/
theorem OnlyAlive.develop_social_snd {E : Ecosystem S G K P D ι} {J : Finset ι} {t : Time}
    (hJ : E.OnlyAlive base J (t - δ)) {x : Time → ι → ℝ × (D → ℝ)} (hx : E.SurvivesAs base x)
    (own : (s : S) → G s → (K → ℝ) → D → ℝ) (Ψ : Matrix D D ℝ) (rule : PoolRule S P D) (i : J) :
    (E.develop (fun i => (base i).responseToOthers (.social own Ψ) δ) rule x t i).2 =
      socialMap (fun j : J => own (E j).species (E j).genome (E.driversOf j (t - δ))) Ψ
        (fun j : J => (x (t - δ) j).2) i := by
  classical
  funext d
  rw [E.develop_responseToOthers_snd hx, hJ.sum_aliveIn_mul,
    hJ.partnersAlive (R := .social own Ψ) (fun _ _ => rfl) i.2]
  simp only [ResponseRule.social, ResponseRule.toMean, one_mul, socialMap, Pi.add_apply,
    Matrix.mulVec, dotProduct, othersMean, Fintype.card_coe]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [← Finset.mul_sum, Finset.sum_erase_eq_sub i.2,
    Finset.sum_coe_sort J fun j => (x (t - δ) j).2 d']
  ring

/-- **Traits that no longer change sit at the social equilibrium.** When the traits of the
    individuals alive stay the same from the delay before `t₀` to some later time `T`, they are an
    equilibrium of the static model of interacting phenotypes: `z = c + Ψ z̄₋ᵢ`, where `c` holds
    their own values. -/
theorem isDevelopmentalEquilibrium_of_constant_traits
    {own : (s : S) → G s → (K → ℝ) → D → ℝ} {Ψ : Matrix D D ℝ} {x : Time → ι → ℝ × (D → ℝ)}
    {t₀ T : Time} (hT : t₀ < T) (hδ : 0 ≤ δ)
    (hx : E.Continues (fun i => (base i).responseToOthers (.social own Ψ) δ) rule t₀ x)
    {J : Finset ι} (hJ : E.OnlyAlive base J (T - δ)) {z : J → D → ℝ}
    (hz : ∀ t, t₀ - δ < t → t ≤ T → ∀ i : J, (x t i).2 = z i) :
    IsDevelopmentalEquilibrium (socialMap
      (fun i : J => own (E i).species (E i).genome (E.driversOf i (T - δ))) Ψ) z := by
  funext i
  have h := hJ.develop_social_snd hx.survives own Ψ rule i
  rw [hx.develops T hT, hz T (by linarith) le_rfl] at h
  rw [h]
  exact congrArg (fun f => socialMap _ Ψ f i)
    (funext fun j => (hz (T - δ) (by linarith) (by linarith) j).symm)

/-- **The delayed dynamics converge to the social equilibrium.** Let the individuals of `J`, at
    least two, be the only ones alive over a window, with own values `c` that do not change, and
    let the effects of the others' traits on each trait sum, in magnitude, to at most `r ≤ 1`.
    Every history, continued by development by the social rule after `t₀`, approaches the
    equilibrium of the static model (`socialEquilibrium c Ψ`): a distance of at most `B` over the
    delay before `t₀` is at most `r ^ n * B` after `n` delays. The social multiplier and
    `P = M P_c Mᵀ` of interacting phenotypes are then what the ecosystem settles to. -/
theorem dist_le_socialEquilibrium [DecidableEq D]
    {own : (s : S) → G s → (K → ℝ) → D → ℝ} {Ψ : Matrix D D ℝ} {x : Time → ι → ℝ × (D → ℝ)}
    {t₀ T : Time} (hδ : 0 < δ)
    (hx : E.Continues (fun i => (base i).responseToOthers (.social own Ψ) δ) rule t₀ x)
    {J : Finset ι} (hN : 2 ≤ J.card)
    (hJ : ∀ t, t₀ - δ < t → t ≤ T - δ → E.OnlyAlive base J t) {c : J → D → ℝ}
    (hc : ∀ t, t₀ - δ < t → t ≤ T - δ → ∀ i : J,
      own (E i).species (E i).genome (E.driversOf i t) = c i)
    (h₁ : IsUnit (1 - Ψ).det) (h₂ : IsUnit (deviationMatrix J Ψ).det) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hΨ : ∀ d, ∑ d', |Ψ d d'| ≤ r) {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ < t → t ≤ t₀ → ∀ i : J,
      dist (x t i).2 (socialEquilibrium c Ψ i) ≤ B) :
    ∀ n : ℕ, ∀ t, t₀ + n * δ ≤ t → t ≤ T → ∀ i : J,
      dist (x t i).2 (socialEquilibrium c Ψ i) ≤ r ^ n * B := by
  have hNe : Nonempty J := (Finset.card_pos.mp (by omega : 0 < J.card)).coe_sort
  have hcard : 2 ≤ Fintype.card J := by rwa [Fintype.card_coe]
  -- One delay multiplies the distance by at most `r`.
  have step : ∀ t, t₀ < t → t ≤ T → ∀ C, 0 ≤ C →
      (∀ i : J, dist (x (t - δ) i).2 (socialEquilibrium c Ψ i) ≤ C) →
        ∀ i : J, dist (x t i).2 (socialEquilibrium c Ψ i) ≤ r * C := by
    intro t ht htT C hC h i
    have hw := hJ (t - δ) (by linarith) (by linarith)
    have hci : (fun j : J => own (E j).species (E j).genome (E.driversOf j (t - δ))) = c :=
      funext fun j => hc (t - δ) (by linarith) (by linarith) j
    rw [← hx.develops t ht, hw.develop_social_snd hx.survives, hci]
    conv_lhs => rw [← isDevelopmentalEquilibrium_socialEquilibrium (c := c) hcard h₁ h₂]
    exact dist_socialMap_le hcard hr hΨ hC h i
  have never : ∀ t, t₀ - δ < t → t ≤ T → ∀ i : J,
      dist (x t i).2 (socialEquilibrium c Ψ i) ≤ B :=
    forall_of_delay_step hδ hpast fun t ht htT ih i =>
      (step t ht htT B hB ih i).trans (mul_le_of_le_one_left hB hr1)
  intro n
  induction n with
  | zero =>
    intro t ht htT i
    simpa using never t (by push_cast at ht; linarith) htT i
  | succ n ih =>
    intro t ht htT i
    push_cast at ht
    have hn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
    refine (step t (by linarith) htT _ (mul_nonneg (pow_nonneg hr n) hB)
      (ih (t - δ) (by linarith) (by linarith)) i).trans (le_of_eq ?_)
    ring

/-- When the effects of the others' traits on each trait sum, in magnitude, to at most `r < 1`, and
    nobody is born or dies after `t₀ - δ`, every history tends to the social equilibrium. -/
theorem tendsto_dist_socialEquilibrium [DecidableEq D]
    {own : (s : S) → G s → (K → ℝ) → D → ℝ} {Ψ : Matrix D D ℝ} {x : Time → ι → ℝ × (D → ℝ)}
    {t₀ : Time} (hδ : 0 < δ)
    (hx : E.Continues (fun i => (base i).responseToOthers (.social own Ψ) δ) rule t₀ x)
    {J : Finset ι} (hN : 2 ≤ J.card) (hJ : ∀ t, t₀ - δ < t → E.OnlyAlive base J t)
    {c : J → D → ℝ} (hc : ∀ t, t₀ - δ < t → ∀ i : J,
      own (E i).species (E i).genome (E.driversOf i t) = c i)
    (h₁ : IsUnit (1 - Ψ).det) (h₂ : IsUnit (deviationMatrix J Ψ).det) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) (hΨ : ∀ d, ∑ d', |Ψ d d'| ≤ r) {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ < t → t ≤ t₀ → ∀ i : J,
      dist (x t i).2 (socialEquilibrium c Ψ i) ≤ B) (i : J) :
    Tendsto (fun t => (x t i).2) atTop (𝓝 (socialEquilibrium c Ψ i)) :=
  tendsto_iff_dist_tendsto_zero.mpr <| tendsto_dist_of_le_pow (x := fun t => (x t i).2)
    (y := fun _ => socialEquilibrium c Ψ i) hδ hr hr1 fun n t ht =>
      E.dist_le_socialEquilibrium (T := t) hδ hx hN (fun s h _ => hJ s h) (fun s h _ => hc s h)
        h₁ h₂ hr hr1.le hΨ hB hpast n t ht le_rfl i

end Others

end Ecosystem
