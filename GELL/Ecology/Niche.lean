module

public import GELL.Ecology.Ecosystem
public import GELL.Genetics.Quantitative.GaussianSelection

@[expose] public section

/-!
# The niche

Hutchinson's (1957) niche, built from individuals. A genome develops into a life history in the
environment it meets (`GELL.Ecology.Ecosystem`), and the niche has two sides (Leibold 1995; Chase
& Leibold 2003): what the individual requires of its environment, and what it does to it.

**The requirement niche** of a genome is the set of environments, over a lifetime, in which the
individual it develops into replaces itself: its fitness in a population growing at rate `r`
reaches `1` (at `r = 0`, its expected lifetime reproduction). Its axes are the drivers, the pools
and the other individuals, Hutchinson's (1978) scenopoetic and bionomic axes together, so there is
no fundamental niche to cut down: the community does not remove part of the niche, it places the
individual somewhere in it. In a developed ecosystem, an individual replaces itself exactly when
the environment it meets lies in the requirement niche of its genome
(`Ecosystem.replaces_iff_mem_requirementNiche`). A species replaces itself on average where the
environments of all its individuals lie in the niches of their genomes, and only where those of
some individual do.

**The impact niche** is what an individual does to the pools: its impact at each age, counted with
the probability that it is alive (`impactSchedule`), and its expected lifetime impact
(`lifetimeImpact`). The pools of an ecosystem change through the impact schedules of its
individuals, each at its age (`Ecosystem.totalImpact_eq_sum_impactSchedule`).

**Plasticity.** A genome that develops, from the drivers it meets at birth, the traits of a linear
reaction norm, and whose hazard grows with the mismatch of these traits with an optimum that moves
with the drivers (Lande 1976; Chevin et al. 2010), has as requirement niche, over constant
environments, the tolerance of its reaction norm with threshold `c - μ₀`, genetic contribution
minus baseline hazard. The results of `GELL.Genetics.Quantitative.GaussianSelection` then describe
the niche: plasticity that tracks the optimum more closely widens it.

## References

* Chase, J. M. & Leibold, M. A. (2003). *Ecological Niches: Linking Classical and Contemporary
  Approaches*. University of Chicago Press.
* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Hutchinson, G. E. (1957). Concluding remarks. *Cold Spring Harb. Symp. Quant. Biol.* 22,
  415–427.
* Hutchinson, G. E. (1978). *An Introduction to Population Ecology*. Yale University Press.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
* Leibold, M. A. (1995). The niche concept revisited: mechanistic models and community context.
  *Ecology* 76, 1371–1382.
-/

open Matrix MeasureTheory

variable {S K P D : Type*} {G : S → Type*}

/-! ## The requirement niche -/

/-- The requirement niche of a genome `g` of species `s`: the environments, over a lifetime, in
    which the individual it develops into reaches fitness `1` in a population growing at rate
    `r`. -/
def requirementNiche (dev : LifeHistoryProgram S G K P D) (r : ℝ) (s : S) (g : G s) :
    Set (Age → Environment S K P D) :=
  {σ | 1 ≤ (dev s g σ).fitness r}

/-- Individual `i` replaces itself in ecosystem `E`, in a population growing at rate `r`. -/
def Ecosystem.Replaces {ι : Type*} (E : Ecosystem S G K P D ι) (r : ℝ) (i : ι) : Prop :=
  1 ≤ (E i).fitness r

section Replacement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a developed ecosystem, an individual replaces itself exactly when the environment it meets
    lies in the requirement niche of its genome. -/
theorem Ecosystem.replaces_iff_mem_requirementNiche {dev : LifeHistoryProgram S G K P D}
    {E : Ecosystem S G K P D ι} (hE : E.IsDeveloped dev) (r : ℝ) (i : ι) :
    E.Replaces r i ↔ E.environmentByAge i ∈ requirementNiche dev r (E i).species (E i).genome := by
  rw [Ecosystem.Replaces, Individual.fitness, hE i]
  rfl

variable [DecidableEq S]

/-- The mean fitness of species `s`, over its members, in a population growing at rate `r`. -/
noncomputable def Ecosystem.meanFitness (E : Ecosystem S G K P D ι) (r : ℝ) (s : S) : ℝ :=
  (∑ i ∈ E.members s, (E i).fitness r) / (E.members s).card

/-- A species replaces itself on average where the environments of all its members lie in the
    requirement niches of their genomes... -/
theorem Ecosystem.one_le_meanFitness_of_forall_mem {dev : LifeHistoryProgram S G K P D}
    {E : Ecosystem S G K P D ι} (hE : E.IsDeveloped dev) (r : ℝ) {s : S}
    (hs : (E.members s).Nonempty)
    (h : ∀ i ∈ E.members s,
      E.environmentByAge i ∈ requirementNiche dev r (E i).species (E i).genome) :
    1 ≤ E.meanFitness r s := by
  rw [Ecosystem.meanFitness, le_div_iff₀ (Nat.cast_pos.mpr hs.card_pos), one_mul]
  have := Finset.card_nsmul_le_sum (E.members s) (fun i => (E i).fitness r) 1
    fun i hi => (E.replaces_iff_mem_requirementNiche hE r i).mpr (h i hi)
  simpa using this

/-- ...and only where those of some member do. -/
theorem Ecosystem.exists_mem_of_one_le_meanFitness {dev : LifeHistoryProgram S G K P D}
    {E : Ecosystem S G K P D ι} (hE : E.IsDeveloped dev) (r : ℝ) {s : S}
    (hs : (E.members s).Nonempty) (h : 1 ≤ E.meanFitness r s) :
    ∃ i ∈ E.members s,
      E.environmentByAge i ∈ requirementNiche dev r (E i).species (E i).genome := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i ∈ E.members s, (E i).fitness r < ∑ _i ∈ E.members s, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi =>
      not_le.mp fun h' => hcon i hi ((E.replaces_iff_mem_requirementNiche hE r i).mp h')
  have hcard : (0 : ℝ) < (E.members s).card := Nat.cast_pos.mpr hs.card_pos
  rw [Ecosystem.meanFitness, le_div_iff₀ hcard, one_mul] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  linarith

end Replacement

/-! ## The impact niche -/

/-- The impact schedule of an individual of species `s` with life history `h`: the expected rate at
    which it changes each pool at age `a`, its impact counted with the probability that it is
    alive. -/
noncomputable def impactSchedule (pd : PoolDynamics S K P D) (s : S) (h : LifeHistory D) (a : ℝ) :
    P → ℝ :=
  fun p => h.survival a * pd.impact s (h.traits a) p

/-- The impact niche of an individual: its expected lifetime impact on each pool. -/
noncomputable def lifetimeImpact (pd : PoolDynamics S K P D) (s : S) (h : LifeHistory D) :
    P → ℝ :=
  fun p => ∫ a in Set.Ioi 0, impactSchedule pd s h a p

theorem lifetimeImpact_of_isUnaffected {pd : PoolDynamics S K P D} {p : P}
    (hp : pd.IsUnaffected p) (s : S) (h : LifeHistory D) : lifetimeImpact pd s h p = 0 := by
  simp only [lifetimeImpact, impactSchedule, hp _ _, mul_zero, integral_zero]

/-- The pools of an ecosystem change through the impact schedules of its individuals, each at its
    age once born. -/
theorem Ecosystem.totalImpact_eq_sum_impactSchedule {ι : Type*} [Fintype ι]
    (E : Ecosystem S G K P D ι) (pd : PoolDynamics S K P D) (t : Time) (p : P) :
    E.totalImpact pd t p = ∑ i, if (E i).birth ≤ t then
      impactSchedule pd (E i).species (E i).lifeHistory ((E i).age t) p else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Individual.aliveProb, impactSchedule, Individual.traitsAt]
  split_ifs <;> simp

/-! ## Plasticity and the requirement niche -/

section BirthPlasticity

variable [Fintype D] [Fintype K]

/-- Developmental plasticity fixed at birth: a genome `g` of species `s` develops, from the drivers
    `a` it meets at birth, the trait vector `b s g + B a`, which it keeps for life. It reproduces
    as `R`, and its hazard is a baseline `μ₀` plus the mismatch of its traits with the optimum
    `θ₀ + Θ a` (Lande 1976; Chevin et al. 2010). -/
noncomputable def birthPlasticProgram (b : (s : S) → G s → D → ℝ) (B : Matrix D K ℝ)
    (ω θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (μ₀ : ℝ) (hμ₀ : 0 ≤ μ₀) (R : Reproduction) :
    LifeHistoryProgram S G K P D :=
  fun s g σ => LifeHistory.constant
    (μ₀ + mismatch ω (fun a => θ₀ + Θ *ᵥ a) (linearReactionNorm (b s g) B (σ 0).drivers)
      (σ 0).drivers) (add_nonneg hμ₀ (mismatch_nonneg _ _ _ _)) R
    (linearReactionNorm (b s g) B (σ 0).drivers)

/-- Over constant environments, the requirement niche of a birth-plastic genome that reproduces
    continually, contributing `c` per unit of time, is in a stationary population the tolerance of
    its reaction norm, with threshold `c - μ₀`. -/
theorem const_mem_requirementNiche_birthPlastic_iff {b : (s : S) → G s → D → ℝ}
    {B : Matrix D K ℝ} {ω θ₀ : D → ℝ} {Θ : Matrix D K ℝ} {μ₀ c : ℝ} (hμ₀ : 0 < μ₀)
    {R : Reproduction} (hR : R.IsContinual c) {s : S} {g : G s}
    (σ₀ : Environment S K P D) :
    (fun _ => σ₀) ∈ requirementNiche (birthPlasticProgram b B ω θ₀ Θ μ₀ hμ₀.le R) 0 s g ↔
      σ₀.drivers ∈ reactionNormTolerance ω θ₀ Θ (c - μ₀) (b s g) B := by
  simp only [requirementNiche, Set.mem_ofPred_eq, birthPlasticProgram, LifeHistory.fitness_zero,
    reactionNormTolerance]
  rw [LifeHistory.one_le_lifetimeReproduction_constant_iff
    (add_pos_of_pos_of_nonneg hμ₀ (mismatch_nonneg _ _ _ _)) hR]
  constructor <;> intro h <;> linarith

/-- Plasticity that tracks the optimum more closely widens the requirement niche: for a genome at
    the optimum in the reference conditions (`b s g = θ₀`), shrinking the error of the plasticity
    `B - Θ` by any factor `|t| ≤ 1` keeps every constant environment in the niche. -/
theorem const_mem_requirementNiche_of_closer_plasticity {b : (s : S) → G s → D → ℝ}
    {B : Matrix D K ℝ} {ω θ₀ : D → ℝ} {Θ : Matrix D K ℝ} {μ₀ c : ℝ} (hμ₀ : 0 < μ₀)
    {R : Reproduction} (hR : R.IsContinual c) {s : S} {g : G s} (hb : b s g = θ₀)
    {t : ℝ} (ht : |t| ≤ 1) (σ₀ : Environment S K P D)
    (hσ : (fun _ => σ₀) ∈ requirementNiche (birthPlasticProgram b B ω θ₀ Θ μ₀ hμ₀.le R) 0 s g) :
    (fun _ => σ₀) ∈
      requirementNiche (birthPlasticProgram b (Θ + t • (B - Θ)) ω θ₀ Θ μ₀ hμ₀.le R) 0 s g := by
  rw [const_mem_requirementNiche_birthPlastic_iff hμ₀ hR, hb] at hσ ⊢
  exact reactionNormTolerance_subset_of_closer_plasticity ω θ₀ Θ (c - μ₀) B ht hσ

end BirthPlasticity
