module

public import GELL.Ecology.Survival
public import GELL.Ecology.Reproduction
public import GELL.Ecology.Environment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Life histories

The life history of an individual in continuous time, as in the quantitative-genetic study of life
histories (Roff 1992, 2002): its survival (`Survival`), its reproduction (`Reproduction`) and its
trait vector at every age. Life histories are function-valued traits (Kirkpatrick & Heckman
1989).

**Fitness.** In a population growing at rate `r`, offspring count by their share and with weight
`e^{-rx}` at the age `x` they are produced (Euler–Lotka). In a stationary population (`r = 0`),
fitness is the expected lifetime reproduction `R₀`, at most the expected number of offspring, and
half of it for a diploid that only outcrosses, which must leave two offspring to replace itself.

**The forces of selection** (Hamilton 1966). The force of selection on survival past age `a` is the
weighted reproduction after `a`: a mortality pulse that kills a fraction `1 - c` of the individuals
reaching age `a` lowers fitness by exactly `(1 - c)` times this force. It is zero after the last
reproduction, so that selection does not see survival after a single breeding event. The force on
reproduction at age `a` is `e^{-ra} l(a)`. Both decline with age, the basis of the evolution of
senescence (Medawar 1952; Williams 1957; Hamilton 1966).

**Development.** A genome develops into a life history (`LifeHistoryProgram`): it maps the
environment the individual meets at each age to its survival, reproduction and traits at every age,
so that these respond to the drivers, the pools and the others (plasticity). Programs are causal
when the life history up to an age depends only on the environment met so far. A genome is fertile
in an environment when the individual it develops into there leaves offspring
(`LifeHistoryProgram.FertileIn`).

**Examples.** With a constant hazard `μ` and continual reproduction contributing `c` per unit of
time, fitness is `c/(μ + r)`; an individual replaces itself in a stationary population exactly when
`c ≥ μ`. A semelparous individual that breeds once at age `a` has fitness
`share · e^{-ra} l(a) · mean clutch`.

## References

* Hamilton, W. D. (1966). The moulding of senescence by natural selection. *J. Theor. Biol.* 12,
  12–45.
* Kirkpatrick, M. & Heckman, N. (1989). A quantitative genetic model for growth, shape, reaction
  norms, and other infinite-dimensional characters. *J. Math. Biol.* 27, 429–450.
* Medawar, P. B. (1952). *An Unsolved Problem of Biology*. H. K. Lewis.
* Roff, D. A. (1992). *The Evolution of Life Histories: Theory and Analysis*. Chapman & Hall.
* Roff, D. A. (2002). *Life History Evolution*. Sinauer.
* Williams, G. C. (1957). Pleiotropy, natural selection, and the evolution of senescence.
  *Evolution* 11, 398–411.
-/

open MeasureTheory Set

/-- The life history of an individual: its survival, its reproduction and its trait vector at
    every age. -/
structure LifeHistory (D : Type*) where
  /-- The probability of being alive at each age. -/
  survival : Survival
  /-- Reproduction at each age. -/
  reproduction : Reproduction
  /-- The trait vector at each age. -/
  traits : Age → D → ℝ

namespace LifeHistory

variable {D : Type*} (h : LifeHistory D)

/-- The fitness of an individual in a population growing at rate `r`: its offspring, each counted
    by its share and weighted by `e^{-rx}` at the age `x` it is produced (Euler–Lotka). -/
noncomputable def fitness (r : ℝ) : ℝ :=
  ∑ m, h.reproduction.share m * ∫ x in Ioi 0,
    Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x ∂h.reproduction.events m

/-- The expected lifetime reproduction `R₀`: offspring over a lifetime, each counted by its
    share. -/
noncomputable def lifetimeReproduction : ℝ :=
  ∑ m, h.reproduction.share m * ∫ x in Ioi 0,
    h.survival x * h.reproduction.meanClutch m x ∂h.reproduction.events m

/-- The expected number of offspring over a lifetime. -/
noncomputable def lifetimeOffspring : ℝ :=
  ∑ m, ∫ x in Ioi 0, h.survival x * h.reproduction.meanClutch m x ∂h.reproduction.events m

/-- The expected births credited to the individual at ages in `(a, b]`: its offspring, each
    outcrossed one counting `1/2`, so that a birth with two parents counts once over both. -/
noncomputable def birthsBetween (a b : Age) : ℝ :=
  ∑ m, m.birthWeight * ∫ x in Ioc a b,
    h.survival x * h.reproduction.meanClutch m x ∂h.reproduction.events m

private theorem integrand_nonneg (r : ℝ) (m : Mode) (x : Age) :
    0 ≤ Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x := by
  have := h.survival.nonneg x
  have := h.reproduction.meanClutch_nonneg m x
  positivity

/-- In a stationary population, fitness is expected lifetime reproduction. -/
theorem fitness_zero : h.fitness 0 = h.lifetimeReproduction := by
  simp [fitness, lifetimeReproduction]

theorem fitness_nonneg (r : ℝ) : 0 ≤ h.fitness r :=
  Finset.sum_nonneg fun m _ => mul_nonneg (h.reproduction.share_nonneg m)
    (setIntegral_nonneg measurableSet_Ioi fun x _ => h.integrand_nonneg r m x)

theorem birthsBetween_nonneg (a b : Age) : 0 ≤ h.birthsBetween a b :=
  Finset.sum_nonneg fun m _ => mul_nonneg m.birthWeight_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun x _ => by
      have := h.survival.nonneg x
      have := h.reproduction.meanClutch_nonneg m x
      positivity)

/-- An offspring carries at most all of a parent's genes: lifetime reproduction is at most the
    expected number of offspring. -/
theorem lifetimeReproduction_le_lifetimeOffspring :
    h.lifetimeReproduction ≤ h.lifetimeOffspring :=
  Finset.sum_le_sum fun m _ => mul_le_of_le_one_left
    (setIntegral_nonneg measurableSet_Ioi fun x _ => by
      have := h.survival.nonneg x
      have := h.reproduction.meanClutch_nonneg m x
      positivity)
    (h.reproduction.share_le_one m)

/-- With a single mode, lifetime reproduction is the expected number of offspring times the share
    of that mode. -/
theorem lifetimeReproduction_of_usesOnly {m : Mode} (hR : h.reproduction.UsesOnly m) :
    h.lifetimeReproduction = h.reproduction.share m * h.lifetimeOffspring := by
  rw [lifetimeReproduction, lifetimeOffspring,
    Finset.sum_eq_single m (fun m' _ hm' => by simp [hR m' hm'])
      (fun hm => absurd (Finset.mem_univ m) hm),
    Finset.sum_eq_single m (fun m' _ hm' => by simp [hR m' hm'])
      (fun hm => absurd (Finset.mem_univ m) hm)]

/-- A diploid that only outcrosses carries half of its genes into each offspring: its lifetime
    reproduction is half its expected number of offspring, so it must leave two to replace
    itself. -/
theorem lifetimeReproduction_of_outcrossing (hR : h.reproduction.UsesOnly .outcrossed)
    (hs : h.reproduction.share .outcrossed = 1 / 2) :
    h.lifetimeReproduction = h.lifetimeOffspring / 2 := by
  rw [h.lifetimeReproduction_of_usesOnly hR, hs]
  ring

/-- An individual that only reproduces clonally passes all its genes to each offspring: its
    lifetime reproduction is its expected number of offspring. -/
theorem lifetimeReproduction_of_clonal (hR : h.reproduction.UsesOnly .clonal)
    (hs : h.reproduction.share .clonal = 1) : h.lifetimeReproduction = h.lifetimeOffspring := by
  rw [h.lifetimeReproduction_of_usesOnly hR, hs, one_mul]

/-! ## The forces of selection -/

/-- Hamilton's force of selection on reproduction at age `a`: the weight `e^{-ra} l(a)` of
    reproduction at that age in fitness. -/
noncomputable def fecundityForce (r a : ℝ) : ℝ :=
  Real.exp (-r * a) * h.survival a

/-- Fitness weighs reproduction at each age by the force of selection on reproduction at that
    age. -/
theorem fitness_eq_sum_fecundityForce (r : ℝ) :
    h.fitness r = ∑ m, h.reproduction.share m * ∫ x in Ioi 0,
      h.fecundityForce r x * h.reproduction.meanClutch m x ∂h.reproduction.events m :=
  rfl

/-- The force of selection on reproduction declines with age in a population that is not
    shrinking (Hamilton 1966). -/
theorem fecundityForce_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (h.fecundityForce r) :=
  fun a b hab => mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (h.survival.antitone hab)
    (h.survival.nonneg b) (Real.exp_pos _).le

/-- Hamilton's force of selection on survival past age `a`: the reproduction after `a`, counted
    by share and weighted by `e^{-rx}`. -/
noncomputable def survivalForce (r a : ℝ) : ℝ :=
  ∑ m, h.reproduction.share m * ∫ x in Ioi a,
    Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x ∂h.reproduction.events m

/-- Survival past birth carries all of fitness. -/
theorem survivalForce_zero (r : ℝ) : h.survivalForce r 0 = h.fitness r :=
  rfl

/-- The force of selection on survival declines with age (Hamilton 1966). -/
theorem survivalForce_le {r a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : ∀ m, IntegrableOn
      (fun x => Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x) (Ioi 0)
      (h.reproduction.events m)) :
    h.survivalForce r b ≤ h.survivalForce r a :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (setIntegral_mono_set ((hint m).mono_set (Ioi_subset_Ioi ha))
      (ae_of_all _ fun x => h.integrand_nonneg r m x)
      (ae_of_all _ fun x (hx : x ∈ Ioi b) => Ioi_subset_Ioi hab hx))
    (h.reproduction.share_nonneg m)

/-- Selection does not see survival after the last reproduction: the force of selection on
    survival past an age after which the individual never reproduces is zero. -/
theorem survivalForce_eq_zero {r b : ℝ} (hb : ∀ m, h.reproduction.events m (Ioi b) = 0) :
    h.survivalForce r b = 0 :=
  Finset.sum_eq_zero fun m _ => by rw [setIntegral_measure_zero _ (hb m), mul_zero]

/-- The life history with a mortality pulse at age `a`: a fraction `1 - c` of the individuals
    reaching age `a` die there, after reproducing at that age. -/
noncomputable def mortalityPulse (a c : Age) (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    LifeHistory D :=
  { h with survival := h.survival.pulse a c ha hc₀ hc₁ }

/-- The force of selection on survival is exact: a mortality pulse that kills a fraction `1 - c`
    of the individuals reaching age `a` lowers fitness by `(1 - c)` times the force of selection on
    survival past `a`. -/
theorem fitness_mortalityPulse {r a c : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hint : ∀ m, IntegrableOn
      (fun x => Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x) (Ioi 0)
      (h.reproduction.events m)) :
    (h.mortalityPulse a c ha hc₀ hc₁).fitness r = h.fitness r - (1 - c) * h.survivalForce r a := by
  have hdisj : Disjoint (Ioc 0 a) (Ioi a) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_le.mpr hx') hx.2
  have key : ∀ m, (∫ x in Ioi 0, Real.exp (-r * x) * (h.mortalityPulse a c ha hc₀ hc₁).survival x *
      h.reproduction.meanClutch m x ∂h.reproduction.events m) =
      (∫ x in Ioi 0, Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x
        ∂h.reproduction.events m) - (1 - c) * ∫ x in Ioi a,
          Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x
            ∂h.reproduction.events m := fun m => by
    set f := fun x => Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x
    have hIoc : IntegrableOn f (Ioc 0 a) (h.reproduction.events m) :=
      (hint m).mono_set Ioc_subset_Ioi_self
    have hIoi : IntegrableOn f (Ioi a) (h.reproduction.events m) :=
      (hint m).mono_set (Ioi_subset_Ioi ha)
    have hon : EqOn (fun x => Real.exp (-r * x) * (h.mortalityPulse a c ha hc₀ hc₁).survival x *
        h.reproduction.meanClutch m x) f (Ioc 0 a) := fun x hx => by
      simp only [mortalityPulse, Survival.pulse, f, hx.2, ↓reduceIte]
    have hoff : EqOn (fun x => Real.exp (-r * x) * (h.mortalityPulse a c ha hc₀ hc₁).survival x *
        h.reproduction.meanClutch m x) (fun x => c * f x) (Ioi a) := fun x hx => by
      simp only [mortalityPulse, Survival.pulse, f, not_le.mpr hx, ↓reduceIte]
      ring
    rw [← Ioc_union_Ioi_eq_Ioi ha,
      setIntegral_union hdisj measurableSet_Ioi (hIoc.congr_fun hon.symm measurableSet_Ioc)
        (IntegrableOn.congr_fun (hIoi.const_mul c) hoff.symm measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioc hon, setIntegral_congr_fun measurableSet_Ioi hoff,
      integral_const_mul, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi]
    ring
  simp only [fitness, survivalForce, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (h.mortalityPulse a c ha hc₀ hc₁).reproduction = h.reproduction from rfl, key m]
  ring

/-! ## Examples -/

/-- A life history with a constant hazard `μ` (exponential survival), reproduction `R` and constant
    traits `z`. -/
noncomputable def constant (μ : ℝ) (hμ : 0 ≤ μ) (R : Reproduction) (z : D → ℝ) : LifeHistory D :=
  ⟨Survival.constantHazard μ hμ, R, fun _ => z⟩

/-- With a constant hazard `μ` and continual reproduction contributing `c` per unit of time,
    fitness is `c/(μ + r)`. -/
theorem fitness_constant {μ : ℝ} (hμ : 0 ≤ μ) {R : Reproduction} {c : ℝ} (hR : R.IsContinual c)
    (z : D → ℝ) {r : ℝ} (hμr : 0 < μ + r) : (constant μ hμ R z).fitness r = c / (μ + r) := by
  obtain ⟨β, k, hβ, hk, hc⟩ := hR
  have hexp : ∀ k' : ℝ, ∫ x in Ioi 0, Real.exp (-r * x) * Real.exp (-(μ * max x 0)) * k' =
      k' / (μ + r) := fun k' => by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => k' * Real.exp (-(μ + r) * x))
      fun x hx => by
        simp only [max_eq_left (le_of_lt hx)]
        rw [show -(μ + r) * x = -r * x + -(μ * x) by ring, Real.exp_add]
        ring]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq, mul_one_div]
  simp only [fitness, constant, hβ, hk, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self, integral_smul_measure,
    ENNReal.coe_toReal, smul_eq_mul]
  simp only [Survival.constantHazard]
  simp only [hexp, ← hc, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- In a stationary population, expected lifetime reproduction is the contribution per unit of
    time times the expected lifespan `1/μ`. -/
theorem lifetimeReproduction_constant {μ : ℝ} (hμ : 0 < μ) {R : Reproduction} {c : ℝ}
    (hR : R.IsContinual c) (z : D → ℝ) :
    (constant μ hμ.le R z).lifetimeReproduction = c / μ := by
  rw [← fitness_zero, fitness_constant hμ.le hR z (by linarith), add_zero]

/-- An individual with a constant hazard `μ > 0` and continual reproduction contributing `c` per
    unit of time replaces itself in a stationary population exactly when `c ≥ μ`. -/
theorem one_le_lifetimeReproduction_constant_iff {μ : ℝ} (hμ : 0 < μ) {R : Reproduction} {c : ℝ}
    (hR : R.IsContinual c) (z : D → ℝ) :
    1 ≤ (constant μ hμ.le R z).lifetimeReproduction ↔ μ ≤ c := by
  rw [lifetimeReproduction_constant hμ hR z, le_div_iff₀ hμ, one_mul]

/-- A semelparous individual, breeding once at age `a`, has fitness
    `share · e^{-ra} l(a) · mean clutch`: only its survival to `a` matters. -/
theorem fitness_semelparous (l : Survival) (z : Age → D → ℝ) {m : Mode} {a : Age} (ha : 0 < a)
    {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) {share : Mode → ℝ}
    (h₀ : ∀ m, 0 ≤ share m) (h₁ : ∀ m, share m ≤ 1) (r : ℝ) :
    (⟨l, Reproduction.semelparous m a ha κ hκ share h₀ h₁, z⟩ : LifeHistory D).fitness r =
      share m * (Real.exp (-r * a) * l a * clutchMean κ) := by
  classical
  rw [fitness, Finset.sum_eq_single m
    (fun m' _ hm' => by simp [Reproduction.semelparous, hm'])
    (fun hm => absurd (Finset.mem_univ m) hm)]
  simp only [Reproduction.semelparous, ↓reduceIte, restrict_dirac, Set.mem_Ioi, ha,
    integral_dirac]
  rfl

/-- After a single breeding event at age `a`, the force of selection on survival is zero. -/
theorem survivalForce_semelparous (l : Survival) (z : Age → D → ℝ) {m : Mode} {a : Age}
    (ha : 0 < a) {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal)
    {share : Mode → ℝ} (h₀ : ∀ m, 0 ≤ share m) (h₁ : ∀ m, share m ≤ 1) (r : ℝ) {b : Age}
    (hab : a ≤ b) :
    (⟨l, Reproduction.semelparous m a ha κ hκ share h₀ h₁, z⟩ : LifeHistory D).survivalForce r b =
      0 :=
  survivalForce_eq_zero _ fun m' => by
    simp only [Reproduction.semelparous]
    split_ifs
    · rw [Measure.dirac_apply' a measurableSet_Ioi]
      simp [not_lt.mpr hab]
    · rfl

end LifeHistory

/-! ## Development of life histories -/

/-- Life-history development: the life history a genome `g` of species `s` develops into when, at
    each age `a`, the individual meets the environment `σ a`. Survival, reproduction and traits
    can respond to the drivers, the pools and the other individuals. -/
abbrev LifeHistoryProgram (S : Type*) (G : S → Type*) (K P D : Type*) :=
  (s : S) → G s → (Age → Environment S K P D) → LifeHistory D

namespace LifeHistoryProgram

variable {S K P D : Type*} {G : S → Type*}

/-- Development responds with delay `δ` when the life history up to each age `a` depends only on
    the environment met up to age `a - δ`: survival, traits and clutches at `a`, and reproductive
    events up to `a`. Responses that take time, as most developmental responses do, have a positive
    delay. -/
def RespondsWithDelay (dev : LifeHistoryProgram S G K P D) (δ : ℝ) : Prop :=
  ∀ s g (σ σ' : Age → Environment S K P D) a, (∀ b ≤ a - δ, σ b = σ' b) →
    (dev s g σ).survival a = (dev s g σ').survival a ∧
      (dev s g σ).traits a = (dev s g σ').traits a ∧
        ∀ m, (dev s g σ).reproduction.clutch m a = (dev s g σ').reproduction.clutch m a ∧
          ((dev s g σ).reproduction.events m).restrict (Set.Iic a) =
            ((dev s g σ').reproduction.events m).restrict (Set.Iic a)

/-- Development is causal when the life history up to each age depends only on the environment
    met so far: it responds with no delay. -/
def IsCausal (dev : LifeHistoryProgram S G K P D) : Prop :=
  dev.RespondsWithDelay 0

/-- Responding with a delay is causal. -/
theorem RespondsWithDelay.isCausal {dev : LifeHistoryProgram S G K P D} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : dev.RespondsWithDelay δ) : dev.IsCausal :=
  fun s g σ σ' a hσ => h s g σ σ' a fun b hb => hσ b (by linarith)

/-- Development that ignores the other individuals, responding to the drivers and the pools
    only. -/
def IgnoresOthers (dev : LifeHistoryProgram S G K P D) : Prop :=
  ∀ s g (σ σ' : Age → Environment S K P D),
    (∀ a, (σ a).drivers = (σ' a).drivers ∧ (σ a).pools = (σ' a).pools) →
      dev s g σ = dev s g σ'

/-- A genome `g` of species `s` is fertile in the environment `σ` when the individual it develops
    into there leaves offspring: it is viable and fertile. -/
def FertileIn (dev : LifeHistoryProgram S G K P D) (σ : Age → Environment S K P D) (s : S)
    (g : G s) : Prop :=
  0 < (dev s g σ).lifetimeOffspring

/-- Development uses the shares of a genetic system: every life history it develops from a genome
    `g` of species `s` credits each mode of reproduction with the share `share s g` (for instance
    `Mode.diploidShare`, or `haplodiploidShare` for the males and females of haplodiploid
    species). -/
def UsesShares (dev : LifeHistoryProgram S G K P D) (share : (s : S) → G s → Mode → ℝ) : Prop :=
  ∀ s g σ, (dev s g σ).reproduction.share = share s g

/-- A diploid that develops with diploid shares and only outcrosses must leave two offspring to
    replace itself, whatever its environment. -/
theorem lifetimeReproduction_of_outcrossing {dev : LifeHistoryProgram S G K P D}
    (hdev : dev.UsesShares fun _ _ => Mode.diploidShare) {s : S} {g : G s}
    {σ : Age → Environment S K P D} (hR : (dev s g σ).reproduction.UsesOnly .outcrossed) :
    (dev s g σ).lifetimeReproduction = (dev s g σ).lifetimeOffspring / 2 :=
  (dev s g σ).lifetimeReproduction_of_outcrossing hR (by rw [hdev]; rfl)

end LifeHistoryProgram
