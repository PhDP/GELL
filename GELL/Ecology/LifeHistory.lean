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

**Offspring.** Everything selection sees in a life history is its expected offspring by age and
mode (`LifeHistory.offspring`): the events expected at each age, times the mean clutch, times the
probability of living to that age. It is a measure over ages, so that rates and point masses are
treated alike.

**Fitness.** In a population growing at rate `r`, offspring count by their share, the expected
share of the parent's genes they carry (`GeneticSystem.share`), and with weight `e^{-rx}` at the
age `x` they are produced (Euler–Lotka). In a stationary population (`r = 0`), fitness is the
expected lifetime reproduction `R₀`, at most the expected number of offspring, and half of it for a
diploid that only outcrosses, which must leave two offspring to replace itself. Fitness decreases
continuously with `r`, so that a life history that more than replaces itself has exactly one
growth rate, the rate `r` at which its fitness is `1` (`LifeHistory.existsUnique_isGrowthRate`).

**The forces of selection** (Hamilton 1966). The force of selection on survival past age `a` is the
weighted reproduction after `a`: a mortality pulse that kills a fraction `1 - c` of the individuals
reaching age `a` lowers fitness by exactly `(1 - c)` times this force. It is zero after the last
reproduction, so that selection does not see survival after a single breeding event. The force on
reproduction at age `a` is `e^{-ra} l(a)`. Both decline with age, the basis of the evolution of
senescence (Medawar 1952; Williams 1957; Hamilton 1966).

**Development.** A genome develops into a life history (`LifeHistoryProgram`): it maps the
environment the individual meets at each age to its survival, reproduction and traits at every age,
so that these respond to the drivers, the pools and the others (plasticity). Programs are causal
when the life history up to an age depends only on the environment met so far. The simplest ones
that take time read the environment once, before birth, as a seed or an embryo does
(`LifeHistoryProgram.early`). A genotype is fertile in an environment when the individual it
develops into there leaves offspring (`LifeHistoryProgram.FertileIn`).

**Examples.** With a constant hazard `μ` and continual reproduction contributing `c` per unit of
time, fitness is `c/(μ + r)`, so that the growth rate is `c - μ`, births minus deaths. A
semelparous individual that breeds once at age `a` has fitness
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

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The life history of an individual: its survival, its reproduction and its trait vector at
    every age. -/
@[ext] structure LifeHistory (D : Type*) where
  /-- The probability of living to each age. -/
  survival : Survival
  /-- Reproduction at each age. -/
  reproduction : Reproduction
  /-- The trait vector at each age. -/
  traits : Age → D → ℝ

namespace LifeHistory

variable {D : Type*} (h : LifeHistory D)

/-! ## Expected offspring -/

/-- The expected offspring of mode `m` by age: the number of offspring that an individual followed
    from its birth is expected to produce that way at given ages. At age `x`, it must be alive,
    with probability `l(x)`, and each event produces the mean clutch. -/
noncomputable def offspring (m : Mode) : Measure Age :=
  (h.reproduction.events m).withDensity fun x =>
    ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x)

private theorem density_nonneg (m : Mode) (x : Age) :
    0 ≤ h.survival x * h.reproduction.meanClutch m x :=
  mul_nonneg (h.survival.nonneg x) (h.reproduction.meanClutch_nonneg m x)

private theorem measurable_density (m : Mode) :
    Measurable fun x => ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x) :=
  (h.survival.antitone.measurable.mul (h.reproduction.measurable_meanClutch m)).ennreal_ofReal

/-- Sums over the expected offspring are sums over the expected events, each counted by the
    survival to its age and its mean clutch. -/
theorem lintegral_offspring (m : Mode) {F : Age → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(h.offspring m) =
      ∫⁻ x, ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x) * F x
        ∂(h.reproduction.events m) :=
  lintegral_withDensity_eq_lintegral_mul _ (h.measurable_density m) hF

/-- The same over the ages in `s`, for real weights. -/
theorem setIntegral_offspring (m : Mode) {s : Set Age} (hs : MeasurableSet s) (f : Age → ℝ) :
    ∫ x in s, f x ∂(h.offspring m) =
      ∫ x in s, h.survival x * h.reproduction.meanClutch m x * f x ∂(h.reproduction.events m) := by
  refine (setIntegral_withDensity_eq_setIntegral_toReal_smul (h.measurable_density m)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hs).trans ?_
  simp only [ENNReal.toReal_ofReal (h.density_nonneg m _), smul_eq_mul]

/-- The same over all ages. -/
theorem integral_offspring (m : Mode) (f : Age → ℝ) :
    ∫ x, f x ∂(h.offspring m) =
      ∫ x, h.survival x * h.reproduction.meanClutch m x * f x ∂(h.reproduction.events m) := by
  simpa using h.setIntegral_offspring m MeasurableSet.univ f

/-- Offspring come from events: none at ages at which no event is expected. -/
theorem offspring_eq_zero {m : Mode} {s : Set Age} (hs : h.reproduction.events m s = 0) :
    h.offspring m s = 0 :=
  withDensity_absolutelyContinuous _ _ hs

/-- No offspring before or at birth. -/
theorem offspring_Iic_zero (m : Mode) : h.offspring m (Iic 0) = 0 :=
  h.offspring_eq_zero (h.reproduction.events_Iic_zero m)

private theorem ae_offspring_pos (m : Mode) : ∀ᵐ x ∂(h.offspring m), 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  exact h.offspring_Iic_zero m

/-- The expected number of offspring over a lifetime, which may be infinite. -/
noncomputable def lifetimeOffspring : ℝ≥0∞ :=
  ∑ m, h.offspring m univ

/-- The expected births at ages in `(a, b]`: the offspring that the individual itself bears.
    An outcrossed offspring counts for the parent that bears it only, so that each birth counts
    once. -/
noncomputable def birthsBetween (a b : Age) : ℝ :=
  ∑ m ∈ Mode.bearing, (h.offspring m).real (Ioc a b)

/-- Expected births are never negative. -/
theorem birthsBetween_nonneg (a b : Age) : 0 ≤ h.birthsBetween a b :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

/-! ## Fitness -/

/-- The fitness of an individual in a population growing at rate `r`: its expected offspring, each
    counted by its share, the expected share of the individual's genes it carries, and weighted by
    `e^{-rx}` at the age `x` it is produced (Euler–Lotka). The shares are those of the genetic
    system (`GeneticSystem.share`). Fitness is `0` when the sum diverges (`HasFiniteFitness`). -/
noncomputable def fitness (share : Mode → ℝ) (r : ℝ) : ℝ :=
  ∑ m, share m * ∫ x, Real.exp (-r * x) ∂(h.offspring m)

/-- Fitness in a population growing at rate `r` is finite: the weighted offspring of every mode
    are integrable over ages. When they are not, `fitness` is `0`, the value Lean gives to an
    integral that diverges. -/
def HasFiniteFitness (r : ℝ) : Prop :=
  ∀ m, Integrable (fun x => Real.exp (-r * x)) (h.offspring m)

/-- The expected lifetime reproduction `R₀`: the expected offspring over a lifetime, each counted
    by its share. -/
noncomputable def lifetimeReproduction (share : Mode → ℝ) : ℝ :=
  ∑ m, share m * (h.offspring m).real univ

/-- **Fitness as an integral over ages**, in the form of Euler and Lotka: at each age `x`, events
    times mean clutch times survival `l(x)`, with weight `e^{-rx}`. -/
theorem fitness_eq (share : Mode → ℝ) (r : ℝ) :
    h.fitness share r = ∑ m, share m * ∫ x,
      Real.exp (-r * x) * h.survival x * h.reproduction.meanClutch m x
        ∂(h.reproduction.events m) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h.integral_offspring]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  ring

/-- In a stationary population, fitness is expected lifetime reproduction. -/
theorem fitness_zero (share : Mode → ℝ) : h.fitness share 0 = h.lifetimeReproduction share := by
  simp [fitness, lifetimeReproduction]

/-- Fitness is never negative. -/
theorem fitness_nonneg {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m) (r : ℝ) :
    0 ≤ h.fitness share r :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hs m) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- In a stationary population, fitness is finite exactly when the expected number of offspring
    is. -/
theorem hasFiniteFitness_zero_iff : h.HasFiniteFitness 0 ↔ h.lifetimeOffspring ≠ ∞ := by
  simp only [HasFiniteFitness, neg_zero, zero_mul, Real.exp_zero, lifetimeOffspring, ne_eq,
    ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun m => ?_
  rw [integrable_const_iff, isFiniteMeasure_iff, lt_top_iff_ne_top]
  simp

/-- An offspring carries at most all of a parent's genes: lifetime reproduction is at most the
    expected number of offspring. -/
theorem lifetimeReproduction_le_lifetimeOffspring {share : Mode → ℝ} (h₁ : ∀ m, share m ≤ 1) :
    ENNReal.ofReal (h.lifetimeReproduction share) ≤ h.lifetimeOffspring := by
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ =>
    mul_le_of_le_one_left measureReal_nonneg (h₁ m))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  exact Finset.sum_le_sum fun m _ => ENNReal.ofReal_toReal_le

/-- When all the offspring of an individual carry the same share `s` of its genes, its lifetime
    reproduction is `s` times its expected number of offspring. -/
theorem lifetimeReproduction_of_usesOnly {M : Finset Mode} (hR : h.reproduction.UsesOnly M)
    {share : Mode → ℝ} {s : ℝ} (hs : ∀ m ∈ M, share m = s) (hfin : h.lifetimeOffspring ≠ ∞) :
    h.lifetimeReproduction share = s * h.lifetimeOffspring.toReal := by
  have hm : ∀ m, h.offspring m univ ≠ ∞ := fun m =>
    ENNReal.sum_ne_top.mp hfin m (Finset.mem_univ m)
  rw [lifetimeOffspring, ENNReal.toReal_sum fun m _ => hm m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmM : m ∈ M
  · rw [hs m hmM]
    rfl
  · have h0 : h.offspring m univ = 0 := h.offspring_eq_zero (by simp [hR m hmM])
    simp [measureReal_def, h0]

/-- A diploid that only outcrosses, as a mother or as a father, carries half of its genes into each
    offspring: its lifetime reproduction is half its expected number of offspring, so it must leave
    two to replace itself. -/
theorem lifetimeReproduction_of_outcrossing
    (hR : h.reproduction.UsesOnly {.outcrossed, .sired}) {share : Mode → ℝ}
    (hout : share .outcrossed = 1 / 2) (hsir : share .sired = 1 / 2)
    (hfin : h.lifetimeOffspring ≠ ∞) :
    h.lifetimeReproduction share = h.lifetimeOffspring.toReal / 2 := by
  rw [h.lifetimeReproduction_of_usesOnly hR (s := 1 / 2) (by simp [hout, hsir]) hfin]
  ring

/-- An individual that only reproduces clonally passes all its genes to each offspring: its
    lifetime reproduction is its expected number of offspring. -/
theorem lifetimeReproduction_of_clonal (hR : h.reproduction.UsesOnly {.clonal})
    {share : Mode → ℝ} (hs : share .clonal = 1) (hfin : h.lifetimeOffspring ≠ ∞) :
    h.lifetimeReproduction share = h.lifetimeOffspring.toReal := by
  rw [h.lifetimeReproduction_of_usesOnly hR (s := 1) (by simp [hs]) hfin, one_mul]

/-- An individual with a positive fitness is expected to leave offspring. -/
theorem lifetimeOffspring_pos_of_fitness_pos {share : Mode → ℝ} {r : ℝ}
    (hpos : 0 < h.fitness share r) : 0 < h.lifetimeOffspring := by
  by_contra h0
  have hm : ∀ m, h.offspring m = 0 := fun m => Measure.measure_univ_eq_zero.mp
    ((Finset.sum_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (not_lt.mp h0))) m (Finset.mem_univ m))
  simp [fitness, hm] at hpos

/-! ## The growth rate -/

private theorem exp_le_exp_of_pos {r r' x : ℝ} (hr : r ≤ r') (hx : 0 < x) :
    Real.exp (-r' * x) ≤ Real.exp (-r * x) :=
  Real.exp_le_exp.mpr (by nlinarith)

private theorem measurable_weight (r : ℝ) : Measurable fun x : ℝ => Real.exp (-r * x) :=
  Real.measurable_exp.comp (measurable_const_mul _)

/-- Fitness that is finite in a population stays finite in one that grows faster. -/
theorem HasFiniteFitness.mono {h : LifeHistory D} {r r' : ℝ} (hfin : h.HasFiniteFitness r)
    (hr : r ≤ r') : h.HasFiniteFitness r' := fun m =>
  (hfin m).mono' (measurable_weight r').aestronglyMeasurable (by
    filter_upwards [h.ae_offspring_pos m] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_le_exp_of_pos hr hx)

/-- The faster the population grows, the lower the fitness of a life history. -/
theorem fitness_le_of_le {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m) {r r' : ℝ} (hr : r ≤ r')
    (hfin : h.HasFiniteFitness r) : h.fitness share r' ≤ h.fitness share r :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (integral_mono_ae (hfin.mono hr m) (hfin m) (by
      filter_upwards [h.ae_offspring_pos m] with x hx using exp_le_exp_of_pos hr hx)) (hs m)

/-- Strictly lower, for a life history that leaves offspring. -/
theorem fitness_lt_of_lt {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m) {r r' : ℝ} (hr : r < r')
    (hfin : h.HasFiniteFitness r) (hpos : 0 < h.fitness share r) :
    h.fitness share r' < h.fitness share r := by
  -- Some mode contributes to fitness.
  obtain ⟨m, hm⟩ : ∃ m, 0 < share m * ∫ x, Real.exp (-r * x) ∂(h.offspring m) := by
    by_contra hcon
    push Not at hcon
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun m _ => hcon m))
  have hshare : 0 < share m := (hs m).lt_of_ne fun h0 => by simp [← h0] at hm
  have hν : 0 < h.offspring m (Ioi 0) := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have huniv : h.offspring m univ = 0 := by
      rw [← Iic_union_Ioi (a := (0 : ℝ))]
      exact measure_union_null (h.offspring_Iic_zero m) h0
    simp [Measure.measure_univ_eq_zero.mp huniv] at hm
  refine Finset.sum_lt_sum (fun m _ => mul_le_mul_of_nonneg_left
    (integral_mono_ae (hfin.mono hr.le m) (hfin m) (by
      filter_upwards [h.ae_offspring_pos m] with x hx using exp_le_exp_of_pos hr.le hx)) (hs m))
    ⟨m, Finset.mem_univ m, mul_lt_mul_of_pos_left ?_ hshare⟩
  rw [← sub_pos, ← integral_sub (hfin m) (hfin.mono hr.le m)]
  refine (integral_pos_iff_support_of_nonneg_ae (by
      filter_upwards [h.ae_offspring_pos m] with x hx
      exact sub_nonneg.mpr (exp_le_exp_of_pos hr.le hx))
    ((hfin m).sub (hfin.mono hr.le m))).mpr
      (hν.trans_le (measure_mono fun x (hx : 0 < x) => ?_))
  exact (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))).ne'

/-- Fitness changes continuously with the growth rate of the population. -/
theorem continuousOn_fitness (share : Mode → ℝ) {r₀ : ℝ} (hfin : h.HasFiniteFitness r₀) :
    ContinuousOn (h.fitness share) (Ici r₀) := by
  refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul
    (continuousOn_of_dominated (bound := fun x => Real.exp (-r₀ * x))
      (fun r _ => (measurable_weight r).aestronglyMeasurable) (fun r hr => ?_) (hfin m)
        (ae_of_all _ fun x => ?_))
  · filter_upwards [h.ae_offspring_pos m] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_le_exp_of_pos hr hx
  · exact (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn

/-- In a population that grows ever faster, the fitness of every life history vanishes. -/
theorem tendsto_fitness_atTop (share : Mode → ℝ) {r₀ : ℝ} (hfin : h.HasFiniteFitness r₀) :
    Tendsto (h.fitness share) atTop (𝓝 0) := by
  have hm : ∀ m, Tendsto (fun r => ∫ x, Real.exp (-r * x) ∂(h.offspring m)) atTop (𝓝 0) :=
    fun m => by
      have := tendsto_integral_filter_of_dominated_convergence (μ := h.offspring m) (l := atTop)
        (F := fun r x => Real.exp (-r * x)) (f := fun _ => 0) (fun x => Real.exp (-r₀ * x))
        (Eventually.of_forall fun r => (measurable_weight r).aestronglyMeasurable) (by
          filter_upwards [eventually_ge_atTop r₀] with r hr
          filter_upwards [h.ae_offspring_pos m] with x hx
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact exp_le_exp_of_pos hr hx) (hfin m) (by
          filter_upwards [h.ae_offspring_pos m] with x hx
          refine Real.tendsto_exp_atBot.comp ?_
          exact (tendsto_neg_atTop_atBot).atBot_mul_const hx)
      simpa using this
  rw [show (0 : ℝ) = ∑ m : Mode, share m * 0 by simp]
  exact tendsto_finsetSum Finset.univ fun m _ => (hm m).const_mul (share m)

/-- `r` is a growth rate of the life history: in a population growing at rate `r`, its fitness is
    exactly `1` (the characteristic equation of Euler and Lotka). -/
def IsGrowthRate (share : Mode → ℝ) (r : ℝ) : Prop :=
  h.HasFiniteFitness r ∧ h.fitness share r = 1

/-- A life history has at most one growth rate. -/
theorem IsGrowthRate.unique {h : LifeHistory D} {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m)
    {r r' : ℝ} (hr : h.IsGrowthRate share r) (hr' : h.IsGrowthRate share r') : r = r' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.fitness_lt_of_lt hs hlt hr.1 (by rw [hr.2]; exact one_pos)
    rw [hr.2, hr'.2] at this
    exact lt_irrefl _ this
  · have := h.fitness_lt_of_lt hs hlt hr'.1 (by rw [hr'.2]; exact one_pos)
    rw [hr.2, hr'.2] at this
    exact lt_irrefl _ this

/-- **The growth rate exists and is unique**: a life history that at least replaces itself in a
    population growing at some rate `r₀` has exactly one growth rate, at least `r₀`. With
    `r₀ = 0`, a life history with `R₀ ≥ 1` has exactly one growth rate, and it is not negative. -/
theorem existsUnique_isGrowthRate {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m) {r₀ : ℝ}
    (hfin : h.HasFiniteFitness r₀) (h1 : 1 ≤ h.fitness share r₀) :
    ∃! r, r₀ ≤ r ∧ h.IsGrowthRate share r := by
  obtain ⟨R, hR, hR₀⟩ := (((h.tendsto_fitness_atTop share hfin).eventually_lt_const
    zero_lt_one).and (eventually_ge_atTop r₀)).exists
  obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc' hR₀
    ((h.continuousOn_fitness share hfin).mono Icc_subset_Ici_self) ⟨hR.le, h1⟩
  have hgr : h.IsGrowthRate share r := ⟨hfin.mono hr.1, hr1⟩
  exact ⟨r, ⟨hr.1, hgr⟩, fun r' hr' => hr'.2.unique hs hgr⟩

/-- The growth rate is not negative exactly when the individual at least replaces itself,
    `R₀ ≥ 1`. -/
theorem IsGrowthRate.nonneg_iff {h : LifeHistory D} {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m)
    {r : ℝ} (hr : h.IsGrowthRate share r) (hfin : h.HasFiniteFitness 0) :
    0 ≤ r ↔ 1 ≤ h.lifetimeReproduction share := by
  rw [← fitness_zero, ← hr.2]
  constructor
  · exact fun h0 => h.fitness_le_of_le hs h0 hfin
  · intro h1
    by_contra hneg
    exact absurd (h.fitness_lt_of_lt hs (not_le.mp hneg) hr.1 (by rw [hr.2]; exact one_pos))
      (not_lt.mpr h1)

/-! ## The forces of selection -/

/-- Hamilton's force of selection on reproduction at age `a`: the weight `e^{-ra} l(a)` of
    reproduction at that age in fitness. -/
noncomputable def fecundityForce (r a : ℝ) : ℝ :=
  Real.exp (-r * a) * h.survival a

/-- Fitness weighs reproduction at each age by the force of selection on reproduction at that
    age. -/
theorem fitness_eq_sum_fecundityForce (share : Mode → ℝ) (r : ℝ) :
    h.fitness share r = ∑ m, share m * ∫ x,
      h.fecundityForce r x * h.reproduction.meanClutch m x ∂(h.reproduction.events m) :=
  h.fitness_eq share r

/-- The force of selection on reproduction declines with age in a population that is not
    shrinking (Hamilton 1966). -/
theorem fecundityForce_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (h.fecundityForce r) :=
  fun a b hab => mul_le_mul
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hab hr]))
    (h.survival.antitone hab)
    (h.survival.nonneg b) (Real.exp_pos _).le

/-- Hamilton's force of selection on survival past age `a`: the offspring expected after `a`,
    counted by share and weighted by `e^{-rx}`. -/
noncomputable def survivalForce (share : Mode → ℝ) (r a : ℝ) : ℝ :=
  ∑ m, share m * ∫ x in Ioi a, Real.exp (-r * x) ∂(h.offspring m)

/-- Survival past birth carries all of fitness. -/
theorem survivalForce_zero (share : Mode → ℝ) (r : ℝ) :
    h.survivalForce share r 0 = h.fitness share r := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Measure.restrict_eq_self_of_ae_mem (h.ae_offspring_pos m)]

/-- The force of selection on survival declines with age (Hamilton 1966). -/
theorem survivalForce_le {share : Mode → ℝ} (hs : ∀ m, 0 ≤ share m) {r a b : ℝ} (hab : a ≤ b)
    (hfin : h.HasFiniteFitness r) : h.survivalForce share r b ≤ h.survivalForce share r a :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (hfin m).integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (ae_of_all _ fun x (hx : x ∈ Ioi b) => Ioi_subset_Ioi hab hx)) (hs m)

/-- Selection does not see survival after the last reproduction: the force of selection on
    survival past an age after which the individual never reproduces is zero. -/
theorem survivalForce_eq_zero (share : Mode → ℝ) {r b : ℝ}
    (hb : ∀ m, h.reproduction.events m (Ioi b) = 0) : h.survivalForce share r b = 0 :=
  Finset.sum_eq_zero fun m _ => by
    rw [setIntegral_measure_zero _ (h.offspring_eq_zero (hb m)), mul_zero]

/-- The life history with a mortality pulse at age `a`: a fraction `1 - c` of the individuals
    reaching age `a` die there, after reproducing at that age. -/
noncomputable def mortalityPulse (a c : Age) (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    LifeHistory D :=
  { h with survival := h.survival.pulse a c ha hc₀ hc₁ }

/-- After a mortality pulse at age `a`, the offspring expected up to `a` are the same, and those
    expected after `a` are reduced to the fraction `c` that lives past it. -/
theorem offspring_mortalityPulse {a c : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (m : Mode) :
    (h.mortalityPulse a c ha hc₀ hc₁).offspring m =
      (h.offspring m).restrict (Iic a) + ENNReal.ofReal c • (h.offspring m).restrict (Ioi a) := by
  have hD := h.measurable_density m
  have hdens : (fun x => ENNReal.ofReal ((h.mortalityPulse a c ha hc₀ hc₁).survival x *
      (h.mortalityPulse a c ha hc₀ hc₁).reproduction.meanClutch m x)) =
      (Iic a).indicator (fun x => ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x)) +
        ENNReal.ofReal c • (Ioi a).indicator
          (fun x => ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x)) := by
    funext x
    by_cases hx : x ≤ a
    · simp [mortalityPulse, Survival.pulse, hx]
    · simp [mortalityPulse, Survival.pulse, hx, not_le.mp hx, mul_assoc, ENNReal.ofReal_mul hc₀]
  rw [offspring, hdens, withDensity_add_left (hD.indicator measurableSet_Iic),
    withDensity_smul _ (hD.indicator measurableSet_Ioi), withDensity_indicator measurableSet_Iic,
    withDensity_indicator measurableSet_Ioi, ← restrict_withDensity measurableSet_Iic,
    ← restrict_withDensity measurableSet_Ioi]
  rfl

/-- The force of selection on survival is exact: a mortality pulse that kills a fraction `1 - c`
    of the individuals reaching age `a` lowers fitness by `(1 - c)` times the force of selection on
    survival past `a`. -/
theorem fitness_mortalityPulse (share : Mode → ℝ) {r a c : ℝ} (ha : 0 ≤ a) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hfin : h.HasFiniteFitness r) :
    (h.mortalityPulse a c ha hc₀ hc₁).fitness share r =
      h.fitness share r - (1 - c) * h.survivalForce share r a := by
  simp only [fitness, survivalForce, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h.offspring_mortalityPulse ha hc₀ hc₁ m, integral_add_measure (hfin m).integrableOn
    ((hfin m).integrableOn.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    ENNReal.toReal_ofReal hc₀, ← integral_add_compl (measurableSet_Iic (a := a)) (hfin m),
    compl_Iic, smul_eq_mul]
  ring

/-! ## Examples -/

/-- A life history with a constant hazard `μ` (exponential survival), reproduction `R` and constant
    traits `z`. -/
noncomputable def constant (μ : ℝ) (hμ : 0 ≤ μ) (R : Reproduction) (z : D → ℝ) : LifeHistory D :=
  ⟨Survival.constantHazard μ hμ, R, fun _ => z⟩

/-- The same life history, with traits at `0` and empty clutches before birth. -/
noncomputable def fromBirth : LifeHistory D :=
  ⟨h.survival, h.reproduction.fromBirth, fun a => if 0 ≤ a then h.traits a else 0⟩

/-- What is said of the time before birth does not matter to the offspring of an individual. -/
theorem offspring_fromBirth (m : Mode) : h.fromBirth.offspring m = h.offspring m := by
  refine withDensity_congr_ae ?_
  have hpos : ∀ᵐ x ∂(h.reproduction.events m), 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    exact h.reproduction.events_Iic_zero m
  filter_upwards [hpos] with x hx
  have hc : h.fromBirth.reproduction.clutch m x = h.reproduction.clutch m x := ite_eq_left hx.le
  rw [Reproduction.meanClutch, hc]
  rfl

/-- A life in which nothing happens: no mortality, no reproduction, and traits at `0`. -/
noncomputable def inert : LifeHistory D :=
  constant 0 le_rfl Reproduction.sterile 0

private theorem integrand_constant (μ r k : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-r * x) * Real.exp (-(μ * max x 0)) * k = k * Real.exp (-(μ + r) * x) := by
  rw [max_eq_left hx.le, show -(μ + r) * x = -r * x + -(μ * x) by ring, Real.exp_add]
  ring

/-- With a constant hazard `μ` and continual reproduction, fitness is finite in every population
    that grows at a rate `r` above `-μ`. -/
theorem hasFiniteFitness_constant {μ : ℝ} (hμ : 0 ≤ μ) {R : Reproduction} {share : Mode → ℝ}
    {c : ℝ} (hR : R.IsContinual share c) (z : D → ℝ) {r : ℝ} (hμr : 0 < μ + r) :
    (constant μ hμ R z).HasFiniteFitness r := by
  obtain ⟨β, k, hβ, hk, -⟩ := hR
  intro m
  rw [offspring, integrable_withDensity_iff_integrable_smul' ((constant μ hμ R z).measurable_density
    m) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal ((constant μ hμ R z).density_nonneg m _), smul_eq_mul]
  change Integrable _ (R.events m)
  rw [hβ]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Ioi (a := -(μ + r)) (by linarith) 0).const_mul (k m))
    (fun x hx => ?_) measurableSet_Ioi
  rw [← integrand_constant μ r (k m) hx, ← hk m x]
  simp only [constant, Survival.constantHazard]
  ring

/-- With a constant hazard `μ` and continual reproduction contributing `c` per unit of time,
    fitness is `c/(μ + r)`. -/
theorem fitness_constant {μ : ℝ} (hμ : 0 ≤ μ) {R : Reproduction} {share : Mode → ℝ} {c : ℝ}
    (hR : R.IsContinual share c) (z : D → ℝ) {r : ℝ} (hμr : 0 < μ + r) :
    (constant μ hμ R z).fitness share r = c / (μ + r) := by
  obtain ⟨β, k, hβ, hk, hc⟩ := hR
  have hexp : ∀ k' : ℝ, ∫ x in Ioi 0, Real.exp (-r * x) * Real.exp (-(μ * max x 0)) * k' =
      k' / (μ + r) := fun k' => by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => k' * Real.exp (-(μ + r) * x))
      fun x hx => integrand_constant μ r k' hx, integral_const_mul,
      integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  rw [fitness_eq]
  simp only [constant, hβ, hk, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  simp only [Survival.constantHazard]
  simp only [hexp, ← hc, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- In a stationary population, expected lifetime reproduction is the contribution per unit of
    time times the expected lifespan `1/μ`. -/
theorem lifetimeReproduction_constant {μ : ℝ} (hμ : 0 < μ) {R : Reproduction} {share : Mode → ℝ}
    {c : ℝ} (hR : R.IsContinual share c) (z : D → ℝ) :
    (constant μ hμ.le R z).lifetimeReproduction share = c / μ := by
  rw [← fitness_zero, fitness_constant hμ.le hR z (by linarith), add_zero]

/-- An individual with a constant hazard `μ > 0` and continual reproduction contributing `c` per
    unit of time replaces itself in a stationary population exactly when `c ≥ μ`. -/
theorem one_le_lifetimeReproduction_constant_iff {μ : ℝ} (hμ : 0 < μ) {R : Reproduction}
    {share : Mode → ℝ} {c : ℝ} (hR : R.IsContinual share c) (z : D → ℝ) :
    1 ≤ (constant μ hμ.le R z).lifetimeReproduction share ↔ μ ≤ c := by
  rw [lifetimeReproduction_constant hμ hR z, le_div_iff₀ hμ, one_mul]

/-- **Births minus deaths**: with a constant hazard `μ` and continual reproduction contributing
    `c > 0` per unit of time, the growth rate is `c - μ`. -/
theorem isGrowthRate_constant {μ : ℝ} (hμ : 0 ≤ μ) {R : Reproduction} {share : Mode → ℝ} {c : ℝ}
    (hc : 0 < c) (hR : R.IsContinual share c) (z : D → ℝ) :
    (constant μ hμ R z).IsGrowthRate share (c - μ) := by
  have hpos : 0 < μ + (c - μ) := by linarith
  refine ⟨hasFiniteFitness_constant hμ hR z hpos, ?_⟩
  rw [fitness_constant hμ hR z hpos, add_sub_cancel, div_self hc.ne']

/-- **Fitness is linear in the clutches.** An individual that breeds at finitely many ages has
    the fitness `∑ share m · e^{-ra} l(a) · mean clutch` over its breeding events: each mean
    clutch counts by the share of its mode and the survival to its age, discounted by growth. -/
theorem fitness_atAges (l : Survival) (z : Age → D → ℝ) (ages : Mode → Finset Age)
    (hpos : ∀ m, ∀ a ∈ ages m, 0 < a) (κ : Mode → Age → PMF ℕ)
    (hκ : ∀ m a, Summable fun n : ℕ => (n : ℝ) * (κ m a n).toReal) (share : Mode → ℝ) (r : ℝ) :
    (⟨l, Reproduction.atAges ages hpos κ hκ, z⟩ : LifeHistory D).fitness share r =
      ∑ m, ∑ a ∈ ages m, share m * (Real.exp (-r * a) * l a * clutchMean (κ m a)) := by
  rw [fitness_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (share m * ·) ?_
  change ∫ x, Real.exp (-r * x) * l x *
      clutchMean (if x ∈ ages m then κ m x else PMF.pure 0) ∂(∑ a ∈ ages m, Measure.dirac a) = _
  rw [integral_finsetSum_measure fun a _ => integrable_dirac eNorm_lt_top]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [integral_dirac, ite_eq_left ha]

/-- A semelparous individual, breeding once at age `a`, has fitness
    `share · e^{-ra} l(a) · mean clutch`: only its survival to `a` matters. -/
theorem fitness_semelparous (l : Survival) (z : Age → D → ℝ) {m : Mode} {a : Age} (ha : 0 < a)
    {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (share : Mode → ℝ) (r : ℝ) :
    (⟨l, Reproduction.semelparous m a ha κ hκ, z⟩ : LifeHistory D).fitness share r =
      share m * (Real.exp (-r * a) * l a * clutchMean κ) := by
  rw [Reproduction.semelparous, fitness_atAges,
    Finset.sum_eq_single m (fun m' _ hm' => by simp [hm'])
      (fun hm => absurd (Finset.mem_univ m) hm)]
  simp

/-- A semelparous individual, breeding once at age `a`, is expected to leave `l(a) · mean clutch`
    offspring over its life. -/
theorem lifetimeOffspring_semelparous (l : Survival) (z : Age → D → ℝ) {m : Mode} {a : Age}
    (ha : 0 < a) {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) :
    (⟨l, Reproduction.semelparous m a ha κ hκ, z⟩ : LifeHistory D).lifetimeOffspring =
      ENNReal.ofReal (l a * clutchMean κ) := by
  classical
  set h : LifeHistory D := ⟨l, Reproduction.semelparous m a ha κ hκ, z⟩ with hh
  have hone : ∀ m', h.offspring m' univ =
      if m' = m then ENNReal.ofReal (l a * clutchMean κ) else 0 := fun m' => by
    rw [← lintegral_one, lintegral_offspring _ _ measurable_const,
      show h.reproduction.events m' = _ from Reproduction.events_semelparous m a ha κ hκ m']
    split_ifs with hm
    · subst hm
      have hclutch : h.reproduction.meanClutch m' a = clutchMean κ := by
        change clutchMean (if a ∈ (if m' = m' then {a} else ∅ : Finset Age) then κ else
          PMF.pure 0) = _
        simp
      rw [lintegral_dirac, hclutch, mul_one]
    · rw [lintegral_zero_measure]
  rw [lifetimeOffspring, Finset.sum_congr rfl fun m' _ => hone m',
    Finset.sum_ite_eq' Finset.univ m, ite_eq_left (Finset.mem_univ m)]

/-- After a single breeding event at age `a`, the force of selection on survival is zero. -/
theorem survivalForce_semelparous (l : Survival) (z : Age → D → ℝ) {m : Mode} {a : Age}
    (ha : 0 < a) {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal)
    (share : Mode → ℝ) (r : ℝ) {b : Age} (hab : a ≤ b) :
    (⟨l, Reproduction.semelparous m a ha κ hκ, z⟩ : LifeHistory D).survivalForce share r b = 0 :=
  survivalForce_eq_zero _ share fun m' => by
    simp only [Reproduction.events_semelparous]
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
    events up to `a`. Responses that take time, as most developmental responses do, have a
    positive delay. -/
def RespondsWithDelay (dev : LifeHistoryProgram S G K P D) (δ : ℝ) : Prop :=
  ∀ s g (σ σ' : Age → Environment S K P D) a, (∀ b ≤ a - δ, σ b = σ' b) →
    (dev s g σ).survival a = (dev s g σ').survival a ∧
      (dev s g σ).traits a = (dev s g σ').traits a ∧
        ∀ m, (dev s g σ).reproduction.clutch m a = (dev s g σ').reproduction.clutch m a ∧
          ((dev s g σ).reproduction.events m).restrict (Iic a) =
            ((dev s g σ').reproduction.events m).restrict (Iic a)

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

/-- Development whose survival responds to the drivers only, neither to the pools nor to the
    other individuals. -/
def SurvivalFollowsDrivers (dev : LifeHistoryProgram S G K P D) : Prop :=
  ∀ s g (σ σ' : Age → Environment S K P D), (∀ a, (σ a).drivers = (σ' a).drivers) →
    (dev s g σ).survival = (dev s g σ').survival

/-- Nobody reproduces up to age `α`, whatever its genome and its environment: `α` bounds the age
    at maturity from below. -/
def MaturesAfter (dev : LifeHistoryProgram S G K P D) (α : Age) : Prop :=
  ∀ s g (σ : Age → Environment S K P D) m, (dev s g σ).reproduction.events m (Iic α) = 0

/-- A genotype is fertile in the environment `σ` when the individual it develops into there leaves
    offspring: it is viable and fertile. -/
def FertileIn (dev : LifeHistoryProgram S G K P D) (σ : Age → Environment S K P D)
    (g : Sigma G) : Prop :=
  0 < (dev g.1 g.2 σ).lifetimeOffspring

/-- **Development fixed before birth.** Whatever the individual meets later, it has the life history
    `f` that its genome makes in the environment that it met at age `-δ`, when it was an embryo or
    a seed. Before its birth, its traits are `0`. -/
noncomputable def early (f : (s : S) → G s → Environment S K P D → LifeHistory D) (δ : ℝ) :
    LifeHistoryProgram S G K P D :=
  fun s g σ => (f s g (σ (-δ))).fromBirth

/-- **Development fixed before birth takes time**: it responds with the delay between the
    environment that it reads and birth, however it reads it. -/
theorem respondsWithDelay_early (f : (s : S) → G s → Environment S K P D → LifeHistory D)
    (δ : ℝ) : (early f δ).RespondsWithDelay δ := by
  intro s g σ σ' a hσ
  rcases le_or_gt 0 a with ha | ha
  · rw [early, early, hσ (-δ) (by linarith)]
    exact ⟨rfl, rfl, fun m => ⟨rfl, rfl⟩⟩
  · have hev : ∀ (h : LifeHistory D) m, (h.reproduction.events m).restrict (Iic a) = 0 :=
      fun h m => Measure.restrict_eq_zero.mpr
        (measure_mono_null (Iic_subset_Iic.mpr ha.le) (h.reproduction.events_Iic_zero m))
    refine ⟨?_, ?_, fun m => ⟨?_, (hev _ m).trans (hev _ m).symm⟩⟩
    · rw [Survival.eq_one_of_nonpos _ ha.le, Survival.eq_one_of_nonpos _ ha.le]
    · exact (ite_eq_right ha.not_ge).trans (ite_eq_right ha.not_ge).symm
    · exact (ite_eq_right ha.not_ge).trans (ite_eq_right ha.not_ge).symm

/-- When no life that a genome can make has reproduction up to age `α`, neither has development
    fixed before birth. -/
theorem maturesAfter_early {f : (s : S) → G s → Environment S K P D → LifeHistory D} {α : Age}
    (h : ∀ s g e m, (f s g e).reproduction.events m (Iic α) = 0) (δ : ℝ) :
    (early f δ).MaturesAfter α :=
  fun s g σ m => h s g (σ (-δ)) m

end LifeHistoryProgram
