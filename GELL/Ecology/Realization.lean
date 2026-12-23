module

public import GELL.Ecology.Ecosystem
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Realizations

An ecosystem describes expected dynamics: each individual counts with the probability that it is
alive. A realization is one outcome, in which every individual is alive or dead and has a whole
number of offspring (`Community.realize`, from the realized lives of `GELL.Ecology.RealizedLife`).
It is an ecosystem like any other, so every result about ecosystems applies to realizations. Each
individual lives until its probability of being alive falls below its draw
(`Individual.aliveProb_realize`), and expected abundances become numbers of individuals alive
(`Community.expectedAbundance_realize`).

**The mean of the realizations.** With fair draws, independent for each chance event of each
individual (`isFair_fairDraws` shows that they exist), the expected community is the mean of its
realizations for every quantity that is a sum over individuals: the totals
(`Community.integral_expectedTotal_realize`), hence the abundances and the impacts on given pools
(`Community.integral_expectedAbundance_realize`, `Ecosystem.integral_totalImpact_realize`), and
the births (`Community.integral_expectedBirths_realize`). It is not the mean of nonlinear
responses. A response that is convex in the number of individuals alive, such as a hazard that
accelerates with crowding, is on average over realizations at least the response to the expected
number of individuals (Jensen's inequality, `Community.le_integral_convex`): the expected
community underestimates it.

**Demographic chance.** The variance of a total over realizations is
`∑ i, w i ^ 2 * p i * (1 - p i)`, with `p i` the probability that individual `i` is alive and
`w i` its contribution (`Community.variance_expectedTotal_realize`). When contributions are
between `0` and `M` it is at most `M` times the expected total
(`Community.variance_expectedTotal_realize_le`), so that the squared coefficient of variation is
at most `M` over the expected total: the *bound* falls as individuals are added (Doak et al. 1998).

**Development in a realization.** A realization can also develop on its own: the individuals live
and breed as drawn from what they develop in the environment that they actually meet, among the
individuals alive (`Ecosystem.IsRealizedDeveloped`). It is development with a program for each
individual, so the results on development apply: with a delay and pools that follow the
individuals by a causal rule, realizations are well posed (`Ecosystem.existsUnique_realized`,
`Ecosystem.existsUnique_perceived_realized`). The births are those given with the individuals; in
`GELL.Ecology.Births` they are generated.

## References

* Doak, D. F. et al. (1998). The statistical inevitability of stability-diversity relationships in
  community ecology. *Am. Nat.* 151, 264–276.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S K P D ι : Type*} {G : S → Type*}

namespace Community

variable (C : Community S G D ι)

/-- The realization of a community drawn by `ω`: the life of each individual is drawn from its life
    history. -/
noncomputable def realize (ω : ι → Chance → Draw) : Community S G D ι where
  individual i := (C i).realize (ω i)
  finite_born := C.finite_born

variable (ω : ι → Chance → Draw)

/-- A realization has the same individuals born by any time. -/
@[simp] theorem bornBy_realize (t : Time) : (C.realize ω).bornBy t = C.bornBy t :=
  rfl

/-- A realization keeps the members of every species. -/
@[simp] theorem members_realize (s : S) (t : Time) : (C.realize ω).members s t = C.members s t :=
  rfl

/-- Realizing a realization again changes nothing. -/
theorem realize_realize (ω' : ι → Chance → Draw) : (C.realize ω).realize ω' = C.realize ω :=
  Community.ext (funext fun i => (C i).realize_realize (ω i) (ω' i))

/-- In a realization, the individuals present are those whose draw is at most their probability of
    being alive. -/
theorem mem_present_realize {t : Time} {i : ι} :
    i ∈ (C.realize ω).present t ↔ (ω i .death : ℝ) ≤ (C i).aliveProb t := by
  rw [mem_present]
  change 0 < ((C i).realize (ω i)).aliveProb t ↔ _
  rw [Individual.aliveProb_realize]
  split_ifs with h <;> simp [h]

/-- In a realization, expected totals are totals over the individuals alive. -/
theorem expectedTotal_realize (t : Time) (f : ι → ℝ) :
    (C.realize ω).expectedTotal t f = ∑ i ∈ (C.realize ω).present t, f i := by
  rw [expectedTotal, present, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (C i).aliveProb_realize_eq_zero_or_one (ω i) t with h | h
  · rw [show ((C.realize ω) i).aliveProb t = 0 from h, zero_mul, ite_eq_right (lt_irrefl _)]
  · rw [show ((C.realize ω) i).aliveProb t = 1 from h, one_mul, ite_eq_left one_pos]

open Classical in
/-- In a realization, the expected abundance of a species is the number of its members alive. -/
theorem expectedAbundance_realize (s : S) (t : Time) :
    (C.realize ω).expectedAbundance s t =
      ((C.realize ω).present t |>.filter fun i => (C i).species = s).card := by
  rw [expectedAbundance_eq_sum, Finset.card_filter, Nat.cast_sum, present, members,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if (C i).species = s then ((C.realize ω) i).aliveProb t else 0) =
    if 0 < ((C.realize ω) i).aliveProb t then ((if (C i).species = s then 1 else 0 : ℕ) : ℝ) else 0
  rcases (C i).aliveProb_realize_eq_zero_or_one (ω i) t with h | h
  · rw [show ((C.realize ω) i).aliveProb t = 0 from h]
    simp
  · rw [show ((C.realize ω) i).aliveProb t = 1 from h, ite_eq_left one_pos]
    split_ifs <;> simp

/-! ## The mean of the realizations -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : ι × Chance → Ω → Draw}

/-- The realization drawn in outcome `o`. -/
noncomputable abbrev realization (X : ι × Chance → Ω → Draw) (o : Ω) : Community S G D ι :=
  C.realize fun i c => X (i, c) o

/-- The draws of one individual are fair. -/
theorem _root_.IsFair.individual (hX : IsFair X Pr) (i : ι) : IsFair (fun c => X (i, c)) Pr :=
  hX.precomp fun _ _ h => (Prod.mk.inj h).2

omit [MeasurableSpace Ω] in
/-- Whether an individual is alive, as a function of its draw. -/
private theorem aliveProb_realization (o : Ω) (i : ι) (t : Time) :
    (C.realization X o i).aliveProb t =
      if (X (i, .death) o : ℝ) ≤ (C i).aliveProb t then 1 else 0 :=
  (C i).aliveProb_realize _ t

/-- Being alive or not, as a function of a draw, is measurable. -/
private theorem measurable_ite_draw_le (p : ℝ) :
    Measurable fun u : Draw => if (u : ℝ) ≤ p then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_le measurable_subtypeVal measurable_const) measurable_const
    measurable_const

/-- Whether an individual is alive at a time is measurable in the outcome. -/
theorem measurable_aliveProb_realization (hX : IsFair X Pr) (i : ι) (t : Time) :
    Measurable fun o => (C.realization X o i).aliveProb t := by
  simp only [aliveProb_realization]
  exact (measurable_ite_draw_le _).comp (hX.uniform _).measurable

/-- Whether an individual is alive at a time is integrable over outcomes. -/
theorem integrable_aliveProb_realization (hX : IsFair X Pr) (i : ι) (t : Time) :
    Integrable (fun o => (C.realization X o i).aliveProb t) Pr := by
  have hP : IsProbabilityMeasure Pr := hX.indep.isProbabilityMeasure
  refine Integrable.of_bound (C.measurable_aliveProb_realization hX i t).aestronglyMeasurable 1
    (ae_of_all _ fun o => ?_)
  rw [Real.norm_of_nonneg (Individual.aliveProb_nonneg _ t)]
  exact Individual.aliveProb_le_one _ t

/-- **The probability of being alive is the mean, over realizations, of being alive.** -/
theorem integral_aliveProb_realization (hX : IsFair X Pr) (i : ι) (t : Time) :
    ∫ o, (C.realization X o i).aliveProb t ∂Pr = (C i).aliveProb t := by
  have hp := (C i).aliveProb_nonneg t
  have heq : ∀ o, (C.realization X o i).aliveProb t =
      (if ENNReal.ofReal (X (i, .death) o) ≤ ENNReal.ofReal ((C i).aliveProb t) then
        (1 : ℝ≥0∞) else 0).toReal := fun o => by
    rw [aliveProb_realization]
    have hiff := ENNReal.ofReal_le_ofReal_iff (p := (X (i, .death) o : ℝ)) hp
    by_cases h : (X (i, .death) o : ℝ) ≤ (C i).aliveProb t
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), ENNReal.toReal_one]
    · rw [ite_eq_right h, ite_eq_right (hiff.not.mpr h), ENNReal.toReal_zero]
  have hm := Draw.measurable_ite_le (ENNReal.ofReal ((C i).aliveProb t))
  simp only [heq]
  refine (integral_toReal (hm.comp (hX.uniform (i, .death)).measurable).aemeasurable
    (ae_of_all _ fun o => ?_)).trans ?_
  · dsimp only [Function.comp_apply]
    split_ifs <;> simp
  · refine (congrArg ENNReal.toReal (hX.lintegral_one (i, .death) hm)).trans ?_
    rw [Draw.lintegral_ite_le (ENNReal.ofReal_le_one.mpr ((C i).aliveProb_le_one t)),
      ENNReal.toReal_ofReal hp]

/-- **An expected total is the mean of the totals of the realizations**: abundance, biomass, and
    anything else that sums a contribution of each individual alive. -/
theorem integral_expectedTotal_realize (hX : IsFair X Pr) (t : Time) (f : ι → ℝ) :
    ∫ o, (C.realization X o).expectedTotal t f ∂Pr = C.expectedTotal t f := by
  simp only [expectedTotal, bornBy_realize]
  rw [integral_finsetSum _ fun i _ => (C.integrable_aliveProb_realization hX i t).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, C.integral_aliveProb_realization hX i t]

/-- The expected abundance of a species is the mean, over realizations, of the number of its
    members alive. -/
theorem integral_expectedAbundance_realize (hX : IsFair X Pr) (s : S) (t : Time) :
    ∫ o, (C.realization X o).expectedAbundance s t ∂Pr = C.expectedAbundance s t := by
  classical
  exact C.integral_expectedTotal_realize hX t fun i => if (C i).species = s then 1 else 0

/-- **Expected births are the mean number of births of the realizations**, when each member is
    expected to bear a finite number of offspring over the interval. -/
theorem integral_expectedBirths_realize (hX : IsFair X Pr) (s : S) {t₁ t₂ : Time}
    (hfin : ∀ i ∈ C.members s t₂, ∀ m ∈ Mode.bearing,
      (C i).lifeHistory.offspring m (Set.Ioc ((C i).age t₁) ((C i).age t₂)) ≠ ∞) :
    ∫ o, (C.realization X o).expectedBirths s t₁ t₂ ∂Pr = C.expectedBirths s t₁ t₂ := by
  have hone : ∀ i ∈ C.members s t₂,
      Integrable (fun o => ((C i).lifeHistory.realize fun c => X (i, c) o).birthsBetween
        ((C i).age t₁) ((C i).age t₂)) Pr := fun i hi =>
    (C i).lifeHistory.integrable_birthsBetween_realize (hX.individual i) (hfin i hi)
  change ∫ o, ∑ i ∈ C.members s t₂, ((C i).lifeHistory.realize fun c => X (i, c) o).birthsBetween
    ((C i).age t₁) ((C i).age t₂) ∂Pr = _
  rw [integral_finsetSum _ hone]
  exact Finset.sum_congr rfl fun i hi =>
    (C i).lifeHistory.integral_birthsBetween_realize (hX.individual i) (hfin i hi)

/-- **The expected community underestimates convex responses.** On average over realizations, a
    convex response `f` to a total is at least the response to the expected total (Jensen's
    inequality). -/
theorem le_integral_convex (hX : IsFair X Pr) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (t : Time)
    (w : ι → ℝ) :
    f (C.expectedTotal t w) ≤ ∫ o, f ((C.realization X o).expectedTotal t w) ∂Pr := by
  have hP : IsProbabilityMeasure Pr := hX.indep.isProbabilityMeasure
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  set B := ∑ i ∈ C.bornBy t, |w i| with hB
  have hbound : ∀ o, (C.realization X o).expectedTotal t w ∈ Set.Icc (-B) B := fun o => by
    refine abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [abs_mul, abs_of_nonneg (Individual.aliveProb_nonneg _ t)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Individual.aliveProb_le_one _ t)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hfc.continuousOn
  have hN : Measurable fun o => (C.realization X o).expectedTotal t w := by
    simp only [expectedTotal, bornBy_realize]
    exact Finset.measurable_sum _ fun i _ =>
      (C.measurable_aliveProb_realization hX i t).mul_const _
  have hNi : Integrable (fun o => (C.realization X o).expectedTotal t w) Pr :=
    Integrable.of_bound hN.aestronglyMeasurable B
      (ae_of_all _ fun o => abs_le.mpr (hbound o))
  have hfi : Integrable (f ∘ fun o => (C.realization X o).expectedTotal t w) Pr :=
    Integrable.of_bound (hfc.measurable.comp hN).aestronglyMeasurable M
      (ae_of_all _ fun o => hM _ (hbound o))
  have := hf.map_integral_le hfc.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    hNi hfi
  rwa [C.integral_expectedTotal_realize hX] at this

/-! ### Demographic chance -/

/-- **The variance of a total over realizations.** Individual `i`, alive with probability `p i` and
    contributing `w i` when it is, adds `w i ^ 2 * p i * (1 - p i)`. -/
theorem variance_expectedTotal_realize (hX : IsFair X Pr) (t : Time) (w : ι → ℝ) :
    Var[fun o => (C.realization X o).expectedTotal t w; Pr] =
      ∑ i ∈ C.bornBy t, w i ^ 2 * ((C i).aliveProb t * (1 - (C i).aliveProb t)) := by
  have hP : IsProbabilityMeasure Pr := hX.indep.isProbabilityMeasure
  set Y : ι → Ω → ℝ := fun i o => (C.realization X o i).aliveProb t * w i with hY
  have hsum : (fun o => (C.realization X o).expectedTotal t w) = ∑ i ∈ C.bornBy t, Y i := by
    funext o
    simp only [Finset.sum_apply, hY]
    rfl
  have hmem : ∀ i, MemLp (fun o => (C.realization X o i).aliveProb t) 2 Pr := fun i =>
    memLp_of_bounded (a := 0) (b := 1)
      (ae_of_all _ fun o => ⟨Individual.aliveProb_nonneg _ t, Individual.aliveProb_le_one _ t⟩)
      (C.measurable_aliveProb_realization hX i t).aestronglyMeasurable 2
  have hind : Set.Pairwise ↑(C.bornBy t) fun i j => Y i ⟂ᵢ[Pr] Y j := fun i _ j _ hij => by
    have h := (hX.indep.indepFun (i := (i, .death)) (j := (j, .death))
      fun h => hij (Prod.mk.inj h).1).comp ((measurable_ite_draw_le ((C i).aliveProb t)).mul_const
        (w i)) ((measurable_ite_draw_le ((C j).aliveProb t)).mul_const (w j))
    convert h using 1 <;>
    · funext o
      simp only [hY, aliveProb_realization, Function.comp_apply]
  rw [hsum, IndepFun.variance_sum (fun i _ => (hmem i).mul_const (w i)) hind]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : ∀ o, (C.realization X o i).aliveProb t ^ 2 = (C.realization X o i).aliveProb t :=
    fun o => by
      rcases (C i).aliveProb_realize_eq_zero_or_one (fun c => X (i, c) o) t with h | h <;>
      · change ((C i).realize fun c => X (i, c) o).aliveProb t ^ 2 =
          ((C i).realize fun c => X (i, c) o).aliveProb t
        rw [h]
        norm_num
  change Var[fun o => (C.realization X o i).aliveProb t * w i; Pr] = _
  rw [variance_mul_const, variance_eq_sub (hmem i)]
  simp only [Pi.pow_apply, hsq, C.integral_aliveProb_realization hX i t]
  ring

/-- **The bound on demographic chance.** When each individual contributes between `0` and `M`, the
    variance of a total over realizations is at most `M` times its expected value. -/
theorem variance_expectedTotal_realize_le (hX : IsFair X Pr) (t : Time) {w : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ C.bornBy t, 0 ≤ w i ∧ w i ≤ M) :
    Var[fun o => (C.realization X o).expectedTotal t w; Pr] ≤ M * C.expectedTotal t w := by
  rw [C.variance_expectedTotal_realize hX, expectedTotal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h0, hM⟩ := hw i hi
  have hp0 := (C i).aliveProb_nonneg t
  have hp1 := (C i).aliveProb_le_one t
  have h1 : w i ^ 2 * ((C i).aliveProb t * (1 - (C i).aliveProb t)) ≤
      w i ^ 2 * (C i).aliveProb t :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp0 (by linarith)) (sq_nonneg _)
  have h2 : w i ^ 2 * (C i).aliveProb t ≤ M * ((C i).aliveProb t * w i) := by
    rw [sq, mul_assoc, mul_comm (w i) ((C i).aliveProb t)]
    exact mul_le_mul_of_nonneg_right hM (mul_nonneg hp0 h0)
  exact h1.trans h2

/-- The squared coefficient of variation of a total over realizations is at most `M` over its
    expected value, when each individual contributes between `0` and `M`: for the number of
    individuals alive, at most one over its expected value. The bound falls as individuals are
    added; the coefficient of variation itself can rise, when those added are less certain to be
    alive than the others. -/
theorem variance_div_sq_le (hX : IsFair X Pr) (t : Time) {w : ι → ℝ} {M : ℝ}
    (hw : ∀ i ∈ C.bornBy t, 0 ≤ w i ∧ w i ≤ M) (hpos : 0 < C.expectedTotal t w) :
    Var[fun o => (C.realization X o).expectedTotal t w; Pr] / C.expectedTotal t w ^ 2 ≤
      M / C.expectedTotal t w := by
  rw [div_le_div_iff₀ (by positivity) hpos, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (C.variance_expectedTotal_realize_le hX t hw) hpos.le

end Random

end Community

/-! ## Realized ecosystems -/

namespace Ecosystem

variable (E : Ecosystem S G K P D ι)

/-- The realization of ecosystem `E` drawn by `ω`, in its abiotic environment. -/
noncomputable def realize (ω : ι → Chance → Draw) : Ecosystem S G K P D ι :=
  { E with toCommunity := E.toCommunity.realize ω }

/-- The impact of the individuals on a pool is the mean, over realizations, of the impact of the
    individuals alive on the same pools. -/
theorem integral_totalImpact_realize {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {X : ι × Chance → Ω → Draw} (hX : IsFair X Pr) (pd : PoolDynamics S K P D) (t : Time) (p : P) :
    ∫ o, (E.realize fun i c => X (i, c) o).totalImpact pd t p ∂Pr = E.totalImpact pd t p :=
  E.toCommunity.integral_expectedTotal_realize hX t fun i =>
    pd.impact (E.pools t) (E.drivers t).mean (E i).species ((E i).traitsAt t) p

/-! ### Development in a realization -/

/-- An ecosystem is developed as the realization drawn by `ω` when the life of every individual is
    drawn from what its genome develops in the environment it actually meets, among the individuals
    alive. It is development by a program for each individual (`Ecosystem.IsDevelopedBy`). -/
def IsRealizedDeveloped (dev : LifeHistoryProgram S G K P D) (ω : ι → Chance → Draw)
    (E : Ecosystem S G K P D ι) : Prop :=
  E.IsDevelopedBy fun i => dev.realize (ω i)

/-- **Nothing is left to chance** in an ecosystem developed as a realization: drawing its lives
    again changes nothing. -/
theorem IsRealizedDeveloped.realize_eq {E : Ecosystem S G K P D ι}
    {dev : LifeHistoryProgram S G K P D} {ω : ι → Chance → Draw} (h : E.IsRealizedDeveloped dev ω)
    (ω' : ι → Chance → Draw) : E.realize ω' = E := by
  have hi : ∀ i, (E i).realize (ω' i) = E i := fun i => by
    have hl : (E i).lifeHistory.realize (ω' i) = (E i).lifeHistory := by
      rw [h i]
      exact LifeHistory.realize_realize _ _ _
    exact congrArg (fun l => ({ E i with lifeHistory := l } : Individual S G D)) hl
  have hC : E.toCommunity.realize ω' = E.toCommunity := Community.ext (funext hi)
  exact congrArg (fun C => ({ E with toCommunity := C } : Ecosystem S G K P D ι)) hC

/-- **A realization is well posed as an initial-value problem.** Given the draws, any history up to
    a time `t₀` has exactly one continuation that development produces after `t₀`. -/
theorem existsUnique_perceived_realized {dev : LifeHistoryProgram S G K P D} {δ : ℝ}
    (hδ : 0 < δ) (hdev : dev.RespondsWithDelay δ) {rule : PoolRule S P D} (hrule : rule.IsCausal)
    (ω : ι → Chance → Draw) (φ : Time → ι → ℝ × (D → ℝ)) (t₀ : Time) :
    ∃! x : Time → ι → ℝ × (D → ℝ), (∀ t ≤ t₀, x t = φ t) ∧
      ∀ t, t₀ < t → x t = E.develop (fun i => dev.realize (ω i)) rule x t :=
  E.existsUnique_perceived_of_respondsWithDelay hδ (fun i => hdev.realize (ω i)) hrule φ t₀

/-- **A realization is determined by its past.** Given the draws, when development responds with a
    delay and the pools follow a causal rule, a history that development in the realization
    reproduces up to time `t₀` is the past of exactly one realization developed with pools that
    follow the rule. -/
theorem existsUnique_realized {dev : LifeHistoryProgram S G K P D} {δ : ℝ} (hδ : 0 < δ)
    (hdev : dev.RespondsWithDelay δ) {rule : PoolRule S P D} (hrule : rule.IsCausal)
    {ω : ι → Chance → Draw} {φ : Time → ι → ℝ × (D → ℝ)} {t₀ : Time}
    (hφ : ∀ t ≤ t₀, E.develop (fun i => dev.realize (ω i)) rule φ t = φ t) :
    ∃! hp : (ι → LifeHistory D) × (Time → P → ℝ),
      (E.withLives hp.1 hp.2).IsRealizedDeveloped dev ω ∧
        (E.withLives hp.1 hp.2).FollowsRule rule ∧
          ∀ t ≤ t₀, (E.withLives hp.1 hp.2).perceived t = φ t :=
  E.existsUnique_isDevelopedBy_of_respondsWithDelay hδ (fun i => hdev.realize (ω i)) hrule hφ

end Ecosystem
