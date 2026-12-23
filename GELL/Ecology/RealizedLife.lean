module

public import GELL.Ecology.LifeHistory

@[expose] public section

/-!
# Realized lives

A life history gives probabilities and expected numbers. A realized life is one outcome: one age
at death, breeding events at given ages, and a whole number of offspring for each. It is a life
history like any other, in which nothing is left to chance, so that every result about life
histories applies to it.

Each chance event of a life is read from one uniform draw (`Chance`, `Draw`).
* *Death.* The individual dies when its survival falls below its draw, so that the probability of
  living to each age is its survival.
* *When it breeds.* One draw gives the ages of all the events of a mode, event number `n + 1` at the
  first age by which `n + u` events are expected (`Reproduction.eventAge`). A mass of `1` in
  `Reproduction.events` is therefore exactly one event, at that age, in every realized life.
* *How many.* The number of offspring of each event is drawn from its clutch
  (`Reproduction.clutchSize`).

Realizing a realized life again changes nothing (`LifeHistory.realize_realize`). Over fair draws,
the mean of the realized offspring by age is the expected offspring
(`LifeHistory.lintegral_offspring_realize`), so that the fitness of a life history is the mean
fitness of the lives drawn from it (`LifeHistory.integral_fitness_realize`). The offspring of a
realized life can be named one by one, offspring `k` of event `n` of mode `m`, and there are as
many of them as births (`LifeHistory.birthsBetween_realize`).

Realized development keeps the delay of development
(`LifeHistoryProgram.RespondsWithDelay.realize`): an individual lives, breeds and dies in the
environment it meets, and whether it is alive at an age does not depend on its future.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- What chance decides in the life of an individual. Each is read from one draw. -/
inductive Chance
  /-- The age at death. -/
  | death
  /-- The ages of the reproductive events of mode `m`. -/
  | timing (m : Mode)
  /-- The number of offspring of event `n` of mode `m`. -/
  | clutch (m : Mode) (n : ℕ)
  /-- The mate at outcrossing event `n`. -/
  | mate (n : ℕ)
  /-- The gamete received from the parent that bore the individual. -/
  | egg
  /-- The other gamete, when there is one. -/
  | sperm
  deriving DecidableEq

namespace Reproduction

variable (R : Reproduction) (ω : Chance → Draw)

/-- The age of event `n` of mode `m` in the life drawn by `ω`, `⊤` when there is no such event.
    Events are numbered from `0`, in order. -/
noncomputable def eventAge (m : Mode) (n : ℕ) : EReal :=
  drawnTime (R.events m) (ω (.timing m)) n

/-- The first event of mode `m` at age `x` or later. -/
noncomputable def firstEvent (m : Mode) (x : Age) : ℕ :=
  sInf {n | x ≤ R.eventAge ω m n}

/-- The number of offspring of an event of mode `m` at age `x` in the life drawn by `ω`. Events of
    the same mode at the same age have clutches of the same size. -/
noncomputable def clutchSize (m : Mode) (x : Age) : ℕ :=
  (R.clutch m x).drawCount (ω (.clutch m (R.firstEvent ω m x)))

/-- Events happen after birth. -/
theorem eventAge_pos (m : Mode) (n : ℕ) : 0 < R.eventAge ω m n :=
  drawnTime_pos (R.events_Iic_lt_top m) (R.events_Iic_zero m) _ n

/-- The age of an event that happens. -/
theorem coe_toReal_eventAge {m : Mode} {n : ℕ} (hn : R.eventAge ω m n ≠ ⊤) :
    ((R.eventAge ω m n).toReal : EReal) = R.eventAge ω m n :=
  EReal.coe_toReal hn (EReal.bot_lt_zero.trans (R.eventAge_pos ω m n)).ne'

private theorem countable_eventAges (m : Mode) :
    {x : Age | ∃ n, R.eventAge ω m n = x}.Countable := by
  refine (countable_range fun n => (R.eventAge ω m n).toReal).mono ?_
  rintro x ⟨n, hn⟩
  exact ⟨n, by simp only [hn, EReal.toReal_coe]⟩

open Classical in
/-- The reproduction of the life drawn by `ω`: events at the ages drawn, one unit of mass for
    each, and clutches of the sizes drawn. -/
noncomputable def realize : Reproduction where
  events m := drawnEvents (R.events m) (ω (.timing m))
  clutch m x := if x ∈ {x : Age | ∃ n, R.eventAge ω m n = x} then PMF.pure (R.clutchSize ω m x)
    else PMF.pure 0
  events_Iic_zero m := drawnEvents_Iic_eq_zero (R.events_Iic_lt_top m) (R.events_Iic_zero m) _
    (R.events_Iic_zero m)
  events_Iic_lt_top m := drawnEvents_Iic_lt_top (R.events_Iic_lt_top m) (R.events_Iic_zero m) _
  clutch_summable m x := by split_ifs <;> exact summable_clutch_pure _
  measurable_clutch m n := by
    have h : (fun x => (if x ∈ {x : Age | ∃ n, R.eventAge ω m n = x} then
        PMF.pure (R.clutchSize ω m x) else PMF.pure 0) n) =
        fun x => if x ∈ {x : Age | ∃ n, R.eventAge ω m n = x} then
          PMF.pure (R.clutchSize ω m x) n else PMF.pure 0 n := by
      funext x
      split_ifs <;> rfl
    rw [h]
    exact measurable_ite_mem_countable (R.countable_eventAges ω m) _ _

/-- The realized events of mode `m`. -/
theorem events_realize (m : Mode) :
    (R.realize ω).events m = drawnEvents (R.events m) (ω (.timing m)) :=
  rfl

/-- The ages of the realized events of mode `m`. -/
theorem events_realize_singleton_ne_zero_iff (m : Mode) (x : Age) :
    (R.realize ω).events m {x} ≠ 0 ↔ ∃ n, R.eventAge ω m n = x :=
  drawnEvents_singleton_ne_zero_iff (R.events_Iic_lt_top m) (R.events_Iic_zero m) _ x

/-- The clutch of a realized event is a number. -/
theorem clutch_realize_of_eq {m : Mode} {n : ℕ} {x : Age} (hx : R.eventAge ω m n = x) :
    (R.realize ω).clutch m x = PMF.pure (R.clutchSize ω m x) :=
  ite_eq_left ⟨n, hx⟩

/-- Realized events keep their ages, whatever the draws. -/
theorem eventAge_realize (ω' : Chance → Draw) (m : Mode) (n : ℕ) :
    (R.realize ω).eventAge ω' m n = R.eventAge ω m n :=
  drawnTime_drawnEvents (R.events_Iic_lt_top m) (R.events_Iic_zero m) _ _ n

/-- **Realized reproduction is certain**: realizing it again changes nothing. -/
theorem realize_realize (ω' : Chance → Draw) : (R.realize ω).realize ω' = R.realize ω := by
  ext m x : 3
  · exact congrArg (· x) (drawnEvents_drawnEvents (R.events_Iic_lt_top m) (R.events_Iic_zero m) _ _)
  · by_cases hx : ∃ n, R.eventAge ω m n = x
    · obtain ⟨n, hn⟩ := hx
      rw [clutch_realize_of_eq _ _ (R.eventAge_realize ω ω' m n ▸ hn), clutchSize,
        R.clutch_realize_of_eq ω hn, PMF.drawCount_pure]
    · have hx' : ¬ ∃ n, (R.realize ω).eventAge ω' m n = x := by
        simpa only [eventAge_realize] using hx
      rw [show ((R.realize ω).realize ω').clutch m x = PMF.pure 0 from ite_eq_right hx',
        show (R.realize ω).clutch m x = PMF.pure 0 from ite_eq_right hx]

/-- An event happens at age `a` or not whatever is expected after `a`. -/
theorem eventAge_eq_iff_of_restrict_eq {R R' : Reproduction} {m : Mode} {a : Age}
    (h : (R.events m).restrict (Iic a) = (R'.events m).restrict (Iic a)) (n : ℕ) :
    R.eventAge ω m n = a ↔ R'.eventAge ω m n = a :=
  drawnTime_eq_coe_iff_of_restrict_eq (R.events_Iic_lt_top m) (R'.events_Iic_lt_top m) h _ n le_rfl

/-- The number of offspring of an event at age `a` does not depend on what is expected after
    `a`. -/
theorem clutchSize_congr {R R' : Reproduction} {m : Mode} {a : Age}
    (hc : R.clutch m a = R'.clutch m a)
    (h : (R.events m).restrict (Iic a) = (R'.events m).restrict (Iic a)) :
    R.clutchSize ω m a = R'.clutchSize ω m a := by
  have hfirst : R.firstEvent ω m a = R'.firstEvent ω m a := by
    refine congrArg sInf (Set.ext fun n => ?_)
    exact coe_le_drawnTime_iff_of_restrict_eq (R.events_Iic_lt_top m) (R'.events_Iic_lt_top m)
      h _ n le_rfl
  rw [clutchSize, clutchSize, hfirst, hc]

/-- Nobody breeds at the ages at which no event is expected so far. -/
theorem lt_eventAge_of_events_eq_zero {m : Mode} {a : Age} (h : R.events m (Iic a) = 0) (n : ℕ) :
    (a : EReal) < R.eventAge ω m n := by
  refine not_le.mp fun hle => ?_
  have := (drawnTime_le_iff (R.events_Iic_lt_top m) (ω (.timing m)) n a).mp hle
  rw [h, nonpos_iff_eq_zero, add_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd this.2 (not_le.mpr (ω (.timing m)).2.1)

/-- Realized reproduction up to an age depends only on what is expected up to it. -/
theorem realize_congr {R R' : Reproduction} {a : Age}
    (h : ∀ m, R.clutch m a = R'.clutch m a ∧
      (R.events m).restrict (Iic a) = (R'.events m).restrict (Iic a)) (m : Mode) :
    (R.realize ω).clutch m a = (R'.realize ω).clutch m a ∧
      ((R.realize ω).events m).restrict (Iic a) = ((R'.realize ω).events m).restrict (Iic a) := by
  refine ⟨?_, drawnEvents_restrict_congr (R.events_Iic_lt_top m) (R'.events_Iic_lt_top m)
    (R.events_Iic_zero m) (R'.events_Iic_zero m) (h m).2 _⟩
  have hiff := eventAge_eq_iff_of_restrict_eq ω (h m).2
  by_cases ha : ∃ n, R.eventAge ω m n = a
  · obtain ⟨n, hn⟩ := ha
    rw [R.clutch_realize_of_eq ω hn, R'.clutch_realize_of_eq ω ((hiff n).mp hn),
      clutchSize_congr ω (h m).1 (h m).2]
  · have ha' : ¬ ∃ n, R'.eventAge ω m n = a := fun ⟨n, hn⟩ => ha ⟨n, (hiff n).mpr hn⟩
    rw [show (R.realize ω).clutch m a = PMF.pure 0 from ite_eq_right ha,
      show (R'.realize ω).clutch m a = PMF.pure 0 from ite_eq_right ha']

end Reproduction

namespace LifeHistory

variable {D : Type*} (h : LifeHistory D) (ω : Chance → Draw)

/-- The life drawn from a life history by `ω`: the individual lives exactly to the age drawn from
    its survival, and breeds at the ages, and with the numbers of offspring, drawn from its
    reproduction. Its traits are those of its life history. -/
noncomputable def realize : LifeHistory D where
  survival := Survival.step (h.survival.quantile (ω .death))
  reproduction := h.reproduction.realize ω
  traits := h.traits

/-- In a realized life, the individual lives to age `x` exactly when its draw is at most its
    survival to `x`. -/
theorem survival_realize {x : Age} (hx : 0 < x) :
    (h.realize ω).survival x = if (ω .death : ℝ) ≤ h.survival x then 1 else 0 := by
  change (if x ≤ 0 ∨ (x : EReal) ≤ h.survival.quantile (ω .death) then (1 : ℝ) else 0) = _
  simp only [Survival.le_quantile_iff, not_le.mpr hx, false_or]

/-- In a realized life, the individual is alive or dead at every time. -/
theorem alive_realize_eq_zero_or_one (x : Age) :
    (h.realize ω).survival.alive x = 0 ∨ (h.realize ω).survival.alive x = 1 :=
  Survival.alive_step_eq_zero_or_one _ x

/-- An individual that may be alive at an age, in a life drawn for it, is alive then with a
    positive probability. -/
theorem alive_pos_of_alive_realize {x : Age} (hx : 0 < (h.realize ω).survival.alive x) :
    0 < h.survival.alive x := by
  have h0 : 0 ≤ x := by
    by_contra hneg
    rw [Survival.alive_of_neg _ (not_le.mp hneg)] at hx
    exact lt_irrefl _ hx
  rcases h0.eq_or_lt with rfl | hpos
  · rw [Survival.alive_zero]
    exact one_pos
  · rw [Survival.alive_of_nonneg _ h0, h.survival_realize ω hpos] at hx
    split_ifs at hx with hu
    · rw [Survival.alive_of_nonneg _ h0]
      exact (ω .death).2.1.trans_le hu
    · exact absurd hx (lt_irrefl _)

/-- **Nothing is left to chance in a realized life**: realizing it again, with any draws, changes
    nothing. A mass of `1` in its events is one event, its clutches are numbers, and its survival
    falls from `1` to `0` at one age. -/
theorem realize_realize (ω' : Chance → Draw) : (h.realize ω).realize ω' = h.realize ω :=
  LifeHistory.ext (Survival.step_quantile_step _ (ω' .death).2.1 (ω' .death).2.2)
    (h.reproduction.realize_realize ω ω') rfl

/-- **One event, exactly.** An individual that lives to age `d` and breeds once by mode `m` at age
    `a`, with `n` offspring, does so in every realization: a mass of `1` in its events is not an
    average. -/
theorem realize_semelparous (d : EReal) {m : Mode} {a : Age} (ha : 0 < a) (n : ℕ)
    (z : Age → D → ℝ) :
    let life : LifeHistory D :=
      ⟨Survival.step d, Reproduction.semelparous m a ha (PMF.pure n) (summable_clutch_pure n), z⟩
    life.realize ω = life := by
  intro life
  have hev : ∀ m', drawnEvents (life.reproduction.events m') (ω (.timing m')) =
      life.reproduction.events m' := fun m' => by
    refine drawnEvents_sum_dirac (A := if m' = m then {a} else ∅) (fun b hb => ?_) _
    by_cases hm : m' = m
    · rw [ite_eq_left hm, Finset.mem_singleton] at hb
      rwa [hb]
    · rw [ite_eq_right hm] at hb
      exact absurd hb (Finset.notMem_empty b)
  refine LifeHistory.ext
    (Survival.step_quantile_step _ (ω .death).2.1 (ω .death).2.2) ?_ rfl
  ext m' x : 3
  · exact congrArg (· x) (hev m')
  · have hiff : (∃ k, life.reproduction.eventAge ω m' k = x) ↔
        x ∈ (if m' = m then {a} else ∅ : Finset Age) := by
      rw [← life.reproduction.events_realize_singleton_ne_zero_iff ω m' x]
      refine (Eq.congr_left (congrArg (· {x}) (hev m'))).not.trans ?_
      change (∑ b ∈ (if m' = m then {a} else ∅), Measure.dirac b) {x} ≠ 0 ↔ _
      rw [sum_apply, ne_eq, Finset.sum_eq_zero_iff]
      push Not
      constructor
      · rintro ⟨b, hb, hbx⟩
        rw [Measure.dirac_apply' _ (measurableSet_singleton x)] at hbx
        have : b = x := by
          by_contra hne
          exact hbx (indicator_of_notMem hne _)
        rwa [← this]
      · intro hx
        exact ⟨x, hx, by simp⟩
    by_cases hx : ∃ k, life.reproduction.eventAge ω m' k = x
    · obtain ⟨k, hk⟩ := hx
      have hmem := hiff.mp ⟨k, hk⟩
      have hclutch : life.reproduction.clutch m' x = PMF.pure n := ite_eq_left hmem
      change (life.reproduction.realize ω).clutch m' x = _
      rw [Reproduction.clutch_realize_of_eq _ _ hk, Reproduction.clutchSize, hclutch,
        PMF.drawCount_pure]
    · have hmem := hiff.not.mp hx
      have hclutch : life.reproduction.clutch m' x = PMF.pure 0 := ite_eq_right hmem
      change (life.reproduction.realize ω).clutch m' x = _
      rw [show (life.reproduction.realize ω).clutch m' x = PMF.pure 0 from ite_eq_right hx, hclutch]

/-! ## Offspring of a realized life -/

open Classical in
/-- The number of offspring of event `n` of mode `m` in the life drawn by `ω`: the size of its
    clutch when the event happens and the individual lives to its age, `0` otherwise. -/
noncomputable def broodSize (m : Mode) (n : ℕ) : ℕ :=
  if h.reproduction.eventAge ω m n ≠ ⊤ ∧
      (ω .death : ℝ) ≤ h.survival (h.reproduction.eventAge ω m n).toReal then
    h.reproduction.clutchSize ω m (h.reproduction.eventAge ω m n).toReal
  else 0

/-- A brood at age `a` does not depend on what is expected after `a`: two life histories that agree
    up to that age have the same event then, with the same number of offspring. -/
theorem broodSize_congr {h h' : LifeHistory D} {m : Mode} {n : ℕ} {a : Age}
    (hs : h.survival a = h'.survival a)
    (hc : h.reproduction.clutch m a = h'.reproduction.clutch m a)
    (he : (h.reproduction.events m).restrict (Iic a) = (h'.reproduction.events m).restrict (Iic a))
    (ha : h.reproduction.eventAge ω m n = a) :
    h'.reproduction.eventAge ω m n = a ∧ h'.broodSize ω m n = h.broodSize ω m n := by
  have ha' := (Reproduction.eventAge_eq_iff_of_restrict_eq ω he n).mp ha
  refine ⟨ha', ?_⟩
  rw [broodSize, broodSize, ha, ha', EReal.toReal_coe, hs, Reproduction.clutchSize_congr ω hc he]

/-- The broods of a realized life are certain: they are those that made it, whatever the draws. -/
theorem broodSize_realize (ω' : Chance → Draw) (m : Mode) (n : ℕ) :
    (h.realize ω).broodSize ω' m n = h.broodSize ω m n := by
  have hage : (h.realize ω).reproduction.eventAge ω' m n = h.reproduction.eventAge ω m n :=
    h.reproduction.eventAge_realize ω ω' m n
  by_cases htop : h.reproduction.eventAge ω m n = ⊤
  · rw [broodSize, broodSize, ite_eq_right fun hc => hc.1 (hage.trans htop),
      ite_eq_right fun hc => hc.1 htop]
  · have hcoe := h.reproduction.coe_toReal_eventAge ω htop
    have hpos : 0 < (h.reproduction.eventAge ω m n).toReal := by
      have := h.reproduction.eventAge_pos ω m n
      rw [← hcoe] at this
      exact_mod_cast this
    have hclutch : (h.realize ω).reproduction.clutchSize ω' m
        (h.reproduction.eventAge ω m n).toReal =
          h.reproduction.clutchSize ω m (h.reproduction.eventAge ω m n).toReal := by
      rw [Reproduction.clutchSize]
      change ((h.reproduction.realize ω).clutch m _).drawCount _ = _
      rw [Reproduction.clutch_realize_of_eq _ _ hcoe.symm, PMF.drawCount_pure]
    rw [broodSize, broodSize, hage, h.survival_realize ω hpos, hclutch]
    by_cases hu : (ω .death : ℝ) ≤ h.survival (h.reproduction.eventAge ω m n).toReal
    · rw [ite_eq_left hu, ite_eq_left ⟨htop, (ω' .death).2.2⟩, ite_eq_left ⟨htop, hu⟩]
    · rw [ite_eq_right hu, ite_eq_right fun hc => absurd hc.2 (not_le.mpr (ω' .death).2.1),
        ite_eq_right fun hc => hu hc.2]

/-- An event with offspring happens. -/
theorem eventAge_ne_top_of_lt_broodSize {m : Mode} {n k : ℕ} (hk : k < h.broodSize ω m n) :
    h.reproduction.eventAge ω m n ≠ ⊤ := fun htop => by
  rw [broodSize, ite_eq_right fun hc => hc.1 htop] at hk
  exact absurd hk (Nat.not_lt_zero k)

/-- There is no brood by a mode by which the individual never breeds. -/
theorem broodSize_eq_zero {m : Mode} (hm : h.reproduction.events m = 0) (n : ℕ) :
    h.broodSize ω m n = 0 := by
  have htop : h.reproduction.eventAge ω m n = ⊤ :=
    EReal.eq_top_iff_forall_lt _ |>.mpr fun a =>
      Reproduction.lt_eventAge_of_events_eq_zero _ ω (by rw [hm]; rfl) n
  exact ite_eq_right fun hc => hc.1 htop

/-- An individual that breeds once has one event, at its age. -/
theorem _root_.Reproduction.eventAge_semelparous {m : Mode} {a : Age} (ha : 0 < a) {κ : PMF ℕ}
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (m' : Mode) (n : ℕ) :
    (Reproduction.semelparous m a ha κ hκ).eventAge ω m' n =
      if m' = m ∧ n = 0 then (a : EReal) else ⊤ := by
  by_cases hm : m' = m
  · rw [Reproduction.eventAge, Reproduction.events_semelparous, ite_eq_left hm, drawnTime_dirac]
    simp only [hm, true_and]
  · rw [ite_eq_right fun h => hm h.1]
    refine EReal.eq_top_iff_forall_lt _ |>.mpr fun b =>
      Reproduction.lt_eventAge_of_events_eq_zero _ ω ?_ n
    rw [Reproduction.events_semelparous, ite_eq_right hm]
    rfl

/-- The broods of an individual that breeds once, with `N` offspring: those `N`, at its one event,
    when it lives to the age of this event. -/
theorem broodSize_semelparous (s : Survival) {m : Mode} {a : Age} (ha : 0 < a) (N : ℕ)
    (z : Age → D → ℝ) (m' : Mode) (n : ℕ) :
    (⟨s, Reproduction.semelparous m a ha (PMF.pure N) (summable_clutch_pure N), z⟩ :
      LifeHistory D).broodSize ω m' n =
        if m' = m ∧ n = 0 ∧ (ω .death : ℝ) ≤ s a then N else 0 := by
  unfold broodSize
  simp only [Reproduction.eventAge_semelparous]
  by_cases h : m' = m ∧ n = 0
  · have hclutch : (Reproduction.semelparous m a ha (PMF.pure N)
        (summable_clutch_pure N)).clutch m' a = PMF.pure N := by
      refine ite_eq_left ?_
      change a ∈ (if m' = m then {a} else ∅ : Finset Age)
      rw [ite_eq_left h.1]
      exact Finset.mem_singleton_self a
    simp only [h.1, h.2, and_self, ↓reduceIte, EReal.toReal_coe, ne_eq, EReal.coe_ne_top,
      not_false_eq_true, true_and]
    rw [h.1] at hclutch
    rw [Reproduction.clutchSize, hclutch, PMF.drawCount_pure]
  · rw [ite_eq_right h, ite_eq_right fun hc => hc.1 rfl,
      ite_eq_right fun hc => h ⟨hc.1, hc.2.1⟩]

/-- **The realized offspring are those of its events**: sums over the offspring of a realized life
    by age are sums over its events, each counted by its number of offspring. -/
theorem lintegral_offspring_realize_eq_tsum (m : Mode) {F : Age → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂((h.realize ω).offspring m) =
      ∑' n, (h.broodSize ω m n : ℝ≥0∞) * F (h.reproduction.eventAge ω m n).toReal := by
  rw [lintegral_offspring _ _ hF]
  refine (lintegral_drawnEvents_eq (ω (.timing m)) ?_).trans (tsum_congr fun n => ?_)
  · exact ((((h.realize ω).survival.antitone.measurable.mul
      ((h.realize ω).reproduction.measurable_meanClutch m)).ennreal_ofReal).mul hF)
  · change (if h.reproduction.eventAge ω m n = ⊤ then 0 else
      ENNReal.ofReal ((h.realize ω).survival (h.reproduction.eventAge ω m n).toReal *
        clutchMean ((h.reproduction.realize ω).clutch m (h.reproduction.eventAge ω m n).toReal)) *
          F (h.reproduction.eventAge ω m n).toReal) = _
    by_cases htop : h.reproduction.eventAge ω m n = ⊤
    · simp [broodSize, htop]
    · have hcoe := h.reproduction.coe_toReal_eventAge ω htop
      have hpos : 0 < (h.reproduction.eventAge ω m n).toReal := by
        have := h.reproduction.eventAge_pos ω m n
        rw [← hcoe] at this
        exact_mod_cast this
      rw [ite_eq_right htop, h.survival_realize ω hpos,
        Reproduction.clutch_realize_of_eq _ _ hcoe.symm, clutchMean_pure, broodSize]
      by_cases hu : (ω .death : ℝ) ≤ h.survival (h.reproduction.eventAge ω m n).toReal
      · rw [ite_eq_left hu, ite_eq_left ⟨htop, hu⟩, one_mul, ENNReal.ofReal_natCast]
      · rw [ite_eq_right hu, ite_eq_right fun hc => hu hc.2]
        simp

/-! ## The mean over the draws -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Chance → Ω → Draw}

/-- **The probability of living to an age is the share of realized lives that reach it.** -/
theorem lintegral_survival_realize (hX : IsFair X P) (x : Age) :
    ∫⁻ o, ENNReal.ofReal ((h.realize fun c => X c o).survival x) ∂P =
      ENNReal.ofReal (h.survival x) := by
  have hP : IsProbabilityMeasure P := hX.indep.isProbabilityMeasure
  rcases le_or_gt x 0 with hx | hx
  · simp [Survival.eq_one_of_nonpos _ hx]
  · have heq : ∀ o, ENNReal.ofReal ((h.realize fun c => X c o).survival x) =
        if ENNReal.ofReal (X .death o) ≤ ENNReal.ofReal (h.survival x) then 1 else 0 := fun o => by
      have hiff := ENNReal.ofReal_le_ofReal_iff (p := (X .death o : ℝ)) (h.survival.nonneg x)
      rw [h.survival_realize _ hx]
      by_cases hu : (X .death o : ℝ) ≤ h.survival x
      · rw [ite_eq_left hu, ite_eq_left (hiff.mpr hu), ENNReal.ofReal_one]
      · rw [ite_eq_right hu, ite_eq_right (hiff.not.mpr hu), ENNReal.ofReal_zero]
    simp only [heq]
    rw [hX.lintegral_one .death (Draw.measurable_ite_le (ENNReal.ofReal (h.survival x)))]
    exact Draw.lintegral_ite_le (ENNReal.ofReal_le_one.mpr (h.survival.le_one x))

/-- Event `n` of mode `m`, drawn by `u`, happens and `j` is the first event at its age. -/
private def IsFirst (m : Mode) (n j : ℕ) (u : Draw) : Prop :=
  drawnTime (h.reproduction.events m) u n ≠ ⊤ ∧
    drawnTime (h.reproduction.events m) u n ≤ drawnTime (h.reproduction.events m) u j ∧
      ∀ i < j, drawnTime (h.reproduction.events m) u i < drawnTime (h.reproduction.events m) u n

private theorem measurableSet_isFirst (m : Mode) (n j : ℕ) :
    MeasurableSet {u | h.IsFirst m n j u} := by
  have hT := fun i => measurable_drawnTime (Λ := h.reproduction.events m) i
  have hset : {u | h.IsFirst m n j u} =
      {u | drawnTime (h.reproduction.events m) u n = ⊤}ᶜ ∩
        ({u | drawnTime (h.reproduction.events m) u n ≤ drawnTime (h.reproduction.events m) u j} ∩
          ⋂ i ∈ Finset.range j, {u | drawnTime (h.reproduction.events m) u i <
            drawnTime (h.reproduction.events m) u n}) := by
    ext u
    simp only [IsFirst, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter, Finset.mem_range]
  rw [hset]
  exact (hT n (measurableSet_singleton ⊤)).compl.inter ((measurableSet_le (hT n) (hT j)).inter
    (Finset.measurableSet_biInter _ fun i _ => measurableSet_lt (hT i) (hT n)))

private theorem isFirst_iff (m : Mode) (n j : ℕ) (ω : Chance → Draw)
    (hn : h.reproduction.eventAge ω m n ≠ ⊤) :
    h.IsFirst m n j (ω (.timing m)) ↔
      j = h.reproduction.firstEvent ω m (h.reproduction.eventAge ω m n).toReal := by
  have hset : {i | ((h.reproduction.eventAge ω m n).toReal : EReal) ≤
      h.reproduction.eventAge ω m i} =
      {i | h.reproduction.eventAge ω m n ≤ h.reproduction.eventAge ω m i} := by
    rw [h.reproduction.coe_toReal_eventAge ω hn]
  rw [Reproduction.firstEvent, hset]
  constructor
  · rintro ⟨-, hle, hlt⟩
    refine le_antisymm (not_lt.mp fun hc => ?_) (Nat.sInf_le hle)
    exact absurd (Nat.sInf_mem (s := {i | h.reproduction.eventAge ω m n ≤
      h.reproduction.eventAge ω m i}) ⟨j, hle⟩) (not_le.mpr (hlt _ hc))
  · rintro rfl
    refine ⟨hn, Nat.sInf_mem (s := {i | h.reproduction.eventAge ω m n ≤
      h.reproduction.eventAge ω m i}) ⟨n, le_refl (h.reproduction.eventAge ω m n)⟩, fun i hi => ?_⟩
    exact not_le.mp (Nat.notMem_of_lt_sInf hi)

private theorem firstEvent_le (m : Mode) (n : ℕ) (ω : Chance → Draw)
    (hn : h.reproduction.eventAge ω m n ≠ ⊤) :
    h.reproduction.firstEvent ω m (h.reproduction.eventAge ω m n).toReal ≤ n :=
  Nat.sInf_le (by
    change ((h.reproduction.eventAge ω m n).toReal : EReal) ≤ h.reproduction.eventAge ω m n
    rw [h.reproduction.coe_toReal_eventAge ω hn])

/-- The offspring of an event at age `a`, as a function of the draws `v` of its death and `w` of the
    clutch: those of the clutch if the individual lives to `a`, counted by `F`. -/
private noncomputable def eventTerm (m : Mode) (F : Age → ℝ≥0∞) (a : Age) (v w : Draw) : ℝ≥0∞ :=
  (if ENNReal.ofReal v ≤ ENNReal.ofReal (h.survival a) then 1 else 0) *
    ((h.reproduction.clutch m a).drawCount w : ℝ≥0∞) * F a

private theorem measurable_eventTerm (m : Mode) {F : Age → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : Age × Draw × Draw => h.eventTerm m F p.1 p.2.1 p.2.2 := by
  refine ((Measurable.ite (measurableSet_le ?_ ?_) measurable_const measurable_const).mul ?_).mul
    (hF.comp measurable_fst)
  · exact ENNReal.measurable_ofReal.comp (measurable_subtypeVal.comp
      (measurable_fst.comp measurable_snd))
  · exact (h.survival.antitone.measurable.comp measurable_fst).ennreal_ofReal
  · exact PMF.measurable_drawCount
      (fun k => (h.reproduction.measurable_clutch m k).comp measurable_fst)
      (measurable_snd.comp measurable_snd)

private theorem lintegral_eventTerm (m : Mode) (F : Age → ℝ≥0∞) (a : Age) :
    ∫⁻ v, ∫⁻ w, h.eventTerm m F a v w =
      ENNReal.ofReal (h.survival a * h.reproduction.meanClutch m a) * F a := by
  have hm : Measurable fun w : Draw => ((h.reproduction.clutch m a).drawCount w : ℝ≥0∞) :=
    PMF.measurable_drawCount (α := Draw) (κ := fun _ => h.reproduction.clutch m a)
      (fun _ => measurable_const) measurable_id
  have hw : ∀ v : Draw, ∫⁻ w, h.eventTerm m F a v w =
      (if ENNReal.ofReal v ≤ ENNReal.ofReal (h.survival a) then 1 else 0) *
        (ENNReal.ofReal (h.reproduction.meanClutch m a) * F a) := fun v => by
    simp only [eventTerm]
    rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm,
      lintegral_drawCount_eq_clutchMean (h.reproduction.clutch_summable m a), mul_assoc]
    rfl
  simp only [hw]
  rw [lintegral_mul_const _ (Draw.measurable_ite_le _),
    Draw.lintegral_ite_le (ENNReal.ofReal_le_one.mpr (h.survival.le_one a)),
    ENNReal.ofReal_mul (h.survival.nonneg a), mul_assoc]

open Classical in
/-- The offspring of event `n` when `j` is the first event at its age, as a function of the three
    draws they depend on: timing, death and clutch. -/
private noncomputable def firstTerm (m : Mode) (F : Age → ℝ≥0∞) (n j : ℕ)
    (p : Draw × Draw × Draw) : ℝ≥0∞ :=
  if h.IsFirst m n j p.1 then
    h.eventTerm m F (drawnTime (h.reproduction.events m) p.1 n).toReal p.2.1 p.2.2 else 0

private theorem firstTerm_of_not {m : Mode} {F : Age → ℝ≥0∞} {n j : ℕ} {p : Draw × Draw × Draw}
    (hj : ¬ h.IsFirst m n j p.1) : h.firstTerm m F n j p = 0 :=
  ite_eq_right hj

private theorem measurable_firstTerm (m : Mode) {F : Age → ℝ≥0∞} (hF : Measurable F) (n j : ℕ) :
    Measurable (h.firstTerm m F n j) :=
  Measurable.ite ((h.measurableSet_isFirst m n j).preimage measurable_fst)
    ((h.measurable_eventTerm m hF).comp ((measurable_ereal_toReal.comp
      ((measurable_drawnTime n).comp measurable_fst)).prodMk measurable_snd)) measurable_const

private theorem broodSize_mul_eq_sum (m : Mode) (F : Age → ℝ≥0∞) (n : ℕ) (ω : Chance → Draw) :
    (h.broodSize ω m n : ℝ≥0∞) * F (h.reproduction.eventAge ω m n).toReal =
      ∑ j ∈ Finset.range (n + 1),
        h.firstTerm m F n j (ω (.timing m), ω .death, ω (.clutch m j)) := by
  by_cases hn : h.reproduction.eventAge ω m n = ⊤
  · have h0 : ∀ j ∈ Finset.range (n + 1),
        h.firstTerm m F n j (ω (.timing m), ω .death, ω (.clutch m j)) = 0 := fun j _ =>
      h.firstTerm_of_not fun hj => hj.1 hn
    rw [Finset.sum_eq_zero h0]
    simp [broodSize, hn]
  · rw [Finset.sum_eq_single (h.reproduction.firstEvent ω m
        (h.reproduction.eventAge ω m n).toReal)
      (fun j _ hj => h.firstTerm_of_not fun hc => hj ((h.isFirst_iff m n j ω hn).mp hc))
      (fun hc => absurd (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (h.firstEvent_le m n ω hn))) hc)]
    refine Eq.trans ?_ (ite_eq_left ((h.isFirst_iff m n _ ω hn).mpr rfl)).symm
    refine congrArg (· * _) ?_
    change _ = (if ENNReal.ofReal (ω .death) ≤
      ENNReal.ofReal (h.survival (h.reproduction.eventAge ω m n).toReal) then (1 : ℝ≥0∞) else 0) *
        (h.reproduction.clutchSize ω m (h.reproduction.eventAge ω m n).toReal : ℝ≥0∞)
    have hiff := ENNReal.ofReal_le_ofReal_iff (p := (ω .death : ℝ))
      (h.survival.nonneg (h.reproduction.eventAge ω m n).toReal)
    rw [broodSize]
    by_cases hu : (ω .death : ℝ) ≤ h.survival (h.reproduction.eventAge ω m n).toReal
    · rw [ite_eq_left ⟨hn, hu⟩, ite_eq_left (hiff.mpr hu), one_mul]
    · rw [ite_eq_right fun hc => hu hc.2, ite_eq_right (hiff.not.mpr hu), Nat.cast_zero, zero_mul]

open Classical in
private theorem lintegral_firstTerm (m : Mode) (F : Age → ℝ≥0∞) (n j : ℕ) (u : Draw) :
    ∫⁻ v, ∫⁻ w, h.firstTerm m F n j (u, v, w) = if h.IsFirst m n j u then
      ENNReal.ofReal (h.survival (drawnTime (h.reproduction.events m) u n).toReal *
        h.reproduction.meanClutch m (drawnTime (h.reproduction.events m) u n).toReal) *
          F (drawnTime (h.reproduction.events m) u n).toReal else 0 := by
  by_cases hj : h.IsFirst m n j u
  · rw [ite_eq_left hj, ← h.lintegral_eventTerm m F]
    exact lintegral_congr fun v => lintegral_congr fun w => ite_eq_left hj
  · rw [ite_eq_right hj]
    simp [h.firstTerm_of_not (p := (u, _, _)) hj]

private theorem measurable_broodSize_mul (hX : ∀ c, Measurable (X c)) (m : Mode)
    {F : Age → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    Measurable fun o => (h.broodSize (fun c => X c o) m n : ℝ≥0∞) *
      F (h.reproduction.eventAge (fun c => X c o) m n).toReal := by
  simp only [h.broodSize_mul_eq_sum m F n]
  exact Finset.measurable_sum _ fun j _ =>
    (h.measurable_firstTerm m hF n j).comp ((hX _).prodMk ((hX _).prodMk (hX _)))

/-- The number of offspring of an event is measurable in the draws. -/
theorem measurable_broodSize (hX : ∀ c, Measurable (X c)) (m : Mode) (n : ℕ) :
    Measurable fun o => h.broodSize (fun c => X c o) m n := by
  have hm := h.measurable_broodSize_mul hX m measurable_one n
  simp only [Pi.one_apply, mul_one] at hm
  refine measurable_to_countable' fun k => ?_
  have hset : (fun o => h.broodSize (fun c => X c o) m n) ⁻¹' {k} =
      (fun o => (h.broodSize (fun c => X c o) m n : ℝ≥0∞)) ⁻¹' {(k : ℝ≥0∞)} := by
    ext o
    simp
  rw [hset]
  exact hm (measurableSet_singleton _)

/-- Sums over the realized offspring are measurable in the outcome. -/
theorem measurable_lintegral_offspring_realize (hX : IsFair X P) (m : Mode) {F : Age → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun o => ∫⁻ x, F x ∂((h.realize fun c => X c o).offspring m) := by
  simp only [h.lintegral_offspring_realize_eq_tsum _ m hF]
  exact Measurable.tsum fun n =>
    h.measurable_broodSize_mul (fun c => (hX.uniform c).measurable) m hF n

/-- **The expected offspring are the mean offspring of realized lives.** Over fair draws, the mean
    of any sum over the realized offspring of mode `m` by age is the sum over the expected ones.
    For the number of offspring produced at given ages, it says that the mean number is the
    expected one. -/
theorem lintegral_offspring_realize (hX : IsFair X P) (m : Mode) {F : Age → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ o, ∫⁻ x, F x ∂((h.realize fun c => X c o).offspring m) ∂P = ∫⁻ x, F x ∂(h.offspring m) := by
  classical
  have hXm : ∀ c, Measurable (X c) := fun c => (hX.uniform c).measurable
  set T := fun (n : ℕ) (u : Draw) => drawnTime (h.reproduction.events m) u n with hT
  set d := fun x : Age => ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x) * F x
    with hd
  have hdm : Measurable d := ((h.survival.antitone.measurable.mul
    (h.reproduction.measurable_meanClutch m)).ennreal_ofReal).mul hF
  have hterm : ∀ n j, Measurable fun o => h.firstTerm m F n j
      (X (.timing m) o, X .death o, X (.clutch m j) o) := fun n j =>
    (h.measurable_firstTerm m hF n j).comp ((hXm _).prodMk ((hXm _).prodMk (hXm _)))
  -- The mean number of offspring of one event.
  have hone : ∀ n, ∫⁻ o, (h.broodSize (fun c => X c o) m n : ℝ≥0∞) *
      F (h.reproduction.eventAge (fun c => X c o) m n).toReal ∂P =
      ∫⁻ u, if T n u = ⊤ then 0 else d (T n u).toReal := fun n => by
    simp only [h.broodSize_mul_eq_sum m F n]
    rw [lintegral_finsetSum _ fun j _ => hterm n j]
    have hthree : ∀ j, ∫⁻ o, h.firstTerm m F n j (X (.timing m) o, X .death o, X (.clutch m j) o)
        ∂P = ∫⁻ u, if h.IsFirst m n j u then d (T n u).toReal else 0 := fun j => by
      rw [hX.lintegral_three (by simp) (by simp) (by simp) (h.measurable_firstTerm m hF n j)]
      exact lintegral_congr fun u => h.lintegral_firstTerm m F n j u
    have hTm : Measurable fun u => d (T n u).toReal :=
      hdm.comp (measurable_ereal_toReal.comp (measurable_drawnTime n))
    simp only [hthree]
    rw [← lintegral_finsetSum _ fun j _ =>
      Measurable.ite (h.measurableSet_isFirst m n j) hTm measurable_const]
    refine lintegral_congr fun u => ?_
    by_cases hn : T n u = ⊤
    · rw [ite_eq_left hn]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hj : h.IsFirst m n j u => hj.1 hn
    · rw [ite_eq_right hn]
      -- Any draws with `u` for the timing of mode `m` name the first event.
      have hiff := fun j => h.isFirst_iff m n j (fun _ => u) hn
      rw [Finset.sum_eq_single (h.reproduction.firstEvent (fun _ => u) m (T n u).toReal)
        (fun j _ hj => ite_eq_right fun hc => hj ((hiff j).mp hc))
        (fun hc => absurd (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (h.firstEvent_le m n (fun _ => u) hn))) hc)]
      exact ite_eq_left ((hiff _).mpr rfl)
  have hsum : ∑' n, ∫⁻ u, (if T n u = ⊤ then 0 else d (T n u).toReal) =
      ∫⁻ u, ∑' n, (if T n u = ⊤ then 0 else d (T n u).toReal) :=
    (lintegral_tsum fun n => (Measurable.ite (measurable_drawnTime n (measurableSet_singleton ⊤))
      measurable_const (hdm.comp (measurable_ereal_toReal.comp
        (measurable_drawnTime n)))).aemeasurable).symm
  simp only [h.lintegral_offspring_realize_eq_tsum _ m hF]
  rw [lintegral_tsum fun n => (h.measurable_broodSize_mul hXm m hF n).aemeasurable,
    tsum_congr hone, hsum,
    h.lintegral_offspring m hF, ← lintegral_drawnEvents (h.reproduction.events_Iic_lt_top m)
      (h.reproduction.events_Iic_zero m) hdm]
  exact lintegral_congr fun u => (lintegral_drawnEvents_eq u hdm).symm

/-- **The mean sizes of the broods add up to the expected offspring**: over fair draws, the numbers
    of offspring of the events of mode `m`, on average and over a whole life, sum to the lifetime
    offspring of that mode. -/
theorem tsum_lintegral_broodSize (hX : IsFair X P) (m : Mode) :
    ∑' n, ∫⁻ o, (h.broodSize (fun c => X c o) m n : ℝ≥0∞) ∂P = h.offspring m univ := by
  have hm : ∀ n, Measurable fun o => (h.broodSize (fun c => X c o) m n : ℝ≥0∞) := fun n =>
    measurable_from_top.comp (h.measurable_broodSize (fun c => (hX.uniform c).measurable) m n)
  calc ∑' n, ∫⁻ o, (h.broodSize (fun c => X c o) m n : ℝ≥0∞) ∂P
      = ∫⁻ o, ∑' n, (h.broodSize (fun c => X c o) m n : ℝ≥0∞) ∂P :=
        (lintegral_tsum fun n => (hm n).aemeasurable).symm
    _ = ∫⁻ o, ∫⁻ _, 1 ∂((h.realize fun c => X c o).offspring m) ∂P :=
        lintegral_congr fun o => by
          rw [h.lintegral_offspring_realize_eq_tsum _ m measurable_const]
          simp only [mul_one]
    _ = h.offspring m univ := by
          rw [h.lintegral_offspring_realize hX m measurable_const, lintegral_one]

/-- The same for sums of real numbers that are never negative. -/
theorem integral_offspring_realize (hX : IsFair X P) (m : Mode) {f : Age → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hint : Integrable f (h.offspring m)) :
    Integrable (fun o => ∫ x, f x ∂((h.realize fun c => X c o).offspring m)) P ∧
      ∫ o, ∫ x, f x ∂((h.realize fun c => X c o).offspring m) ∂P = ∫ x, f x ∂(h.offspring m) := by
  have hF : Measurable fun x => ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have heq : ∀ ν : Measure Age, ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal := fun ν =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable
  have hmean := h.lintegral_offspring_realize hX m hF
  have hm := h.measurable_lintegral_offspring_realize hX m hF
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂(h.offspring m) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).mp hint.2).ne
  simp only [heq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hmean ▸ hfin), ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (hmean ▸ hfin)), hmean]

/-- **The fitness of a life history is the mean fitness of the lives drawn from it.** -/
theorem integral_fitness_realize (hX : IsFair X P) (share : Mode → ℝ) {r : ℝ}
    (hfin : h.HasFiniteFitness r) :
    ∫ o, (h.realize fun c => X c o).fitness share r ∂P = h.fitness share r := by
  have hm := fun m => h.integral_offspring_realize hX m (f := fun x => Real.exp (-r * x))
    (Real.measurable_exp.comp (measurable_const_mul (-r))) (fun x => (Real.exp_pos _).le) (hfin m)
  simp only [fitness]
  rw [integral_finsetSum _ fun m _ => (hm m).1.const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (hm m).2

private theorem birthsBetween_realize_mean (hX : IsFair X P) {a b : Age}
    (hfin : ∀ m ∈ Mode.bearing, h.offspring m (Ioc a b) ≠ ∞) :
    Integrable (fun o => (h.realize fun c => X c o).birthsBetween a b) P ∧
      ∫ o, (h.realize fun c => X c o).birthsBetween a b ∂P = h.birthsBetween a b := by
  have hone : ∀ ν : Measure Age, ν.real (Ioc a b) = ∫ x, (Ioc a b).indicator 1 x ∂ν := fun ν =>
    (integral_indicator_one measurableSet_Ioc).symm
  have hm := fun m hm => h.integral_offspring_realize hX m (f := (Ioc a b).indicator 1)
    (measurable_one.indicator measurableSet_Ioc)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hfin m hm)))
  simp only [birthsBetween, hone]
  refine ⟨integrable_finsetSum _ fun m hmb => (hm m hmb).1, ?_⟩
  rw [integral_finsetSum _ fun m hmb => (hm m hmb).1]
  exact Finset.sum_congr rfl fun m hmb => (hm m hmb).2

/-- The number of births of realized lives is integrable over the draws, at any ages at which a
    finite number of births is expected. -/
theorem integrable_birthsBetween_realize (hX : IsFair X P) {a b : Age}
    (hfin : ∀ m ∈ Mode.bearing, h.offspring m (Ioc a b) ≠ ∞) :
    Integrable (fun o => (h.realize fun c => X c o).birthsBetween a b) P :=
  (h.birthsBetween_realize_mean hX hfin).1

/-- **The expected births are the mean number of births of realized lives**, at any ages at which
    a finite number of births is expected. -/
theorem integral_birthsBetween_realize (hX : IsFair X P) {a b : Age}
    (hfin : ∀ m ∈ Mode.bearing, h.offspring m (Ioc a b) ≠ ∞) :
    ∫ o, (h.realize fun c => X c o).birthsBetween a b ∂P = h.birthsBetween a b :=
  (h.birthsBetween_realize_mean hX hfin).2

end Mean

/-! ## Births, one by one -/

/-- The offspring that the individual bears at ages in `(a, b]`, in the life drawn by `ω`: offspring
    `k` of event `n` of mode `m`, for each `(m, n, k)`. -/
def births (a b : Age) : Set (Mode × ℕ × ℕ) :=
  {s | s.1 ∈ Mode.bearing ∧ a < h.reproduction.eventAge ω s.1 s.2.1 ∧
    h.reproduction.eventAge ω s.1 s.2.1 ≤ b ∧ s.2.2 < h.broodSize ω s.1 s.2.1}

private theorem exists_births_eq (a b : Age) : ∃ F : Finset (Mode × ℕ × ℕ),
    h.births ω a b = F ∧ (h.realize ω).birthsBetween a b = F.card := by
  classical
  -- By age `b`, the events of mode `m` are the first `K m`.
  choose K hK using fun m => exists_drawnTime_le_iff_lt (h.reproduction.events_Iic_lt_top m)
    (ω (.timing m)) b
  have hK' : ∀ m n, h.reproduction.eventAge ω m n ≤ b ↔ n < K m := hK
  set A := fun m => (Finset.range (K m)).filter fun n => a < h.reproduction.eventAge ω m n with hA
  set F := Mode.bearing.biUnion fun m => (A m).biUnion fun n =>
    (Finset.range (h.broodSize ω m n)).image fun k => (m, n, k) with hF
  refine ⟨F, ?_, ?_⟩
  · ext ⟨m, n, k⟩
    simp only [births, mem_ofPred_eq, hF, hA, Finset.coe_biUnion, mem_iUnion, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq, hK']
    constructor
    · rintro ⟨hm, ha, hn, hk⟩
      exact ⟨m, hm, n, ⟨hn, ha⟩, k, hk, rfl, rfl, rfl⟩
    · rintro ⟨m', hm, n', ⟨hn, ha⟩, k', hk, rfl, rfl, rfl⟩
      exact ⟨hm, ha, hn, hk⟩
  · -- Offspring of different events are different offspring.
    have hcard : F.card = ∑ m ∈ Mode.bearing, ∑ n ∈ A m, h.broodSize ω m n := by
      rw [hF, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.card_image_of_injective _ fun k k' hk => by simpa using hk,
            Finset.card_range]
        · intro n _ n' _ hne
          refine Finset.disjoint_left.mpr fun s hs hs' => hne ?_
          simp only [Finset.mem_image] at hs hs'
          obtain ⟨k, -, rfl⟩ := hs
          obtain ⟨k', -, hk'⟩ := hs'
          simp only [Prod.mk.injEq] at hk'
          exact hk'.2.1.symm
      · intro m _ m' _ hne
        refine Finset.disjoint_left.mpr fun s hs hs' => hne ?_
        simp only [Finset.mem_biUnion, Finset.mem_image] at hs hs'
        obtain ⟨n, -, k, -, rfl⟩ := hs
        obtain ⟨n', -, k', -, hk'⟩ := hs'
        simp only [Prod.mk.injEq] at hk'
        exact hk'.1.symm
    rw [hcard, birthsBetween, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [measureReal_def, ← lintegral_indicator_one measurableSet_Ioc,
      h.lintegral_offspring_realize_eq_tsum ω m (measurable_one.indicator measurableSet_Ioc),
      tsum_eq_sum (s := A m) fun n hn => ?_]
    · rw [ENNReal.toReal_sum fun n _ => ?_, Nat.cast_sum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hnK, ha⟩ := Finset.mem_filter.mp hn
        have hb := (hK' m n).mpr (Finset.mem_range.mp hnK)
        have hcoe := h.reproduction.coe_toReal_eventAge ω
          (ne_top_of_le_ne_top (EReal.coe_ne_top b) hb)
        have hmem : (h.reproduction.eventAge ω m n).toReal ∈ Ioc a b := by
          rw [← hcoe] at ha hb
          exact ⟨EReal.coe_lt_coe_iff.mp ha, EReal.coe_le_coe_iff.mp hb⟩
        simp [indicator_of_mem hmem]
      · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by
          rw [indicator_apply]
          split_ifs <;> simp)
    · by_cases htop : h.reproduction.eventAge ω m n = ⊤
      · simp [broodSize, htop]
      · rw [indicator_of_notMem, mul_zero]
        intro hx
        have hcoe := h.reproduction.coe_toReal_eventAge ω htop
        refine hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hK' m n).mp ?_), ?_⟩)
        · rw [← hcoe]
          exact EReal.coe_le_coe_iff.mpr hx.2
        · rw [← hcoe]
          exact EReal.coe_lt_coe_iff.mpr hx.1

/-- Finitely many offspring are borne between two ages. -/
theorem finite_births (a b : Age) : (h.births ω a b).Finite := by
  obtain ⟨F, hF, -⟩ := h.exists_births_eq ω a b
  rw [hF]
  exact F.finite_toSet

/-- **The births of a realized life are counted one by one**: the expected births of a realized life
    between two ages are the number of offspring that it bears between them. -/
theorem birthsBetween_realize (a b : Age) :
    (h.realize ω).birthsBetween a b = (h.births ω a b).ncard := by
  obtain ⟨F, hF, hcard⟩ := h.exists_births_eq ω a b
  rw [hcard, hF, ncard_coe_finset]

end LifeHistory

/-! ## Realized development -/

namespace LifeHistoryProgram

variable {S K P D : Type*} {G : S → Type*} {dev : LifeHistoryProgram S G K P D}

/-- Realized development: the life drawn by `ω` from the life history that a genome develops in its
    environment. The individual dies when the survival it develops falls below its draw, so that
    crowding, heat or hunger decide who dies as well as who grows. -/
noncomputable def realize (dev : LifeHistoryProgram S G K P D) (ω : Chance → Draw) :
    LifeHistoryProgram S G K P D :=
  fun s g σ => (dev s g σ).realize ω

/-- **Realized development keeps the delay of development.** Whether an individual is alive at an
    age, and the events it has had by then, depend on the environment met up to that age, less the
    delay. -/
theorem RespondsWithDelay.realize {δ : ℝ} (hdev : dev.RespondsWithDelay δ) (ω : Chance → Draw) :
    (dev.realize ω).RespondsWithDelay δ := by
  intro s g σ σ' a hσ
  obtain ⟨hl, hz, hR⟩ := hdev s g σ σ' a hσ
  refine ⟨?_, hz, fun m => Reproduction.realize_congr ω hR m⟩
  rcases le_or_gt a 0 with ha | ha
  · rw [Survival.eq_one_of_nonpos _ ha, Survival.eq_one_of_nonpos _ ha]
  · simp only [LifeHistoryProgram.realize]
    rw [LifeHistory.survival_realize _ ω ha, LifeHistory.survival_realize _ ω ha, hl]

/-- Realized individuals do not reproduce earlier than expected ones may. -/
theorem MaturesAfter.realize {α : Age} (hdev : dev.MaturesAfter α) (ω : Chance → Draw) :
    (dev.realize ω).MaturesAfter α := fun s g σ m =>
  drawnEvents_Iic_eq_zero ((dev s g σ).reproduction.events_Iic_lt_top m)
    ((dev s g σ).reproduction.events_Iic_zero m) _ (hdev s g σ m)

/-- Drawing the lives of individuals that ignore the others leaves them ignoring the others. -/
theorem IgnoresOthers.realize (hdev : dev.IgnoresOthers) (ω : Chance → Draw) :
    (dev.realize ω).IgnoresOthers := fun s g σ σ' hσ =>
  congrArg (fun l => l.realize ω) (hdev s g σ σ' hσ)

/-- Drawing the lives of individuals whose survival follows the drivers leaves it following
    them. -/
theorem SurvivalFollowsDrivers.realize (hdev : dev.SurvivalFollowsDrivers) (ω : Chance → Draw) :
    (dev.realize ω).SurvivalFollowsDrivers := fun s g σ σ' hσ =>
  congrArg (fun l : Survival => Survival.step (l.quantile (ω .death))) (hdev s g σ σ' hσ)

end LifeHistoryProgram
