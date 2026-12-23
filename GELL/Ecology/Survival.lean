module

public import GELL.Time
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Survival

The probability `l(x)` that an individual lives to age `x` (Roff 1992, 2002): `1` at birth, never
increasing, and between `0` and `1`. It counts the individuals that reach age `x`, including those
that die at exactly that age, so it is continuous from the left (`Survival.leftContinuous`): an
individual that reaches an age acts at that age, and dies after. A constant hazard `μ` gives
exponential survival, `l(x) = e^{-μx}` (`Survival.constantHazard`); a mortality pulse kills a
fraction of the individuals reaching an age (`Survival.pulse`); an individual with a known
lifespan `d`, possibly infinite, is alive up to age `d` (`Survival.step`).

The probability of being alive at age `x` is the survival after birth and `0` before
(`Survival.alive`). Random lifespans with a given survival always exist: draw `u` uniformly and
take the last age `x` with `u ≤ l(x)` (`Survival.quantile`, `Survival.le_quantile_iff`).

## References

* Roff, D. A. (1992). *The Evolution of Life Histories: Theory and Analysis*. Chapman & Hall.
* Roff, D. A. (2002). *Life History Evolution*. Sinauer.
-/

open Set Filter Topology

/-- Survival: the probability `l(x)` that an individual lives to age `x`. -/
@[ext] structure Survival where
  /-- The probability of living to each age. -/
  prob : Age → ℝ
  /-- Every individual is alive at birth. -/
  prob_zero : prob 0 = 1
  /-- Survival never increases with age. -/
  antitone : Antitone prob
  /-- Survival is continuous from the left: individuals that die at exactly age `x` reached it. -/
  leftContinuous : ∀ x, ContinuousWithinAt prob (Iic x) x
  /-- Survival is a probability: it is never negative... -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- ...and never above `1`. -/
  le_one : ∀ x, prob x ≤ 1

namespace Survival

instance : CoeFun Survival fun _ => Age → ℝ := ⟨prob⟩

variable (l : Survival)

/-- Before birth, survival is `1`. -/
theorem eq_one_of_nonpos {x : Age} (hx : x ≤ 0) : l x = 1 :=
  le_antisymm (l.le_one x) (l.prob_zero ▸ l.antitone hx)

/-! ## Being alive -/

/-- The probability of being alive at age `x`: the survival after birth, `0` before. -/
noncomputable def alive (x : Age) : ℝ :=
  if 0 ≤ x then l x else 0

/-- From birth on, the probability of being alive is the survival. -/
theorem alive_of_nonneg {x : Age} (hx : 0 ≤ x) : l.alive x = l x :=
  ite_eq_left hx

/-- Before birth, the probability of being alive is `0`. -/
theorem alive_of_neg {x : Age} (hx : x < 0) : l.alive x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Being alive at an age depends on the survival at that age only. -/
theorem alive_congr {l l' : Survival} {x : Age} (h : l x = l' x) : l.alive x = l'.alive x := by
  simp only [alive, h]

/-- Every individual is alive at birth. -/
@[simp] theorem alive_zero : l.alive 0 = 1 := by
  rw [l.alive_of_nonneg le_rfl, l.prob_zero]

/-- A probability of being alive is never negative. -/
theorem alive_nonneg (x : Age) : 0 ≤ l.alive x := by
  unfold alive
  split_ifs
  · exact l.nonneg x
  · exact le_rfl

/-- A probability of being alive is never above `1`. -/
theorem alive_le_one (x : Age) : l.alive x ≤ 1 := by
  unfold alive
  split_ifs
  · exact l.le_one x
  · exact zero_le_one

/-- After birth, an individual is ever less likely to be alive. -/
theorem alive_antitoneOn : AntitoneOn l.alive (Ici 0) := fun x hx y hy hxy => by
  rw [l.alive_of_nonneg hx, l.alive_of_nonneg hy]
  exact l.antitone hxy

/-- The probability of being alive is measurable in age. -/
theorem measurable_alive : Measurable l.alive :=
  Measurable.ite measurableSet_Ici l.antitone.measurable measurable_const

/-! ## Examples -/

/-- Survival with a constant hazard `μ`: exponential, `l(x) = e^{-μx}`. -/
noncomputable def constantHazard (μ : ℝ) (hμ : 0 ≤ μ) : Survival where
  prob x := Real.exp (-(μ * max x 0))
  prob_zero := by simp
  antitone x y hxy :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) hμ))
  leftContinuous x :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.max continuous_const)).neg).continuousWithinAt
  nonneg _ := (Real.exp_pos _).le
  le_one _ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ (le_max_right _ _)))

/-- Survival with a mortality pulse at age `a`: a fraction `1 - c` of the individuals reaching age
    `a` die there, after acting at that age. -/
noncomputable def pulse (a c : Age) (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : Survival where
  prob x := if x ≤ a then l x else c * l x
  prob_zero := by simp [ha, l.prob_zero]
  antitone x y hxy := by
    dsimp only
    split_ifs with hy hx hx
    · exact l.antitone hxy
    · exact absurd (hxy.trans hy) hx
    · exact (mul_le_of_le_one_left (l.nonneg y) hc₁).trans (l.antitone hxy)
    · exact mul_le_mul_of_nonneg_left (l.antitone hxy) hc₀
  leftContinuous x := by
    by_cases hxa : x ≤ a
    · exact (l.leftContinuous x).congr (fun y hy => ite_eq_left ((mem_Iic.mp hy).trans hxa))
        (ite_eq_left hxa)
    · refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const.mul (l.leftContinuous x)) ?_ (ite_eq_right hxa)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (not_le.mp hxa))] with y hy
      exact ite_eq_right (not_le.mpr hy)
  nonneg x := by
    split_ifs
    · exact l.nonneg x
    · exact mul_nonneg hc₀ (l.nonneg x)
  le_one x := by
    split_ifs
    · exact l.le_one x
    · exact (mul_le_of_le_one_left (l.nonneg x) hc₁).trans (l.le_one x)

/-- The survival of an individual that lives exactly to age `d`, which may be infinite: `1` up to
    `d`, `0` after. An individual is always alive at birth, whatever `d`. -/
noncomputable def step (d : EReal) : Survival where
  prob x := if x ≤ 0 ∨ (x : EReal) ≤ d then 1 else 0
  prob_zero := by simp
  antitone x y hxy := by
    dsimp only
    by_cases hy : y ≤ 0 ∨ (y : EReal) ≤ d
    · have hx : x ≤ 0 ∨ (x : EReal) ≤ d :=
        hy.imp (fun h => hxy.trans h) (fun h => (EReal.coe_le_coe_iff.mpr hxy).trans h)
      simp only [hx, hy, ↓reduceIte, le_refl]
    · by_cases hx : x ≤ 0 ∨ (x : EReal) ≤ d
      · simp only [hx, hy, ↓reduceIte, zero_le_one]
      · simp only [hx, hy, ↓reduceIte, le_refl]
  leftContinuous x := by
    by_cases hx : x ≤ 0 ∨ (x : EReal) ≤ d
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => ?_) (ite_eq_left hx)
      exact ite_eq_left (hx.imp (fun h => (mem_Iic.mp hy).trans h)
        (fun h => (EReal.coe_le_coe_iff.mpr (mem_Iic.mp hy)).trans h))
    · have hx' := hx
      push Not at hx'
      refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (0 : ℝ))) ?_
        (ite_eq_right hx)
      have hopen : {y : ℝ | d < (y : EReal)} ∈ 𝓝 x :=
        (isOpen_Ioi.preimage continuous_coe_real_ereal).mem_nhds hx'.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Ioi_mem_nhds hx'.1) hopen)]
        with y hy
      exact ite_eq_right (not_or.mpr ⟨not_le.mpr hy.1, not_le.mpr hy.2⟩)
  nonneg x := by
    split_ifs <;> norm_num
  le_one x := by
    split_ifs <;> norm_num

/-- The step survival is `1` up to the lifespan and `0` after. -/
theorem step_apply (d : EReal) (x : ℝ) :
    step d x = if x ≤ 0 ∨ (x : EReal) ≤ d then 1 else 0 :=
  rfl

/-- An individual with lifespan `d` is alive from its birth to age `d`. -/
theorem alive_step (d : EReal) (x : ℝ) :
    (step d).alive x = if 0 ≤ x ∧ (x ≤ 0 ∨ (x : EReal) ≤ d) then 1 else 0 := by
  by_cases hx : 0 ≤ x
  · simp only [alive, hx, ↓reduceIte, step_apply, true_and]
  · simp only [alive, hx, ↓reduceIte, false_and]

/-- With a lifespan that is not negative, being alive is having an age between `0` and the
    lifespan. -/
theorem alive_step_of_nonneg {d : EReal} (hd : 0 ≤ d) (x : ℝ) :
    (step d).alive x = if 0 ≤ x ∧ (x : EReal) ≤ d then 1 else 0 := by
  rw [alive_step]
  refine if_congr (and_congr_right fun hx => ⟨fun h => h.elim (fun h0 => ?_) id, Or.inr⟩) rfl rfl
  have : x = 0 := le_antisymm h0 hx
  rw [this]
  exact_mod_cast hd

/-- An individual with a known lifespan is alive or dead. -/
theorem alive_step_eq_zero_or_one (d : EReal) (x : ℝ) :
    (step d).alive x = 0 ∨ (step d).alive x = 1 := by
  rw [alive_step]
  split_ifs <;> simp

/-- Being alive at a given age is measurable in the lifespan. -/
theorem measurable_alive_step (x : ℝ) : Measurable fun d : EReal => (step d).alive x := by
  simp only [alive_step]
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h0 : 0 ≤ x
  · by_cases h1 : x ≤ 0
    · have : {d : EReal | 0 ≤ x ∧ (x ≤ 0 ∨ (x : EReal) ≤ d)} = univ := by
        ext d
        simp [h0, h1]
      rw [this]
      exact MeasurableSet.univ
    · have : {d : EReal | 0 ≤ x ∧ (x ≤ 0 ∨ (x : EReal) ≤ d)} = Ici (x : EReal) := by
        ext d
        simp [h0, h1]
      rw [this]
      exact measurableSet_Ici
  · have : {d : EReal | 0 ≤ x ∧ (x ≤ 0 ∨ (x : EReal) ≤ d)} = ∅ := by
      ext d
      simp [h0]
    rw [this]
    exact MeasurableSet.empty

/-! ## Lifespans with a given survival -/

/-- The lifespan at the quantile `u`: the last age `x` to which a share `u` of the individuals
    survive, `u ≤ l(x)`. It is infinite when that share never dies. Drawing `u` uniformly between
    `0` and `1` gives a random lifespan whose survival is `l`. -/
noncomputable def quantile (u : ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x | u ≤ l x})

/-- An individual at quantile `u` lives to age `x` exactly when `u ≤ l(x)`. -/
theorem le_quantile_iff (u x : ℝ) : (x : EReal) ≤ l.quantile u ↔ u ≤ l x := by
  constructor
  · intro h
    -- Every earlier age is reached by the share `u`; so is `x`, by continuity from the left.
    have hlt : ∀ y, y < x → u ≤ l y := fun y hy => by
      have hy' : (y : EReal) < l.quantile u := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hy) h
      obtain ⟨_, ⟨z, hz, rfl⟩, hyz⟩ := lt_sSup_iff.mp hy'
      exact le_trans hz (l.antitone (EReal.coe_lt_coe_iff.mp hyz).le)
    have htend : Tendsto l (𝓝[<] x) (𝓝 (l x)) :=
      (l.leftContinuous x).tendsto.mono_left (nhdsWithin_mono x Iio_subset_Iic_self)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy => hlt y hy)
  · intro h
    exact le_sSup ⟨x, h, rfl⟩

/-- A known lifespan is the same at every quantile. -/
theorem step_quantile_step (d : EReal) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    step ((step d).quantile u) = step d := by
  ext x
  have hiff : u ≤ step d x ↔ x ≤ 0 ∨ (x : EReal) ≤ d := by
    rw [step_apply]
    split_ifs with h
    · exact iff_of_true hu₁ h
    · exact iff_of_false (not_le.mpr hu₀) h
  change (if x ≤ 0 ∨ (x : EReal) ≤ (step d).quantile u then (1 : ℝ) else 0) =
    if x ≤ 0 ∨ (x : EReal) ≤ d then 1 else 0
  simp only [le_quantile_iff, hiff, or_self_left]

/-- Higher quantiles die earlier. -/
theorem quantile_antitone : Antitone l.quantile := fun _ _ huv =>
  sSup_le_sSup (image_mono fun _ hx => le_trans huv hx)

/-- The quantiles of a survival function are measurable. -/
theorem measurable_quantile : Measurable l.quantile :=
  l.quantile_antitone.measurable

/-- Lifespans are never negative. -/
theorem quantile_nonneg {u : ℝ} (hu : u ≤ 1) : 0 ≤ l.quantile u := by
  have := (l.le_quantile_iff u 0).mpr (by rw [l.prob_zero]; exact hu)
  exact_mod_cast this

end Survival
