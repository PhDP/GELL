module

public import GELL.Time
public import GELL.Genetics.GeneticSystem
public import GELL.Mathematics.Chance

@[expose] public section

/-!
# Reproduction

The reproduction of an individual, in two parts.
* *When*: for each mode (`Mode`), the expected number of reproductive events by age, for an
  individual alive at that age. It is a measure, so that it can be a rate, for repeated breeding
  (`Reproduction.continual`), or point masses, for breeding at given ages
  (`Reproduction.semelparous`, `Reproduction.atAges`). A mass of `1` at an age is exactly one
  breeding event at that age (`drawnEvents_dirac`).
* *How many*: the number of offspring of an event, a natural number with a distribution that can
  depend on the mode and the age (clutches, litters).

What an offspring is worth to its parent is not part of reproduction: it follows from the genetic
system (`GeneticSystem.share`).

No reproduction happens before or at birth (`Reproduction.events_Iic_zero`). The expected number
of events up to any age is finite and the distribution of clutches is measurable in age, so that
reproduction can be integrated over ages.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The mean of a distribution of numbers of offspring. -/
noncomputable def clutchMean (κ : PMF ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (κ n).toReal

/-- The mean of a clutch is never negative. -/
theorem clutchMean_nonneg (κ : PMF ℕ) : 0 ≤ clutchMean κ :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg

/-- A clutch of exactly `n` offspring has a finite mean... -/
theorem summable_clutch_pure (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) * ((PMF.pure n) k).toReal :=
  summable_of_ne_finset_zero (s := {n}) fun k hk => by
    simp only [Finset.mem_singleton] at hk
    simp [PMF.pure_apply, hk]

/-- ...which is `n`. -/
@[simp] theorem clutchMean_pure (n : ℕ) : clutchMean (PMF.pure n) = n := by
  rw [clutchMean, tsum_eq_single n fun k hk => by simp [PMF.pure_apply, hk]]
  simp

/-- A finite mean, as an extended number. -/
theorem ofReal_clutchMean {κ : PMF ℕ} (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) :
    ENNReal.ofReal (clutchMean κ) = ∑' n : ℕ, (n : ℝ≥0∞) * κ n := by
  rw [clutchMean, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg n.cast_nonneg ENNReal.toReal_nonneg) hκ]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (κ.apply_ne_top n)]

/-- **Over the draws, the mean size of a clutch is its expected size.** -/
theorem lintegral_drawCount_eq_clutchMean {κ : PMF ℕ}
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) :
    ∫⁻ u : Draw, (κ.drawCount u : ℝ≥0∞) = ENNReal.ofReal (clutchMean κ) := by
  rw [κ.lintegral_drawCount, ofReal_clutchMean hκ]

/-- Reproduction: when an individual reproduces, by which mode, and how many offspring each event
    produces. -/
@[ext] structure Reproduction where
  /-- The expected number of reproductive events of each mode by age, for an individual alive at
      that age: a rate for repeated breeding, a point mass of `1` for exactly one breeding
      event. -/
  events : Mode → Measure Age
  /-- The distribution of the number of offspring of an event of mode `m` at age `x`. -/
  clutch : Mode → Age → PMF ℕ
  /-- No reproduction before or at birth. -/
  events_Iic_zero : ∀ m, events m (Iic 0) = 0
  /-- The expected number of events up to any age is finite. -/
  events_Iic_lt_top : ∀ m (b : Age), events m (Iic b) < ∞
  /-- Clutches have a finite mean. -/
  clutch_summable : ∀ m x, Summable fun n : ℕ => (n : ℝ) * (clutch m x n).toReal
  /-- The distribution of clutches is measurable in age, so that reproduction can be integrated
      over ages. -/
  measurable_clutch : ∀ m n, Measurable fun x => clutch m x n

namespace Reproduction

variable (R : Reproduction)

/-- The mean number of offspring of an event of mode `m` at age `x`. -/
noncomputable def meanClutch (m : Mode) (x : Age) : ℝ :=
  clutchMean (R.clutch m x)

/-- A mean clutch is never negative. -/
theorem meanClutch_nonneg (m : Mode) (x : Age) : 0 ≤ R.meanClutch m x :=
  clutchMean_nonneg _

/-- The mean clutch is measurable in age. -/
theorem measurable_meanClutch (m : Mode) : Measurable (R.meanClutch m) := by
  have h : R.meanClutch m = fun x => (∑' n : ℕ, (n : ℝ≥0∞) * R.clutch m x n).toReal := by
    funext x
    rw [← ofReal_clutchMean (R.clutch_summable m x),
      ENNReal.toReal_ofReal (clutchMean_nonneg _)]
    rfl
  rw [h]
  exact (Measurable.tsum fun n => (R.measurable_clutch m n).const_mul _).ennreal_toReal

/-- Reproduction by the modes `M` only: obligately asexual for `{clonal}`, obligately outcrossing
    for `{outcrossed, sired}`. -/
def UsesOnly (M : Finset Mode) : Prop :=
  ∀ m, m ∉ M → R.events m = 0

/-- The individual breeds by mode `m` at age `a`: some reproduction by that mode is expected at
    ages just before `a`, or at `a`. For a point mass, it is at that age; for a rate, at the ages
    at which the rate is positive. Reading only ages up to `a`, whether an individual breeds does
    not depend on its future. -/
def BreedsAt (m : Mode) (a : Age) : Prop :=
  ∀ ε > 0, 0 < R.events m (Ioc (a - ε) a)

/-- An individual breeds after its birth. -/
theorem BreedsAt.pos {R : Reproduction} {m : Mode} {a : Age} (h : R.BreedsAt m a) : 0 < a := by
  by_contra ha
  have h1 := h 1 one_pos
  have h0 : R.events m (Ioc (a - 1) a) = 0 :=
    measure_mono_null (fun x hx => hx.2.trans (not_lt.mp ha)) (R.events_Iic_zero m)
  rw [h0] at h1
  exact lt_irrefl 0 h1

/-- Whether an individual breeds at an age depends on its reproduction up to that age. -/
theorem breedsAt_congr {R R' : Reproduction} {m : Mode} {a : Age}
    (h : (R.events m).restrict (Iic a) = (R'.events m).restrict (Iic a)) :
    R.BreedsAt m a ↔ R'.BreedsAt m a := by
  refine forall₂_congr fun ε _ => ?_
  have hsub : Ioc (a - ε) a ⊆ Iic a := Ioc_subset_Iic_self
  rw [← Measure.restrict_eq_self (R.events m) hsub, h, Measure.restrict_eq_self (R'.events m) hsub]

/-- Continual reproduction: events of each mode `m` at a constant rate `β m` at every age after
    birth, with clutches whose mean `k m` does not depend on age. With the shares `share` of the
    genetic system, the genetic contribution per unit of time is
    `c = ∑ₘ share m · β m · k m`. -/
def IsContinual (share : Mode → ℝ) (c : ℝ) : Prop :=
  ∃ (β : Mode → ℝ≥0) (k : Mode → ℝ),
    (∀ m, R.events m = (β m : ℝ≥0∞) • volume.restrict (Ioi 0)) ∧ (∀ m x, R.meanClutch m x = k m) ∧
      ∑ m, share m * (β m * k m) = c

/-- A function that takes a constant value outside a countable set is measurable. -/
theorem measurable_ite_mem_countable {A : Set Age} [DecidablePred (· ∈ A)] (hA : A.Countable)
    (f : Age → ℝ≥0∞) (c : ℝ≥0∞) : Measurable fun x => if x ∈ A then f x else c := by
  intro s _
  have hpre : (fun x => if x ∈ A then f x else c) ⁻¹' s =
      (A ∩ f ⁻¹' s) ∪ (Aᶜ ∩ {_x | c ∈ s}) := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hpre]
  refine MeasurableSet.union (hA.mono inter_subset_left).measurableSet
    (MeasurableSet.inter hA.measurableSet.compl ?_)
  by_cases hc : c ∈ s <;> simp [hc]

/-- No reproduction at all, as in sterile workers. -/
noncomputable def sterile : Reproduction where
  events _ := 0
  clutch _ _ := PMF.pure 0
  events_Iic_zero _ := by simp
  events_Iic_lt_top _ _ := by simp
  clutch_summable _ _ := summable_clutch_pure 0
  measurable_clutch _ _ := measurable_const

/-- The same reproduction, with empty clutches before birth, when nothing is expected. -/
noncomputable def fromBirth (R : Reproduction) : Reproduction where
  events := R.events
  clutch m a := if 0 ≤ a then R.clutch m a else PMF.pure 0
  events_Iic_zero := R.events_Iic_zero
  events_Iic_lt_top := R.events_Iic_lt_top
  clutch_summable m x := by
    split_ifs
    · exact R.clutch_summable m x
    · exact summable_clutch_pure 0
  measurable_clutch m n := by
    have h : (fun x : Age => (if 0 ≤ x then R.clutch m x else PMF.pure 0) n) =
        fun x => if 0 ≤ x then R.clutch m x n else PMF.pure 0 n := by
      funext x
      split_ifs <;> rfl
    rw [h]
    exact Measurable.ite measurableSet_Ici (R.measurable_clutch m n) measurable_const

/-- Reproduction at finitely many ages: for each mode `m`, exactly one event at each age of
    `ages m`, with clutch `κ m a` at age `a`. -/
noncomputable def atAges (ages : Mode → Finset Age) (hpos : ∀ m, ∀ a ∈ ages m, 0 < a)
    (κ : Mode → Age → PMF ℕ)
    (hκ : ∀ m a, Summable fun n : ℕ => (n : ℝ) * (κ m a n).toReal) : Reproduction where
  events m := ∑ a ∈ ages m, Measure.dirac a
  clutch m x := if x ∈ ages m then κ m x else PMF.pure 0
  events_Iic_zero m := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Measure.dirac_apply' a measurableSet_Iic]
    simp [not_le.mpr (hpos m a ha)]
  events_Iic_lt_top m b := by
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun a _ => measure_lt_top _ _
  clutch_summable m x := by
    split_ifs
    · exact hκ m x
    · exact summable_clutch_pure 0
  measurable_clutch m n := by
    have h : (fun x => (if x ∈ ages m then κ m x else PMF.pure 0) n) =
        fun x => if x ∈ ages m then κ m x n else PMF.pure 0 n := by
      funext x
      split_ifs <;> rfl
    rw [h]
    exact measurable_ite_mem_countable (A := (ages m : Set Age)) (ages m).countable_toSet _ _

/-- Semelparity: a single reproductive event, of mode `m`, at age `a`, with clutch `κ`. -/
noncomputable def semelparous (m : Mode) (a : Age) (ha : 0 < a) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) : Reproduction :=
  atAges (fun m' => if m' = m then {a} else ∅)
    (fun m' b hb => by
      by_cases hm : m' = m
      · rw [ite_eq_left hm, Finset.mem_singleton] at hb
        rwa [hb]
      · rw [ite_eq_right hm] at hb
        exact absurd hb (Finset.notMem_empty b))
    (fun _ _ => κ) fun _ _ => hκ

/-- Semelparity expects exactly one event of its mode, at its age. -/
theorem events_semelparous (m : Mode) (a : Age) (ha : 0 < a) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (m' : Mode) :
    (semelparous m a ha κ hκ).events m' = if m' = m then Measure.dirac a else 0 := by
  change ∑ b ∈ (if m' = m then {a} else ∅), Measure.dirac b = _
  split_ifs <;> simp

/-- Continual reproduction of mode `m`, at rate `β` at every age after birth, with clutch `κ`. -/
noncomputable def continual (m : Mode) (β : ℝ≥0) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) : Reproduction where
  events m' := if m' = m then (β : ℝ≥0∞) • volume.restrict (Ioi 0) else 0
  clutch _ _ := κ
  events_Iic_zero m' := by
    split_ifs
    · rw [smul_apply, Measure.restrict_apply measurableSet_Iic,
        show Iic (0 : ℝ) ∩ Ioi 0 = ∅ from Set.eq_empty_of_forall_notMem fun x hx =>
          not_lt.mpr hx.1 hx.2]
      simp
    · rfl
  events_Iic_lt_top m' b := by
    split_ifs
    · rw [smul_apply, Measure.restrict_apply measurableSet_Iic]
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top
        (lt_of_le_of_lt (measure_mono fun x hx => ?_) (measure_Ioc_lt_top (a := (0 : ℝ)) (b := b)))
      exact ⟨hx.2, hx.1⟩
    · simp
  clutch_summable _ _ := hκ
  measurable_clutch _ _ := measurable_const

/-- Continual reproduction of mode `m` at rate `β` contributes `share m · β · mean clutch` per unit
    of time. -/
theorem isContinual_continual (m : Mode) (β : ℝ≥0) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (share : Mode → ℝ) :
    (continual m β κ hκ).IsContinual share (share m * (β * clutchMean κ)) := by
  classical
  refine ⟨fun m' => if m' = m then β else 0, fun _ => clutchMean κ, fun m' => ?_,
    fun _ _ => rfl, ?_⟩
  · by_cases hm : m' = m <;> simp [continual, hm]
  · rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [hm'])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp

/-- An individual that reproduces continually breeds at every age after its birth. -/
theorem breedsAt_continual {m : Mode} {β : ℝ≥0} (hβ : 0 < β) {κ : PMF ℕ}
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) {a : Age} (ha : 0 < a) :
    (continual m β κ hκ).BreedsAt m a := by
  intro ε hε
  simp only [continual, ↓reduceIte]
  rw [smul_apply, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Ioc (max (a - ε) 0) a ⊆ Ioc (a - ε) a ∩ Ioi 0 := fun x hx =>
    ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩, (le_max_right _ _).trans_lt hx.1⟩
  have hvol : 0 < volume (Ioc (max (a - ε) 0) a) := by
    rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
    exact max_lt (by linarith) ha
  exact ENNReal.mul_pos (by simpa using hβ.ne') (hvol.trans_le (measure_mono hsub)).ne'

end Reproduction
