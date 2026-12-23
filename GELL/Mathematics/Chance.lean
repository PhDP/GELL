module

public import GELL.Mathematics.Frequencies
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# Chance

Outcomes read from uniform draws. A draw is a number above `0` and at most `1` (`Draw`), and every
chance event of an ecosystem can be read from one: which gamete, which mate, how many offspring,
at what age. Given the draws, everything is determined; over the draws, outcomes have the
distributions they were drawn from.

* **Which one** (`pickFrom`, `FreqDist.draw`). Among alternatives with weights, a draw takes each of
  them with a probability proportional to its weight, and never one of weight `0`. Over the
  draws, the mean of a variable is its average over the distribution (`FreqDist.integral_draw`).
* **How many** (`PMF.drawCount`). The number drawn from a distribution of numbers exceeds `k` when
  the draw is at most the probability of exceeding `k`. Its mean over the draws is the mean of the
  distribution (`PMF.lintegral_drawCount`).
* **When** (`eventTime`, `drawnEvents`). A measure `Λ` on times gives the expected number of events
  in every set of times. One draw `u` gives all the events: event number `n + 1` happens at the
  first time by which `n + u` events are expected. A mass of `1` at a time is then exactly one
  event at that time, whatever the draw (`drawnEvents_sum_dirac`), and drawing events from events
  already drawn changes nothing (`drawnEvents_drawnEvents`). A rate `β` gives events at regular
  intervals `1/β` from a random start. Over the draws, the mean number of events in every set of
  times is the expected one (`lintegral_drawnEvents`).

Families of draws are fair when they are uniform and independent (`IsFair`). A fair family with a
draw for every member of any set always exists (`fairDraws`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A uniform draw: a number above `0` and at most `1`. -/
abbrev Draw : Type := Ioc (0 : ℝ) 1

namespace Draw

/-- The uniform measure on draws. -/
noncomputable instance : MeasureSpace Draw := ⟨Measure.comap Subtype.val volume⟩

instance : IsProbabilityMeasure (volume : Measure Draw) :=
  ⟨by
    change Measure.comap Subtype.val volume univ = 1
    rw [comap_subtypeVal_apply measurableSet_Ioc, image_univ, Subtype.range_coe]
    simp⟩

instance : Inhabited Draw := ⟨⟨1, one_pos, le_rfl⟩⟩

/-- Averaging over draws is integrating over the numbers between `0` and `1`. -/
theorem lintegral_eq (f : ℝ → ℝ≥0∞) : ∫⁻ u : Draw, f u = ∫⁻ u in Ioc (0 : ℝ) 1, f u :=
  lintegral_subtype_comap measurableSet_Ioc f

/-- Whether a draw is at most `c` is measurable. -/
theorem measurable_ite_le (c : ℝ≥0∞) :
    Measurable fun u : Draw => if ENNReal.ofReal u ≤ c then (1 : ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_subtypeVal)
    measurable_const) measurable_const measurable_const

/-- A draw is at most `c` with probability `c`. -/
theorem lintegral_ite_le {c : ℝ≥0∞} (hc : c ≤ 1) :
    ∫⁻ u : Draw, (if ENNReal.ofReal u ≤ c then 1 else 0) = c := by
  rw [lintegral_eq fun u => if ENNReal.ofReal u ≤ c then 1 else 0]
  have hctop : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have hset : (fun u : ℝ => if ENNReal.ofReal u ≤ c then (1 : ℝ≥0∞) else 0) =
      (Iic c.toReal).indicator 1 := by
    funext u
    by_cases hu : u ≤ c.toReal
    · rw [indicator_of_mem (mem_Iic.mpr hu), ite_eq_left (ENNReal.ofReal_le_of_le_toReal hu)]
      rfl
    · rw [indicator_of_notMem (by simpa using hu), ite_eq_right]
      rw [ENNReal.ofReal_le_iff_le_toReal hctop]
      exact hu
  have hinter : Iic c.toReal ∩ Ioc 0 1 = Ioc 0 c.toReal := by
    ext u
    have h1 : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc)
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1⟩⟩
  rw [hset, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hctop]

end Draw

/-! ## Independent draws -/

/-- The draws `X`, one for each `c : C`, are fair: each is uniform, and they are independent. -/
structure IsFair {C Ω : Type*} [MeasurableSpace Ω] (X : C → Ω → Draw) (P : Measure Ω) : Prop where
  /-- Every draw is uniform. -/
  uniform : ∀ c, MeasurePreserving (X c) P volume
  /-- The draws are independent. -/
  indep : iIndepFun X P

/-- Fair draws for every member of `C`, finite or not. -/
noncomputable def fairDraws (C : Type*) : Measure (C → Draw) :=
  Measure.infinitePi fun _ => volume

noncomputable instance (C : Type*) : IsProbabilityMeasure (fairDraws C) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : C => (volume : Measure Draw)))

/-- **Fair draws exist**, for any number of chance events. -/
theorem isFair_fairDraws (C : Type*) :
    IsFair (fun (c : C) (ω : C → Draw) => ω c) (fairDraws C) where
  uniform c := measurePreserving_eval_infinitePi (fun _ : C => (volume : Measure Draw)) c
  indep := iIndepFun_infinitePi (P := fun _ : C => (volume : Measure Draw)) (X := fun _ => id)
    fun _ => measurable_id

namespace IsFair

variable {C Ω : Type*} [MeasurableSpace Ω] {X : C → Ω → Draw} {P : Measure Ω}

/-- Part of a fair family of draws is fair. -/
theorem precomp (hX : IsFair X P) {C' : Type*} {f : C' → C} (hf : Function.Injective f) :
    IsFair (fun c => X (f c)) P :=
  ⟨fun c => hX.uniform (f c), hX.indep.precomp hf⟩

/-- Averages of a function of one fair draw. -/
theorem lintegral_one (hX : IsFair X P) (a : C) {G : Draw → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (X a ω) ∂P = ∫⁻ u, G u :=
  (hX.uniform a).lintegral_comp hG

/-- Averages of a function of three fair draws can be taken one draw at a time. -/
theorem lintegral_three (hX : IsFair X P) {a b c : C} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {G : Draw × Draw × Draw → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (X a ω, X b ω, X c ω) ∂P = ∫⁻ u, ∫⁻ v, ∫⁻ w, G (u, v, w) := by
  have hm : ∀ c, Measurable (X c) := fun c => (hX.uniform c).measurable
  have hP : IsProbabilityMeasure P := hX.indep.isProbabilityMeasure
  have h2 : MeasurePreserving (fun ω => (X b ω, X c ω)) P (volume.prod volume) :=
    ⟨(hm b).prodMk (hm c), by
      rw [(hX.indep.indepFun hbc).map_prod_eq_prod_map_map (hm b).aemeasurable (hm c).aemeasurable,
        (hX.uniform b).map_eq, (hX.uniform c).map_eq]⟩
  have h3 : MeasurePreserving (fun ω => (X a ω, X b ω, X c ω)) P
      (volume.prod (volume.prod volume)) :=
    ⟨(hm a).prodMk ((hm b).prodMk (hm c)), by
      rw [(hX.indep.indepFun_prodMk hm b c a hab.symm hac.symm).symm.map_prod_eq_prod_map_map
        (hm a).aemeasurable ((hm b).prodMk (hm c)).aemeasurable, (hX.uniform a).map_eq, h2.map_eq]⟩
  rw [h3.lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun u => ?_
  exact lintegral_prod (fun z => G (u, z)) (hG.comp measurable_prodMk_left).aemeasurable

end IsFair

/-! ## Which one -/

section Pick

variable {α : Type*}

/-- The element of a list at which the cumulated weights reach `v`. Elements of weight `0` are never
    taken, and nothing is when `v` exceeds the total weight. -/
noncomputable def pick (w : α → ℝ) : List α → ℝ → Option α
  | [], _ => none
  | a :: l, v => if 0 < w a ∧ v ≤ w a then some a else pick w l (v - w a)

/-- What is taken is in the list, with a positive weight. -/
theorem mem_and_pos_of_pick {w : α → ℝ} {l : List α} {v : ℝ} {a : α}
    (h : pick w l v = some a) : a ∈ l ∧ 0 < w a := by
  induction l generalizing v with
  | nil => simp [pick] at h
  | cons b l ih =>
    rw [pick] at h
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      exact ⟨List.mem_cons_self, hb.1⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-- Something is taken up to the total weight. -/
theorem pick_isSome {w : α → ℝ} {l : List α} {v : ℝ} (hv : 0 < v) (hsum : v ≤ (l.map w).sum) :
    (pick w l v).isSome := by
  induction l generalizing v with
  | nil => simp at hsum; linarith
  | cons b l ih =>
    rw [pick]
    split_ifs with hb
    · rfl
    · rw [List.map_cons, List.sum_cons] at hsum
      have hv' : 0 < v - w b := by
        by_contra hneg
        exact hb ⟨by linarith, by linarith⟩
      exact ih hv' (by linarith)

/-- What is taken is a measurable function of `v`. -/
theorem measurable_pick (w : α → ℝ) (l : List α) (F : Option α → ℝ≥0∞) :
    Measurable fun v => F (pick w l v) := by
  induction l with
  | nil =>
    simp only [pick]
    exact measurable_const
  | cons b l ih =>
    simp only [pick, apply_ite F]
    exact Measurable.ite ((MeasurableSet.const _).inter measurableSet_Iic) measurable_const
      (ih.comp (measurable_id.sub_const _))

/-- Each element is taken over an interval of length its weight. -/
theorem lintegral_pick {w : α → ℝ} {l : List α} (hw : ∀ a ∈ l, 0 ≤ w a) (F : Option α → ℝ≥0∞) :
    ∫⁻ v in Ioc 0 (l.map w).sum, F (pick w l v) =
      (l.map fun a => ENNReal.ofReal (w a) * F (some a)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : 0 ≤ w b := hw b List.mem_cons_self
    have hl : ∀ a ∈ l, 0 ≤ w a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have hs : 0 ≤ (l.map w).sum := List.sum_nonneg fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hl a ha
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih hl,
      ← Ioc_union_Ioc_eq_Ioc hb (le_add_of_nonneg_right hs),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    congr 1
    · have h : ∀ v ∈ Ioc 0 (w b), F (pick w (b :: l) v) = F (some b) := fun v hv => by
        rw [pick, ite_eq_left ⟨hv.1.trans_le hv.2, hv.2⟩]
      rw [setLIntegral_congr_fun measurableSet_Ioc h, setLIntegral_const, Real.volume_Ioc, sub_zero,
        mul_comm]
    · have h : ∀ v ∈ Ioc (w b) (w b + (l.map w).sum),
          F (pick w (b :: l) v) = F (pick w l (v - w b)) := fun v hv => by
        rw [pick, ite_eq_right fun h => absurd h.2 (not_le.mpr hv.1)]
      rw [setLIntegral_congr_fun measurableSet_Ioc h]
      have hpre : Ioc (w b) (w b + (l.map w).sum) =
          (fun v => v - w b) ⁻¹' Ioc 0 (l.map w).sum := by
        ext v
        simp only [mem_Ioc, mem_preimage]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      rw [hpre]
      exact (measurePreserving_sub_right volume (w b)).setLIntegral_comp_preimage measurableSet_Ioc
        (measurable_pick w l F)

/-- One of the elements of `s`, each with a probability proportional to its weight `w`; none when
    every weight is `0`. -/
noncomputable def pickFrom (s : Finset α) (w : α → ℝ) (u : Draw) : Option α :=
  pick w s.toList (u * ∑ a ∈ s, w a)

/-- What is taken is in `s`, with a positive weight. -/
theorem mem_and_pos_of_pickFrom {s : Finset α} {w : α → ℝ} {u : Draw} {a : α}
    (h : pickFrom s w u = some a) : a ∈ s ∧ 0 < w a := by
  have := mem_and_pos_of_pick h
  rwa [Finset.mem_toList] at this

/-- Something is taken when the weights have a positive sum. -/
theorem pickFrom_isSome {s : Finset α} {w : α → ℝ} (h : 0 < ∑ a ∈ s, w a) (u : Draw) :
    (pickFrom s w u).isSome :=
  pick_isSome (mul_pos u.2.1 h) (by
    rw [Finset.sum_map_toList]
    exact mul_le_of_le_one_left h.le u.2.2)

end Pick

namespace FreqDist

variable {R : Type*} [Fintype R] (p : FreqDist R)

/-- An outcome drawn from a distribution. -/
noncomputable def draw (u : Draw) : R :=
  (pickFrom Finset.univ p.prob u).get (pickFrom_isSome (by rw [p.total]; exact one_pos) u)

/-- The outcome drawn, as what is taken. -/
theorem pickFrom_eq_some_draw (u : Draw) : pickFrom Finset.univ p.prob u = some (p.draw u) :=
  (Option.some_get _).symm

/-- Whatever the draw, the outcome is a possible one. -/
theorem draw_pos (u : Draw) : 0 < p.prob (p.draw u) :=
  (mem_and_pos_of_pickFrom (p.pickFrom_eq_some_draw u)).2

/-- A sure outcome is drawn surely. -/
@[simp] theorem draw_pure [DecidableEq R] (r : R) (u : Draw) : (pure r).draw u = r := by
  have h := (pure r).draw_pos u
  rw [pure] at h
  dsimp only at h
  split_ifs at h with hr
  · exact hr
  · exact absurd h (lt_irrefl 0)

/-- What is drawn is a measurable function of the draw. -/
theorem measurable_draw (F : R → ℝ≥0∞) : Measurable fun u : Draw => F (p.draw u) := by
  have h : (fun u : Draw => F (p.draw u)) = fun u : Draw =>
      (fun v : ℝ => (fun o : Option R => o.elim 0 F)
        (pick p.prob Finset.univ.toList v)) (u * ∑ r, p.prob r) := by
    funext u
    change F (p.draw u) = (pickFrom Finset.univ p.prob u).elim 0 F
    rw [p.pickFrom_eq_some_draw u]
    rfl
  rw [h]
  exact (measurable_pick p.prob _ fun o => o.elim 0 F).comp
    (measurable_subtypeVal.mul_const _)

/-- Over the draws, each outcome comes with its probability. -/
theorem lintegral_draw (F : R → ℝ≥0∞) :
    ∫⁻ u : Draw, F (p.draw u) = ∑ r, ENNReal.ofReal (p.prob r) * F r := by
  have h : ∀ u : Draw, F (p.draw u) =
      (fun v : ℝ => (pick p.prob Finset.univ.toList v).elim 0 F) u := fun u => by
    change F (p.draw u) = (pick p.prob Finset.univ.toList (u : ℝ)).elim 0 F
    have hp := p.pickFrom_eq_some_draw u
    rw [pickFrom, p.total, mul_one] at hp
    rw [hp]
    rfl
  have hsum : (Finset.univ.toList.map p.prob).sum = 1 := by
    rw [Finset.sum_map_toList]
    exact p.total
  simp only [h]
  rw [Draw.lintegral_eq fun v => (pick p.prob Finset.univ.toList v).elim 0 F, ← hsum,
    lintegral_pick (fun r _ => p.nonneg r) fun o => o.elim 0 F, Finset.sum_map_toList]
  rfl

/-- **Over the draws, the mean of a variable is its average over the distribution.** -/
theorem integral_draw (x : R → ℝ) : ∫ u : Draw, x (p.draw u) = p.expect x := by
  classical
  have hmeas : ∀ r, MeasurableSet {u : Draw | p.draw u = r} := fun r => by
    have h := p.measurable_draw (fun s => if s = r then 1 else 0) (measurableSet_singleton 1)
    convert h using 1
    ext u
    by_cases hu : p.draw u = r <;> simp [hu]
  have hvol : ∀ r, volume.real {u : Draw | p.draw u = r} = p.prob r := fun r => by
    have h := p.lintegral_draw fun s => if s = r then 1 else 0
    have hind : (fun u : Draw => if p.draw u = r then (1 : ℝ≥0∞) else 0) =
        {u : Draw | p.draw u = r}.indicator 1 := by
      funext u
      simp [indicator_apply]
    rw [hind, lintegral_indicator_one (hmeas r)] at h
    rw [measureReal_def, h]
    simp [p.nonneg r]
  have hx : (fun u : Draw => x (p.draw u)) =
      fun u => ∑ r, {u : Draw | p.draw u = r}.indicator (fun _ => x r) u := by
    funext u
    simp [indicator_apply]
  rw [hx, integral_finsetSum _ fun r _ => (integrable_const _).indicator (hmeas r)]
  simp only [integral_indicator_const _ (hmeas _), hvol, smul_eq_mul]
  rfl

end FreqDist

/-! ## How many -/

namespace PMF

variable (κ : PMF ℕ)

/-- The probability that a number exceeds `k`. -/
noncomputable def exceed (k : ℕ) : ℝ≥0∞ := ∑' n, if k < n then κ n else 0

/-- Exceeding more is less likely. -/
theorem exceed_antitone : Antitone κ.exceed := fun j k hjk =>
  tsum_le_tsum fun n => by
    dsimp only
    by_cases h : k < n
    · rw [ite_eq_left h, ite_eq_left (hjk.trans_lt h)]
    · rw [ite_eq_right h]
      exact zero_le

/-- A probability of exceeding is at most `1`. -/
theorem exceed_le_one (k : ℕ) : κ.exceed k ≤ 1 :=
  (tsum_le_tsum fun n => by dsimp only; split_ifs <;> simp).trans_eq κ.tsum_coe

/-- Large numbers are unlikely: the probability of exceeding `k` tends to `0`. -/
theorem tendsto_exceed : Filter.Tendsto κ.exceed Filter.atTop (nhds 0) := by
  have h := ENNReal.tendsto_tsum_compl_atTop_zero (f := κ)
    (by rw [κ.tsum_coe]; exact ENNReal.one_ne_top)
  have hsub : κ.exceed = fun k => ∑' n : {n // n ∉ Finset.range (k + 1)}, κ n := by
    funext k
    refine Eq.trans (tsum_congr fun n => ?_) (tsum_subtype {n | n ∉ Finset.range (k + 1)} κ).symm
    simp only [indicator_apply, mem_ofPred_eq, Finset.mem_range, not_lt, Nat.succ_le_iff]
  rw [hsub]
  exact h.comp (Filter.tendsto_finset_range.comp (Filter.tendsto_add_atTop_nat 1))

/-- A number drawn from a distribution of numbers: the first one that is exceeded with a
    probability below the draw. -/
noncomputable def drawCount (u : Draw) : ℕ := sInf {n | κ.exceed n < ENNReal.ofReal u}

/-- The number drawn exceeds `k` when the draw is at most the probability of exceeding `k`. -/
theorem lt_drawCount_iff (u : Draw) (k : ℕ) :
    k < κ.drawCount u ↔ ENNReal.ofReal u ≤ κ.exceed k := by
  have hne : {n | κ.exceed n < ENNReal.ofReal u}.Nonempty := by
    have hu : (0 : ℝ≥0∞) < ENNReal.ofReal u := ENNReal.ofReal_pos.mpr u.2.1
    exact ((κ.tendsto_exceed.eventually (gt_mem_nhds hu)).exists)
  constructor
  · intro h
    exact not_lt.mp fun hk => absurd (Nat.sInf_le hk) (not_le.mpr h)
  · intro h
    by_contra hk
    exact absurd (Nat.sInf_mem hne) (not_lt.mpr (h.trans (κ.exceed_antitone (not_lt.mp hk))))

/-- What is drawn is possible: a number at least as large. -/
theorem exists_ne_zero_of_lt_drawCount {u : Draw} {k : ℕ} (h : k < κ.drawCount u) :
    ∃ n, k < n ∧ κ n ≠ 0 := by
  by_contra hno
  push Not at hno
  have h0 : κ.exceed k = 0 := tsum_eq_zero_iff.mpr fun n => by
    split_ifs with hn
    · exact hno n hn
    · rfl
  have := (κ.lt_drawCount_iff u k).mp h
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd u.2.1 (not_lt.mpr this)

/-- A sure number is drawn surely. -/
@[simp] theorem drawCount_pure (n : ℕ) (u : Draw) : (PMF.pure n).drawCount u = n := by
  have hex : ∀ k, (PMF.pure n).exceed k = if k < n then 1 else 0 := fun k => by
    rw [exceed, tsum_eq_single n fun j hj => by simp [PMF.pure_apply, hj]]
    simp
  have hlt : ∀ k, k < (PMF.pure n).drawCount u ↔ k < n := fun k => by
    rw [lt_drawCount_iff, hex]
    split_ifs with hk
    · simpa [hk] using u.2.2
    · simpa [hk] using u.2.1
  exact le_antisymm (not_lt.mp fun h => lt_irrefl _ ((hlt n).mp h))
    (not_lt.mp fun h => lt_irrefl _ ((hlt _).mpr h))

/-- The mean of a distribution of numbers adds the probabilities of exceeding each number. -/
theorem tsum_exceed : ∑' k, κ.exceed k = ∑' n : ℕ, (n : ℝ≥0∞) * κ n := by
  simp only [exceed]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_sum (s := Finset.range n) fun k hk =>
      ite_eq_right fun h => hk (Finset.mem_range.mpr h),
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)]
  simp

/-- The number drawn counts the `k` it exceeds. -/
theorem natCast_drawCount (u : Draw) : (κ.drawCount u : ℝ≥0∞) =
    ∑' k : ℕ, if ENNReal.ofReal u ≤ κ.exceed k then 1 else 0 := by
  simp only [← lt_drawCount_iff]
  rw [tsum_eq_sum (s := Finset.range (κ.drawCount u)) fun k hk =>
      ite_eq_right fun h => hk (Finset.mem_range.mpr h),
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)]
  simp

/-- The number drawn is measurable in the draw and in anything the distribution depends on
    measurably. -/
theorem measurable_drawCount {α : Type*} [MeasurableSpace α] {κ : α → PMF ℕ}
    (hκ : ∀ n, Measurable fun x => κ x n) {u : α → Draw} (hu : Measurable u) :
    Measurable fun x => ((κ x).drawCount (u x) : ℝ≥0∞) := by
  simp only [natCast_drawCount]
  refine Measurable.tsum fun k => Measurable.ite (measurableSet_le
    (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.comp hu)) ?_) measurable_const
      measurable_const
  exact Measurable.tsum fun n => by
    by_cases h : k < n
    · simpa only [h, ↓reduceIte] using hκ n
    · simpa only [h, ↓reduceIte] using measurable_const

/-- **Over the draws, the mean of the number drawn is the mean of the distribution.** -/
theorem lintegral_drawCount :
    ∫⁻ u : Draw, (κ.drawCount u : ℝ≥0∞) = ∑' n : ℕ, (n : ℝ≥0∞) * κ n := by
  simp only [natCast_drawCount]
  rw [lintegral_tsum fun k => (Draw.measurable_ite_le (κ.exceed k)).aemeasurable, ← tsum_exceed]
  exact tsum_congr fun k => Draw.lintegral_ite_le (κ.exceed_le_one k)

end PMF

/-! ## When -/

section Events

/-- Two measures on times that are finite up to every time, and agree up to every time, are
    equal. -/
theorem ext_of_Iic_lt_top {μ ν : Measure ℝ} (hfin : ∀ b, μ (Iic b) < ∞)
    (h : ∀ b, μ (Iic b) = ν (Iic b)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n : ℝ))
    (borel_eq_generateFrom_Iic ℝ ▸ BorelSpace.measurable_eq) isPiSystem_Iic
    (eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge x)) (fun n => ⟨n, rfl⟩)
    (fun n => (hfin _).ne) ?_
  rintro _ ⟨b, rfl⟩
  exact h b

variable (Λ : Measure ℝ)

/-- The first time by which `v` events are expected, `⊤` when there is none. -/
noncomputable def eventTime (v : ℝ≥0∞) : EReal :=
  sInf ((fun b : ℝ => (b : EReal)) '' {b | v ≤ Λ (Iic b)})

variable {Λ}

/-- `v` events are expected by time `b` exactly when the time of `v` events is at most `b`. -/
theorem eventTime_le_iff (hfin : ∀ b, Λ (Iic b) < ∞) (v : ℝ≥0∞) (b : ℝ) :
    eventTime Λ v ≤ b ↔ v ≤ Λ (Iic b) := by
  refine ⟨fun h => ?_, fun h => sInf_le ⟨b, h, rfl⟩⟩
  -- At every later time, `v` events are expected; so are they at `b`, by continuity from above.
  have hlt : ∀ c, b < c → v ≤ Λ (Iic c) := fun c hc => by
    obtain ⟨_, ⟨d, hd, rfl⟩, hdc⟩ := sInf_lt_iff.mp (h.trans_lt (EReal.coe_lt_coe_iff.mpr hc))
    exact le_trans hd (measure_mono (Iic_subset_Iic.mpr (EReal.coe_lt_coe_iff.mp hdc).le))
  have hinter : (⋂ c > b, Iic c) = Iic b := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx c hc => hx.trans hc.le⟩
  have htend := tendsto_measure_biInter_gt (μ := Λ) (s := fun c : ℝ => Iic c) (a := b)
    (fun c _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ h => Iic_subset_Iic.mpr h)
    ⟨b + 1, by simp, (hfin _).ne⟩
  rw [hinter] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun c hc => hlt c hc)

/-- More events take longer. -/
theorem eventTime_mono : Monotone (eventTime Λ) := fun _ _ h =>
  sInf_le_sInf (image_mono fun _ hb => h.trans hb)

/-- When no event is expected by time `0`, events happen later. -/
theorem eventTime_pos (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) {v : ℝ≥0∞} (hv : 0 < v) :
    0 < eventTime Λ v := by
  refine not_le.mp fun h => ?_
  have := (eventTime_le_iff hfin v 0).mp (by exact_mod_cast h)
  rw [h0] at this
  exact absurd hv (not_lt.mpr this)

/-- Two extended numbers are equal when the same real numbers are at least as large. -/
theorem EReal.eq_of_forall_le_coe_iff {x y : EReal} (h : ∀ c : ℝ, x ≤ c ↔ y ≤ c) : x = y :=
  le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun c hc => (h c).mpr hc.le)
    (EReal.le_of_forall_lt_iff_le.mp fun c hc => (h c).mp hc.le)

/-- The time of an event depends only on what is expected up to it. -/
theorem eventTime_eq_of_restrict_eq {Λ' : Measure ℝ} (hfin : ∀ b, Λ (Iic b) < ∞)
    (hfin' : ∀ b, Λ' (Iic b) < ∞) {b : ℝ} (h : Λ.restrict (Iic b) = Λ'.restrict (Iic b))
    {v : ℝ≥0∞} (hb : eventTime Λ v ≤ b) : eventTime Λ' v = eventTime Λ v := by
  have hiff : ∀ c : ℝ, c ≤ b → (eventTime Λ' v ≤ c ↔ eventTime Λ v ≤ c) := fun c hc => by
    rw [eventTime_le_iff hfin, eventTime_le_iff hfin',
      ← Measure.restrict_eq_self Λ (Iic_subset_Iic.mpr hc), h,
      Measure.restrict_eq_self Λ' (Iic_subset_Iic.mpr hc)]
  refine EReal.eq_of_forall_le_coe_iff fun c => ?_
  rcases le_total c b with hc | hc
  · exact hiff c hc
  · exact ⟨fun _ => hb.trans (EReal.coe_le_coe_iff.mpr hc),
      fun _ => ((hiff b le_rfl).mpr hb).trans (EReal.coe_le_coe_iff.mpr hc)⟩

variable (Λ)

/-- The time of event number `n + 1` for a draw `u`: the first time by which `n + u` events are
    expected, `⊤` when there is none. -/
noncomputable def drawnTime (u : Draw) (n : ℕ) : EReal :=
  eventTime Λ (n + ENNReal.ofReal u)

/-- The events of a draw `u`: a unit mass at the time of each of them. -/
noncomputable def drawnEvents (u : Draw) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    if drawnTime Λ u n = ⊤ then 0 else Measure.dirac (drawnTime Λ u n).toReal

variable {Λ}

/-- Event number `n + 1` has happened by time `b` exactly when `n + u` events are expected by
    then. -/
theorem drawnTime_le_iff (hfin : ∀ b, Λ (Iic b) < ∞) (u : Draw) (n : ℕ) (b : ℝ) :
    drawnTime Λ u n ≤ b ↔ n + ENNReal.ofReal u ≤ Λ (Iic b) :=
  eventTime_le_iff hfin _ b

/-- When no event is expected by time `0`, every event drawn happens later. -/
theorem drawnTime_pos (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u : Draw) (n : ℕ) :
    0 < drawnTime Λ u n :=
  eventTime_pos hfin h0 ((ENNReal.ofReal_pos.mpr u.2.1).trans_le le_add_self)

/-- Events come in order. -/
theorem drawnTime_mono (u : Draw) : Monotone (drawnTime Λ u) := fun _ _ h =>
  eventTime_mono (by gcongr)

/-- The time of an event is measurable in the draw. -/
theorem measurable_drawnTime (n : ℕ) : Measurable fun u : Draw => drawnTime Λ u n := by
  have hmono : Monotone fun v : ℝ => eventTime Λ (n + ENNReal.ofReal v) := fun v v' h =>
    eventTime_mono (by gcongr)
  exact hmono.measurable.comp measurable_subtypeVal

/-- Averages over the events of a draw add over the events. -/
theorem lintegral_drawnEvents_eq (u : Draw) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(drawnEvents Λ u) =
      ∑' n, if drawnTime Λ u n = ⊤ then 0 else F (drawnTime Λ u n).toReal := by
  rw [drawnEvents, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  split_ifs
  · exact lintegral_zero_measure F
  · exact lintegral_dirac' _ hF

/-- The number of events of a draw by time `b`. -/
theorem drawnEvents_Iic (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u : Draw) (b : ℝ) :
    drawnEvents Λ u (Iic b) = ∑' n : ℕ, if drawnTime Λ u n ≤ b then 1 else 0 := by
  rw [drawnEvents, Measure.sum_apply _ measurableSet_Iic]
  refine tsum_congr fun n => ?_
  have hpos := drawnTime_pos hfin h0 u n
  by_cases htop : drawnTime Λ u n = ⊤
  · simp [htop]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : EReal) = drawnTime Λ u n :=
      ⟨_, EReal.coe_toReal htop (EReal.bot_lt_zero.trans hpos).ne'⟩
    rw [← hc]
    simp [Measure.dirac_apply' _ (measurableSet_Iic (a := b)), indicator_apply]

/-- The events of a draw happen at its event times. -/
theorem drawnEvents_singleton_ne_zero_iff (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0)
    (u : Draw) (x : ℝ) : drawnEvents Λ u {x} ≠ 0 ↔ ∃ n, drawnTime Λ u n = x := by
  rw [drawnEvents, Measure.sum_apply _ (measurableSet_singleton x), ne_eq, tsum_eq_zero_iff]
  push Not
  refine exists_congr fun n => ?_
  have hpos := drawnTime_pos hfin h0 u n
  by_cases htop : drawnTime Λ u n = ⊤
  · simp [htop]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : EReal) = drawnTime Λ u n :=
      ⟨_, EReal.coe_toReal htop (EReal.bot_lt_zero.trans hpos).ne'⟩
    rw [← hc]
    simp [Measure.dirac_apply' _ (measurableSet_singleton x)]

/-- By any time, the events that have happened are the first `N` of them, for some `N`. -/
theorem exists_drawnTime_le_iff_lt (hfin : ∀ b, Λ (Iic b) < ∞) (u : Draw) (b : ℝ) :
    ∃ N : ℕ, ∀ n, drawnTime Λ u n ≤ b ↔ n < N := by
  classical
  have hex : ∃ n, ¬ drawnTime Λ u n ≤ b := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin b).ne
    refine ⟨n, fun h => ?_⟩
    exact absurd ((drawnTime_le_iff hfin u n b).mp h) (not_le.mpr (hn.trans_le le_self_add))
  refine ⟨Nat.find hex, fun n => ⟨fun h => ?_, fun h => not_not.mp (Nat.find_min hex h)⟩⟩
  by_contra hn
  exact Nat.find_spec hex ((drawnTime_mono u (not_lt.mp hn)).trans h)

/-- By any time, a draw makes a whole number of events. -/
theorem exists_drawnEvents_Iic_eq (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u : Draw)
    (b : ℝ) : ∃ N : ℕ, drawnEvents Λ u (Iic b) = N ∧ ∀ n, drawnTime Λ u n ≤ b ↔ n < N := by
  obtain ⟨N, hN⟩ := exists_drawnTime_le_iff_lt hfin u b
  refine ⟨N, ?_, hN⟩
  rw [drawnEvents_Iic hfin h0]
  simp only [hN]
  rw [tsum_eq_sum (s := Finset.range N) fun k hk =>
      ite_eq_right fun h => hk (Finset.mem_range.mpr h),
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)]
  simp

/-- By any time, a draw makes finitely many events. -/
theorem drawnEvents_Iic_lt_top (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u : Draw)
    (b : ℝ) : drawnEvents Λ u (Iic b) < ∞ := by
  obtain ⟨N, hN, -⟩ := exists_drawnEvents_Iic_eq hfin h0 u b
  rw [hN]
  exact ENNReal.natCast_lt_top N

/-- A draw makes no event by a time by which none is expected. -/
theorem drawnEvents_Iic_eq_zero (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u : Draw) {b : ℝ}
    (hb : Λ (Iic b) = 0) : drawnEvents Λ u (Iic b) = 0 := by
  rw [drawnEvents_Iic hfin h0]
  refine tsum_eq_zero_iff.mpr fun n => ite_eq_right fun h => ?_
  rw [drawnTime_le_iff hfin, hb, nonpos_iff_eq_zero, add_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact absurd u.2.1 (not_lt.mpr h.2)

/-! ### Certain events -/

/-- When a whole number `N` of events is expected by time `b`, the events that happen by then are
    the first `N`, whatever the draw. -/
theorem drawnTime_le_iff_lt (hfin : ∀ b, Λ (Iic b) < ∞) {b : ℝ} {N : ℕ} (hN : Λ (Iic b) = N)
    (u : Draw) (n : ℕ) : drawnTime Λ u n ≤ b ↔ n < N := by
  rw [drawnTime_le_iff hfin, hN]
  have hreal : (n : ℝ≥0∞) + ENNReal.ofReal u = ENNReal.ofReal (n + u) := by
    rw [ENNReal.ofReal_add n.cast_nonneg u.2.1.le, ENNReal.ofReal_natCast]
  rw [hreal, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff N.cast_nonneg]
  constructor
  · intro h
    have : (n : ℝ) < N := by linarith [u.2.1]
    exact_mod_cast this
  · intro h
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
    linarith [u.2.2]

/-- **Whole numbers of events are certain.** When the number of events expected by every time is a
    whole number, every draw makes exactly the events expected, when they are expected. -/
theorem drawnEvents_eq_self (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0)
    (hΛ : ∀ b, ∃ N : ℕ, Λ (Iic b) = N) (u : Draw) : drawnEvents Λ u = Λ := by
  refine ext_of_Iic_lt_top (drawnEvents_Iic_lt_top hfin h0 u) fun b => ?_
  obtain ⟨N, hN, hiff⟩ := exists_drawnEvents_Iic_eq hfin h0 u b
  obtain ⟨N', hN'⟩ := hΛ b
  have : N = N' := by
    refine eq_of_forall_lt_iff fun n => ?_
    rw [← hiff n, drawnTime_le_iff_lt hfin hN' u n]
  rw [hN, hN', this]

/-- **A mass of `1` is exactly one event**: when one event is expected at each time of `A` and none
    at any other time, every draw makes one event at each time of `A`. -/
theorem drawnEvents_sum_dirac {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a) (u : Draw) :
    drawnEvents (∑ a ∈ A, Measure.dirac a) u = ∑ a ∈ A, Measure.dirac a := by
  classical
  have hIic : ∀ b, (∑ a ∈ A, Measure.dirac a) (Iic b) = (A.filter (· ≤ b)).card := fun b => by
    rw [sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp
  refine drawnEvents_eq_self (fun b => ?_) ?_ (fun b => ⟨_, hIic b⟩) u
  · rw [hIic]
    exact ENNReal.natCast_lt_top _
  · rw [hIic, Finset.filter_eq_empty_iff.mpr fun a ha => not_le.mpr (hA a ha)]
    simp

/-- The same for a single event. -/
theorem drawnEvents_dirac {a : ℝ} (ha : 0 < a) (u : Draw) :
    drawnEvents (Measure.dirac a) u = Measure.dirac a := by
  simpa using drawnEvents_sum_dirac (A := {a}) (by simpa using ha) u

/-- A single certain event happens at its time, and there is no other. -/
theorem drawnTime_dirac (a : ℝ) (u : Draw) (n : ℕ) :
    drawnTime (Measure.dirac a) u n = if n = 0 then (a : EReal) else ⊤ := by
  have hfin : ∀ b, Measure.dirac a (Iic b) < ∞ := fun b => measure_lt_top _ _
  refine EReal.eq_of_forall_le_coe_iff fun b => ?_
  rcases le_or_gt a b with hab | hab
  · rw [drawnTime_le_iff_lt hfin (N := 1) (by
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr hab)]; simp)]
    split_ifs with hn <;> simp [hn, hab]
  · rw [drawnTime_le_iff_lt hfin (N := 0) (by
      rw [Measure.dirac_apply' _ measurableSet_Iic,
        indicator_of_notMem (notMem_Iic.mpr hab)]; simp)]
    split_ifs with hn <;> simp [hab]

/-- **Events already drawn are certain**: drawing again from the events of a draw changes
    nothing. -/
theorem drawnEvents_drawnEvents (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u u' : Draw) :
    drawnEvents (drawnEvents Λ u) u' = drawnEvents Λ u :=
  drawnEvents_eq_self (drawnEvents_Iic_lt_top hfin h0 u) (drawnEvents_Iic_eq_zero hfin h0 u h0)
    (fun b => (exists_drawnEvents_Iic_eq hfin h0 u b).imp fun _ h => h.1) u'

/-- The times are then the same, event by event. -/
theorem drawnTime_drawnEvents (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (u u' : Draw)
    (n : ℕ) : drawnTime (drawnEvents Λ u) u' n = drawnTime Λ u n := by
  refine EReal.eq_of_forall_le_coe_iff fun b => ?_
  obtain ⟨N, hN, hiff⟩ := exists_drawnEvents_Iic_eq hfin h0 u b
  rw [drawnTime_le_iff_lt (drawnEvents_Iic_lt_top hfin h0 u) hN u' n, hiff]

/-! ### The past only -/

/-- An event that has happened by time `b` depends only on what is expected up to `b`. -/
theorem drawnTime_eq_of_restrict_eq {Λ' : Measure ℝ} (hfin : ∀ b, Λ (Iic b) < ∞)
    (hfin' : ∀ b, Λ' (Iic b) < ∞) {b : ℝ} (h : Λ.restrict (Iic b) = Λ'.restrict (Iic b))
    {u : Draw} {n : ℕ} (hb : drawnTime Λ u n ≤ b) : drawnTime Λ' u n = drawnTime Λ u n :=
  eventTime_eq_of_restrict_eq hfin hfin' h hb

/-- Whether an event happens at a time up to `b` depends only on what is expected up to `b`. -/
theorem drawnTime_eq_coe_iff_of_restrict_eq {Λ' : Measure ℝ} (hfin : ∀ b, Λ (Iic b) < ∞)
    (hfin' : ∀ b, Λ' (Iic b) < ∞) {b : ℝ} (h : Λ.restrict (Iic b) = Λ'.restrict (Iic b))
    (u : Draw) (n : ℕ) {x : ℝ} (hx : x ≤ b) : drawnTime Λ u n = x ↔ drawnTime Λ' u n = x := by
  have hx' : (x : EReal) ≤ b := EReal.coe_le_coe_iff.mpr hx
  constructor
  · intro hn
    rw [drawnTime_eq_of_restrict_eq hfin hfin' h (hn.trans_le hx'), hn]
  · intro hn
    rw [drawnTime_eq_of_restrict_eq hfin' hfin h.symm (hn.trans_le hx'), hn]

/-- Whether an event happens at a time up to `b`, or later, depends only on what is expected up to
    `b`. -/
theorem coe_le_drawnTime_iff_of_restrict_eq {Λ' : Measure ℝ} (hfin : ∀ b, Λ (Iic b) < ∞)
    (hfin' : ∀ b, Λ' (Iic b) < ∞) {b : ℝ} (h : Λ.restrict (Iic b) = Λ'.restrict (Iic b))
    (u : Draw) (n : ℕ) {x : ℝ} (hx : x ≤ b) : x ≤ drawnTime Λ u n ↔ x ≤ drawnTime Λ' u n := by
  have hx' : (x : EReal) ≤ b := EReal.coe_le_coe_iff.mpr hx
  rw [← not_iff_not, not_le, not_le]
  constructor
  · intro hn
    rwa [drawnTime_eq_of_restrict_eq hfin hfin' h (hn.le.trans hx')]
  · intro hn
    rwa [drawnTime_eq_of_restrict_eq hfin' hfin h.symm (hn.le.trans hx')]

/-- The events up to time `b` depend only on what is expected up to `b`. -/
theorem drawnEvents_restrict_congr {Λ' : Measure ℝ} (hfin : ∀ b, Λ (Iic b) < ∞)
    (hfin' : ∀ b, Λ' (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) (h0' : Λ' (Iic 0) = 0) {b : ℝ}
    (h : Λ.restrict (Iic b) = Λ'.restrict (Iic b)) (u : Draw) :
    (drawnEvents Λ u).restrict (Iic b) = (drawnEvents Λ' u).restrict (Iic b) := by
  refine ext_of_Iic_lt_top (fun c => (Measure.restrict_apply_le _ _).trans_lt
    (drawnEvents_Iic_lt_top hfin h0 u c)) fun c => ?_
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Iic, drawnEvents_Iic hfin h0, drawnEvents_Iic hfin' h0']
  refine tsum_congr fun n => ?_
  have hsub : Iic (c ⊓ b) ⊆ Iic b := Iic_subset_Iic.mpr inf_le_right
  have hiff : drawnTime Λ u n ≤ (c ⊓ b : ℝ) ↔ drawnTime Λ' u n ≤ (c ⊓ b : ℝ) := by
    rw [drawnTime_le_iff hfin, drawnTime_le_iff hfin', ← Measure.restrict_eq_self Λ hsub, h,
      Measure.restrict_eq_self Λ' hsub]
  simp only [hiff]

/-! ### The mean -/

/-- **Over the draws, the mean of the events is what was expected**: the mean, over the draws, of a
    sum over the events of a draw is the integral over the expected events. For the number of
    events in a set of times, it says that the mean number of events there is the expected one. -/
theorem lintegral_drawnEvents (hfin : ∀ b, Λ (Iic b) < ∞) (h0 : Λ (Iic 0) = 0) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u : Draw, ∫⁻ x, F x ∂(drawnEvents Λ u) = ∫⁻ x, F x ∂Λ := by
  -- The time by which `v` events are expected, as a function of a real number `v`.
  obtain ⟨T, hT⟩ : ∃ T : ℝ → EReal, T = fun v => eventTime Λ (ENNReal.ofReal v) := ⟨_, rfl⟩
  have hTmono : Monotone T := by
    rw [hT]
    exact fun v v' h => eventTime_mono (ENNReal.ofReal_le_ofReal h)
  have hTle : ∀ (v b : ℝ), T v ≤ b ↔ ENNReal.ofReal v ≤ Λ (Iic b) := fun v b => by
    rw [hT]
    exact eventTime_le_iff hfin _ b
  have hTpos : ∀ v, 0 < v → 0 < T v := fun v hv => by
    rw [hT]
    exact eventTime_pos hfin h0 (ENNReal.ofReal_pos.mpr hv)
  obtain ⟨H, hH⟩ : ∃ H : (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞,
      H = fun F v => if T v = ⊤ then 0 else F (T v).toReal := ⟨_, rfl⟩
  have hHmeas : ∀ {F : ℝ → ℝ≥0∞}, Measurable F → Measurable (H F) := fun {F} hF => by
    rw [hH]
    exact Measurable.ite (hTmono.measurable (measurableSet_singleton ⊤)) measurable_const
      (hF.comp (measurable_ereal_toReal.comp hTmono.measurable))
  -- The events of a draw `u` are at the times of `u`, `u + 1`, `u + 2`, ...
  have hsum : ∀ {F : ℝ → ℝ≥0∞}, Measurable F →
      ∫⁻ u : Draw, ∫⁻ x, F x ∂(drawnEvents Λ u) = ∫⁻ v in Ioi 0, H F v := fun {F} hF => by
    have h1 : ∀ u : Draw, ∫⁻ x, F x ∂(drawnEvents Λ u) = ∑' n : ℕ, H F (n + u) := fun u => by
      rw [lintegral_drawnEvents_eq u hF]
      refine tsum_congr fun n => ?_
      rw [hH, hT]
      simp only [drawnTime, ENNReal.ofReal_add n.cast_nonneg u.2.1.le, ENNReal.ofReal_natCast]
      by_cases ht : eventTime Λ (n + ENNReal.ofReal u) = ⊤ <;> simp [ht]
    have hm : ∀ n : ℕ, Measurable fun u : ℝ => H F (n + u) := fun n =>
      (hHmeas hF).comp (measurable_const_add _)
    simp only [h1]
    rw [Draw.lintegral_eq fun u => ∑' n : ℕ, H F (n + u),
      lintegral_tsum fun n => (hm n).aemeasurable]
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) (n + 1) := by
      ext v
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro hv
        have hc : 0 < ⌈v⌉₊ := Nat.ceil_pos.mpr hv
        refine ⟨⌈v⌉₊ - 1, ?_, ?_⟩
        · have := Nat.ceil_lt_add_one hv.le
          rw [Nat.cast_sub hc]
          push_cast
          linarith
        · have := Nat.le_ceil v
          rw [Nat.cast_sub hc]
          push_cast
          linarith
      · rintro ⟨n, hn, -⟩
        exact lt_of_le_of_lt n.cast_nonneg hn
    rw [hunion, lintegral_iUnion (fun n => measurableSet_Ioc) ?_]
    · refine tsum_congr fun n => ?_
      have hpre : Ioc (0 : ℝ) 1 = (fun u => (n : ℝ) + u) ⁻¹' Ioc (n : ℝ) (n + 1) := by
        ext u
        simp [mem_Ioc]
      rw [hpre]
      exact (measurePreserving_add_left volume (n : ℝ)).setLIntegral_comp_preimage
        measurableSet_Ioc (hHmeas hF)
    · intro m n hmn
      refine disjoint_left.mpr fun v hm hn => hmn ?_
      have h1 : (m : ℝ) < n + 1 := hm.1.trans_le hn.2
      have h2 : (n : ℝ) < m + 1 := hn.1.trans_le hm.2
      have h1' : m < n + 1 := by exact_mod_cast h1
      have h2' : n < m + 1 := by exact_mod_cast h2
      omega
  -- The mean events make a measure, equal to `Λ` on every half-line.
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = Measure.map (fun v => (T v).toReal)
      (volume.restrict (Ioi 0 ∩ {v | T v ≠ ⊤})) := ⟨_, rfl⟩
  have hTr : Measurable fun v => (T v).toReal := measurable_ereal_toReal.comp hTmono.measurable
  have htop : MeasurableSet {v | T v ≠ ⊤} :=
    (hTmono.measurable (measurableSet_singleton ⊤)).compl
  have hνF : ∀ {F : ℝ → ℝ≥0∞}, Measurable F → ∫⁻ v in Ioi 0, H F v = ∫⁻ x, F x ∂ν :=
    fun {F} hF => by
      rw [hν, lintegral_map hF hTr, ← lintegral_indicator (measurableSet_Ioi.inter htop),
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v => ?_
      rw [hH]
      by_cases hv : v ∈ Ioi (0 : ℝ) <;> by_cases ht : T v = ⊤ <;> simp [hv, ht]
  have hνIic : ∀ b, ν (Iic b) = Λ (Iic b) := fun b => by
    rw [hν, Measure.map_apply hTr measurableSet_Iic,
      Measure.restrict_apply (hTr measurableSet_Iic)]
    have hset : (fun v => (T v).toReal) ⁻¹' Iic b ∩ (Ioi 0 ∩ {v | T v ≠ ⊤}) =
        Ioc 0 (Λ (Iic b)).toReal := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_ofPred_eq, mem_Ioc]
      have key : 0 < v → ((T v).toReal ≤ b ∧ T v ≠ ⊤ ↔ v ≤ (Λ (Iic b)).toReal) := fun hv => by
        rw [← ENNReal.ofReal_le_iff_le_toReal (hfin b).ne, ← hTle]
        constructor
        · rintro ⟨h, ht⟩
          rw [← EReal.coe_toReal ht (EReal.bot_lt_zero.trans (hTpos v hv)).ne']
          exact EReal.coe_le_coe_iff.mpr h
        · intro h
          have ht : T v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top b) h
          refine ⟨?_, ht⟩
          rw [← EReal.coe_toReal ht (EReal.bot_lt_zero.trans (hTpos v hv)).ne'] at h
          exact EReal.coe_le_coe_iff.mp h
      constructor
      · rintro ⟨h, hv, ht⟩
        exact ⟨hv, (key hv).mp ⟨h, ht⟩⟩
      · rintro ⟨hv, h⟩
        exact ⟨((key hv).mpr h).1, hv, ((key hv).mpr h).2⟩
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal (hfin b).ne]
  have hνΛ : ν = Λ :=
    ext_of_Iic_lt_top (fun b => (hνIic b).trans_lt (hfin b)) hνIic
  rw [hsum hF, hνF hF, hνΛ]

end Events
