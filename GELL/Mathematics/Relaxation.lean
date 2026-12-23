module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# Relaxation

The solution of the linear equation `dR/dt = a(t) - μ(t) R`: a level `R` that gains `a` and loses
the fraction `μ` of itself per unit of time. The gains and the loss rates may jump, as when
individuals are born and die; they only have to be integrable. The solution is
`R(t) = e^{-M(t)} (R₀ + ∫ a e^{M})` with `M(t) = ∫ μ` from the initial time (`relaxation`). It
is the one solution of the equation in integral form (`relaxation_eq`, `eq_relaxation`), stays
nonnegative when the gains are (`relaxation_nonneg`), never exceeds the largest ratio of gains to
loss rate that it starts below (`relaxation_le`), and depends on the past of the gains and loss
rates only (`relaxation_congr`).

The difference between two levels relaxes too (`abs_relaxation_sub_le_relaxation`). The initial
difference fades at the loss rate, and a change of at most `c` in the gains, or in what is lost at a
given level, changes the level by at most `c` divided by the slowest loss rate
(`abs_relaxation_sub_le`), or by at most `c` when the change is at most `c` times the loss rate
(`abs_relaxation_sub_le_of_mul_loss`).

For equations that are not linear, a level whose rate of change is never negative while the level
is at most `0` stays nonnegative (`nonneg_of_eq_add_integral`).
-/

open MeasureTheory Set intervalIntegral

variable (a μ : ℝ → ℝ) (t₀ R₀ : ℝ)

/-- The level at time `t` of a quantity with level `R₀` at time `t₀` that gains `a` and loses the
    fraction `μ` of itself per unit of time. -/
noncomputable def relaxation (t : ℝ) : ℝ :=
  Real.exp (-∫ u in t₀..t, μ u) * (R₀ + ∫ u in t₀..t, a u * Real.exp (∫ v in t₀..u, μ v))

/-- The level at the initial time. -/
@[simp] theorem relaxation_self : relaxation a μ t₀ R₀ t₀ = R₀ := by
  simp [relaxation]

variable {a μ t₀ R₀}

/-- The level at a time depends only on the gains and the loss rates up to that time. -/
theorem relaxation_congr {a' μ' : ℝ → ℝ} {t : ℝ} (ht : t₀ ≤ t)
    (ha : ∀ u, t₀ ≤ u → u ≤ t → a u = a' u) (hμ : ∀ u, t₀ ≤ u → u ≤ t → μ u = μ' u) :
    relaxation a μ t₀ R₀ t = relaxation a' μ' t₀ R₀ t := by
  have hM : ∀ u, t₀ ≤ u → u ≤ t → ∫ v in t₀..u, μ v = ∫ v in t₀..u, μ' v := fun u h₁ h₂ =>
    integral_congr fun v hv => by
      rw [uIcc_of_le h₁] at hv
      exact hμ v hv.1 (hv.2.trans h₂)
  rw [relaxation, relaxation, hM t ht le_rfl]
  refine congrArg (fun x => _ * (R₀ + x)) (integral_congr fun u hu => ?_)
  rw [uIcc_of_le ht] at hu
  rw [ha u hu.1 hu.2, hM u hu.1 hu.2]

/-- A level that starts nonnegative and only gains, apart from its proportional losses, stays
    nonnegative. -/
theorem relaxation_nonneg {t : ℝ} (ht : t₀ ≤ t) (ha : ∀ u, t₀ ≤ u → u ≤ t → 0 ≤ a u)
    (hR₀ : 0 ≤ R₀) : 0 ≤ relaxation a μ t₀ R₀ t :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg hR₀ (integral_nonneg ht fun u hu =>
    mul_nonneg (ha u hu.1 hu.2) (Real.exp_pos _).le))

private theorem absolutelyContinuous_exp_integral {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume t₀ t) :
    AbsolutelyContinuousOnInterval (fun u => Real.exp (∫ v in t₀..u, f v)) t₀ t := by
  have hF : AbsolutelyContinuousOnInterval (fun u => ∫ v in t₀..u, f v) t₀ t :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  -- The exponential is Lipschitz on the bounded range of the integral.
  obtain ⟨C, hC⟩ := hF.exists_bound
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp C)) Real.exp (Icc (-C) C) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos C).le, Real.dist_eq, Real.dist_eq]
    refine (convex_Icc (-C) C).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
      (fun x _ => Real.differentiableAt_exp) (fun x hx => ?_) hy hx
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.mpr hx.2
  exact hlip.comp_absolutelyContinuousOnInterval (fun u hu => abs_le.mp (hC u hu)) hF

/-- What accumulates from an initial level at an integrable rate is absolutely continuous. -/
private theorem absolutelyContinuous_const_add_integral {f : ℝ → ℝ} {t : ℝ} (R₀ : ℝ)
    (hf : IntervalIntegrable f volume t₀ t) :
    AbsolutelyContinuousOnInterval (fun u => R₀ + ∫ v in t₀..u, f v) t₀ t := by
  refine AbsolutelyContinuousOnInterval.add (f := fun _ => R₀) ?_
    (hf.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  exact (LipschitzWith.const R₀).lipschitzOnWith.absolutelyContinuousOnInterval

/-- With integrable gains and loss rates, the level is absolutely continuous. -/
theorem absolutelyContinuous_relaxation {t : ℝ} (ha : IntervalIntegrable a volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) :
    AbsolutelyContinuousOnInterval (relaxation a μ t₀ R₀) t₀ t := by
  have hE' : AbsolutelyContinuousOnInterval (fun u => Real.exp (-∫ v in t₀..u, μ v)) t₀ t := by
    have h := absolutelyContinuous_exp_integral hμ.neg
    simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using h
  exact hE'.mul (absolutelyContinuous_const_add_integral R₀
    (ha.mul_continuousOn (absolutelyContinuous_exp_integral hμ).continuousOn))

/-- **The equation holds.** With integrable gains and loss rates, the level changes by its gains
    less its losses. -/
theorem relaxation_eq {t : ℝ} (ha : IntervalIntegrable a volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) :
    IntervalIntegrable (fun u => a u - μ u * relaxation a μ t₀ R₀ u) volume t₀ t ∧
      relaxation a μ t₀ R₀ t = R₀ + ∫ u in t₀..t, (a u - μ u * relaxation a μ t₀ R₀ u) := by
  have hgain : IntervalIntegrable (fun u => a u * Real.exp (∫ v in t₀..u, μ v)) volume t₀ t :=
    ha.mul_continuousOn (absolutelyContinuous_exp_integral hμ).continuousOn
  have hR := absolutelyContinuous_relaxation (R₀ := R₀) ha hμ
  -- Almost everywhere, the derivative is the gain less the loss.
  have hderiv : ∀ᵐ u, u ∈ uIoc t₀ t →
      deriv (relaxation a μ t₀ R₀) u = a u - μ u * relaxation a μ t₀ R₀ u := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hμ,
      IntervalIntegrable.ae_hasDerivAt_integral hgain] with u h₁ h₂ hu
    have hu' := uIoc_subset_uIcc hu
    have d₁ : HasDerivAt (fun u => Real.exp (-∫ v in t₀..u, μ v))
        (Real.exp (-∫ v in t₀..u, μ v) * -μ u) u := (h₁ hu' t₀ (by simp)).neg.exp
    have d₂ : HasDerivAt (fun u => R₀ + ∫ v in t₀..u, a v * Real.exp (∫ w in t₀..v, μ w))
        (a u * Real.exp (∫ w in t₀..u, μ w)) u := (h₂ hu' t₀ (by simp)).const_add R₀
    have hd := (d₁.mul d₂).deriv
    change deriv (relaxation a μ t₀ R₀) u = _ at hd
    rw [hd, relaxation]
    have hee : Real.exp (-∫ v in t₀..u, μ v) * Real.exp (∫ w in t₀..u, μ w) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination a u * hee
  have hcongr : (fun u => deriv (relaxation a μ t₀ R₀) u) =ᵐ[volume.restrict (uIoc t₀ t)]
      fun u => a u - μ u * relaxation a μ t₀ R₀ u :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hderiv
  refine ⟨hR.intervalIntegrable_deriv.congr_ae hcongr, ?_⟩
  rw [← integral_congr_ae hderiv, hR.integral_deriv_eq_sub, relaxation_self]
  ring

/-- Following the level from a later time, starting at the level reached by then, gives the same
    levels. -/
theorem relaxation_relaxation {s t : ℝ} (ha : IntervalIntegrable a volume t₀ s)
    (ha' : IntervalIntegrable a volume s t) (hμ : IntervalIntegrable μ volume t₀ s)
    (hμ' : IntervalIntegrable μ volume s t) :
    relaxation a μ s (relaxation a μ t₀ R₀ s) t = relaxation a μ t₀ R₀ t := by
  have hM : ∀ u ∈ uIcc s t, ∫ v in t₀..u, μ v = (∫ v in t₀..s, μ v) + ∫ v in s..u, μ v :=
    fun u hu => (integral_add_adjacent_intervals hμ
      (hμ'.mono_set (uIcc_subset_uIcc_left hu))).symm
  have hgain : IntervalIntegrable (fun u => a u * Real.exp (∫ v in t₀..u, μ v)) volume t₀ s :=
    ha.mul_continuousOn (absolutelyContinuous_exp_integral hμ).continuousOn
  have hgain' : IntervalIntegrable (fun u => a u * Real.exp (∫ v in t₀..u, μ v)) volume s t := by
    refine ha'.mul_continuousOn (ContinuousOn.congr (f := fun u =>
      Real.exp (∫ v in t₀..s, μ v) * Real.exp (∫ v in s..u, μ v))
      (continuousOn_const.mul (absolutelyContinuous_exp_integral hμ').continuousOn) fun u hu => ?_)
    simp only [hM u hu, Real.exp_add]
  have hI : ∫ u in s..t, a u * Real.exp (∫ v in t₀..u, μ v) =
      Real.exp (∫ v in t₀..s, μ v) * ∫ u in s..t, a u * Real.exp (∫ v in s..u, μ v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun u hu => ?_
    simp only [hM u hu, Real.exp_add]
    ring
  have hee : Real.exp (-∫ v in t₀..s, μ v) * Real.exp (∫ v in t₀..s, μ v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [relaxation]
  rw [← integral_add_adjacent_intervals hgain hgain', hI, hM t right_mem_uIcc, neg_add,
    Real.exp_add]
  linear_combination (-Real.exp (-∫ v in s..t, μ v) *
    ∫ u in s..t, a u * Real.exp (∫ v in s..u, μ v)) * hee

/-- **The solution is unique.** A level that starts at `R₀` and changes by its gains less its losses
    is the relaxation from `R₀`. -/
theorem eq_relaxation {f : ℝ → ℝ} {t : ℝ} (hμ : IntervalIntegrable μ volume t₀ t)
    (hf : IntervalIntegrable (fun u => a u - μ u * f u) volume t₀ t)
    (h : ∀ u ∈ uIcc t₀ t, f u = R₀ + ∫ v in t₀..u, (a v - μ v * f v)) :
    f t = relaxation a μ t₀ R₀ t := by
  -- Undoing the losses leaves the gains.
  have hP := (absolutelyContinuous_const_add_integral R₀ hf).mul
    (absolutelyContinuous_exp_integral hμ)
  have hderiv : ∀ᵐ u, u ∈ uIoc t₀ t →
      deriv ((fun u => R₀ + ∫ v in t₀..u, (a v - μ v * f v)) *
        fun u => Real.exp (∫ v in t₀..u, μ v)) u = a u * Real.exp (∫ v in t₀..u, μ v) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf,
      IntervalIntegrable.ae_hasDerivAt_integral hμ] with u h₁ h₂ hu
    have hu' := uIoc_subset_uIcc hu
    have d₁ : HasDerivAt (fun u => R₀ + ∫ v in t₀..u, (a v - μ v * f v)) (a u - μ u * f u) u :=
      (h₁ hu' t₀ (by simp)).const_add R₀
    have d₂ : HasDerivAt (fun u => Real.exp (∫ v in t₀..u, μ v))
        (Real.exp (∫ v in t₀..u, μ v) * μ u) u := (h₂ hu' t₀ (by simp)).exp
    rw [(d₁.mul d₂).deriv, ← h u hu']
    ring
  have hint := (integral_congr_ae hderiv).symm.trans hP.integral_deriv_eq_sub
  simp only [Pi.mul_apply, intervalIntegral.integral_same, add_zero, Real.exp_zero, mul_one,
    ← h t right_mem_uIcc] at hint
  have hee : Real.exp (-∫ v in t₀..t, μ v) * Real.exp (∫ v in t₀..t, μ v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [relaxation, hint]
  linear_combination (-f t) * hee

/-- Changing the loss rate is changing the gains: what a level with the loss rate `μ'` loses less
    than at the rate `μ` counts as a gain. -/
theorem relaxation_eq_of_loss {μ' : ℝ → ℝ} {t : ℝ} (ha : IntervalIntegrable a volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (hμ' : IntervalIntegrable μ' volume t₀ t) :
    IntervalIntegrable (fun u => a u + (μ u - μ' u) * relaxation a μ' t₀ R₀ u) volume t₀ t ∧
      relaxation a μ' t₀ R₀ t =
        relaxation (fun u => a u + (μ u - μ' u) * relaxation a μ' t₀ R₀ u) μ t₀ R₀ t := by
  have hint : IntervalIntegrable (fun u => a u + (μ u - μ' u) * relaxation a μ' t₀ R₀ u)
      volume t₀ t :=
    ha.add ((hμ.sub hμ').mul_continuousOn (absolutelyContinuous_relaxation ha hμ').continuousOn)
  have hrate : (fun u => a u + (μ u - μ' u) * relaxation a μ' t₀ R₀ u -
      μ u * relaxation a μ' t₀ R₀ u) = fun u => a u - μ' u * relaxation a μ' t₀ R₀ u := by
    funext u
    ring
  refine ⟨hint, eq_relaxation hμ ?_ fun u hu => ?_⟩
  · rw [hrate]
    exact (relaxation_eq ha hμ').1
  · rw [hrate]
    exact (relaxation_eq (ha.mono_set (uIcc_subset_uIcc_left hu))
      (hμ'.mono_set (uIcc_subset_uIcc_left hu))).2

/-- The difference between two levels with the same loss rate relaxes too: it gains the difference
    between their gains. -/
theorem relaxation_sub {a' : ℝ → ℝ} {R₀' t : ℝ} (ha : IntervalIntegrable a volume t₀ t)
    (ha' : IntervalIntegrable a' volume t₀ t) (hμ : IntervalIntegrable μ volume t₀ t) :
    relaxation a μ t₀ R₀ t - relaxation a' μ t₀ R₀' t =
      relaxation (fun u => a u - a' u) μ t₀ (R₀ - R₀') t := by
  have hE := (absolutelyContinuous_exp_integral hμ).continuousOn
  simp only [relaxation, sub_mul]
  rw [intervalIntegral.integral_sub (ha.mul_continuousOn hE) (ha'.mul_continuousOn hE)]
  ring

/-- A level that starts higher and gains more stays higher. -/
theorem relaxation_mono {a' : ℝ → ℝ} {R₀' t : ℝ} (ht : t₀ ≤ t)
    (ha : IntervalIntegrable a volume t₀ t) (ha' : IntervalIntegrable a' volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (haa' : ∀ u, t₀ < u → u ≤ t → a u ≤ a' u)
    (hR : R₀ ≤ R₀') : relaxation a μ t₀ R₀ t ≤ relaxation a' μ t₀ R₀' t := by
  have hE := (absolutelyContinuous_exp_integral hμ).continuousOn
  refine mul_le_mul_of_nonneg_left (add_le_add hR ?_) (Real.exp_pos _).le
  exact integral_mono_on_of_le_Ioo ht (ha.mul_continuousOn hE) (ha'.mul_continuousOn hE)
    fun u hu => mul_le_mul_of_nonneg_right (haa' u hu.1 hu.2.le) (Real.exp_pos _).le

/-- A nonnegative level that loses more is lower. -/
theorem relaxation_anti {μ' : ℝ → ℝ} {t : ℝ} (ht : t₀ ≤ t) (ha : IntervalIntegrable a volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (hμ' : IntervalIntegrable μ' volume t₀ t)
    (ha₀ : ∀ u, t₀ ≤ u → u ≤ t → 0 ≤ a u) (hR₀ : 0 ≤ R₀)
    (hμμ' : ∀ u, t₀ < u → u ≤ t → μ' u ≤ μ u) :
    relaxation a μ t₀ R₀ t ≤ relaxation a μ' t₀ R₀ t := by
  obtain ⟨hint, heq⟩ := relaxation_eq_of_loss (R₀ := R₀) ha hμ hμ'
  rw [heq]
  refine relaxation_mono ht ha hint hμ (fun u h₁ h₂ => ?_) le_rfl
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hμμ' u h₁ h₂))
    (relaxation_nonneg h₁.le (fun v h₃ h₄ => ha₀ v h₃ (h₄.trans h₂)) hR₀))

/-- When the gains are `c` times the loss rate, the level approaches `c`: its distance to `c` fades
    at the loss rate. -/
theorem relaxation_const_mul_loss {t : ℝ} (c : ℝ) (hμ : IntervalIntegrable μ volume t₀ t) :
    relaxation (fun u => c * μ u) μ t₀ R₀ t = c + (R₀ - c) * Real.exp (-∫ u in t₀..t, μ u) := by
  have hderiv : ∀ᵐ u, u ∈ uIoc t₀ t → deriv (fun u => Real.exp (∫ v in t₀..u, μ v)) u =
      Real.exp (∫ v in t₀..u, μ v) * μ u := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hμ] with u h hu
    exact (h (uIoc_subset_uIcc hu) t₀ (by simp)).exp.deriv
  have hint := (integral_congr_ae hderiv).symm.trans
    (absolutelyContinuous_exp_integral hμ).integral_deriv_eq_sub
  simp only [intervalIntegral.integral_same, Real.exp_zero] at hint
  have hI : ∫ u in t₀..t, c * μ u * Real.exp (∫ v in t₀..u, μ v) =
      c * (Real.exp (∫ v in t₀..t, μ v) - 1) := by
    rw [← hint, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun u _ => by ring
  have hee : Real.exp (-∫ v in t₀..t, μ v) * Real.exp (∫ v in t₀..t, μ v) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [relaxation, hI]
  linear_combination c * hee

/-- A level that starts at most `B`, and whose gains are at most `B` times its loss rate, stays at
    most `B`. -/
theorem relaxation_le {t B : ℝ} (ht : t₀ ≤ t) (ha : IntervalIntegrable a volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (haB : ∀ u, t₀ < u → u ≤ t → a u ≤ B * μ u)
    (hR₀ : R₀ ≤ B) : relaxation a μ t₀ R₀ t ≤ B := by
  have h := relaxation_mono ht ha (hμ.const_mul B) hμ haB hR₀
  rwa [relaxation_const_mul_loss B hμ, sub_self, zero_mul, add_zero] at h

/-- **What changes the level.** When the rates of change of two levels at the second level, gains
    less losses, never differ by more than `b`, the difference between the levels is at most a
    level that starts at `|R₀ - R₀'|`, gains `b` and has the first loss rate. -/
theorem abs_relaxation_sub_le_relaxation {a' μ' b : ℝ → ℝ} {R₀' t : ℝ} (ht : t₀ ≤ t)
    (ha : IntervalIntegrable a volume t₀ t) (ha' : IntervalIntegrable a' volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (hμ' : IntervalIntegrable μ' volume t₀ t)
    (hb : IntervalIntegrable b volume t₀ t)
    (h : ∀ u, t₀ < u → u ≤ t →
      |a u - a' u - (μ u - μ' u) * relaxation a' μ' t₀ R₀' u| ≤ b u) :
    |relaxation a μ t₀ R₀ t - relaxation a' μ' t₀ R₀' t| ≤
      relaxation b μ t₀ |R₀ - R₀'| t := by
  obtain ⟨hint, heq⟩ := relaxation_eq_of_loss (R₀ := R₀') ha' hμ hμ'
  rw [heq, relaxation_sub ha hint hμ, abs_le]
  have hneg : -relaxation b μ t₀ |R₀ - R₀'| t =
      relaxation (fun u => -b u) μ t₀ (-|R₀ - R₀'|) t := by
    simp only [relaxation, neg_mul, intervalIntegral.integral_neg]
    ring
  rw [hneg]
  constructor
  · refine relaxation_mono ht hb.neg (ha.sub hint) hμ (fun u h₁ h₂ => ?_) (neg_abs_le _)
    rw [← sub_sub]
    exact (abs_le.mp (h u h₁ h₂)).1
  · refine relaxation_mono ht (ha.sub hint) hb hμ (fun u h₁ h₂ => ?_) (le_abs_self _)
    rw [← sub_sub]
    exact (abs_le.mp (h u h₁ h₂)).2

/-- Take two levels that differ by `|R₀ - R₀'|` at the initial time, the first of which loses at
    least the fraction `l > 0` of itself per unit of time. When their rates of change at the second
    level never differ by more than `c`, the levels differ after a time `t - t₀` by at most
    `e^{-l (t - t₀)} |R₀ - R₀'| + (c / l) (1 - e^{-l (t - t₀)})`: the initial difference fades, and
    the difference in rates accumulates over a time `1 / l`. -/
theorem abs_relaxation_sub_le {a' μ' : ℝ → ℝ} {R₀' t l c : ℝ} (ht : t₀ ≤ t) (hl : 0 < l)
    (ha : IntervalIntegrable a volume t₀ t) (ha' : IntervalIntegrable a' volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (hμ' : IntervalIntegrable μ' volume t₀ t)
    (hlμ : ∀ u, t₀ < u → u ≤ t → l ≤ μ u)
    (hc : ∀ u, t₀ < u → u ≤ t →
      |a u - a' u - (μ u - μ' u) * relaxation a' μ' t₀ R₀' u| ≤ c) :
    |relaxation a μ t₀ R₀ t - relaxation a' μ' t₀ R₀' t| ≤
      Real.exp (-l * (t - t₀)) * |R₀ - R₀'| + c / l * (1 - Real.exp (-l * (t - t₀))) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc t ht' le_rfl)
  refine (abs_relaxation_sub_le_relaxation ht ha ha' hμ hμ' intervalIntegrable_const hc).trans
    ((relaxation_anti ht intervalIntegrable_const hμ (intervalIntegrable_const (c := l))
      (fun _ _ _ => hc0) (abs_nonneg _) hlμ).trans (le_of_eq ?_))
  have h := relaxation_const_mul_loss (R₀ := |R₀ - R₀'|) (c / l)
    (intervalIntegrable_const (μ := volume) (a := t₀) (b := t) (c := l))
  rw [div_mul_cancel₀ c hl.ne'] at h
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  ring_nf

/-- The same bound, relative to the loss rate. When the rates of change of two levels at the second
    level never differ by more than `c` times the first loss rate, and the levels start at a
    distance of at most `c'`, their distance goes from `c'` to `c` at the loss rate. -/
theorem abs_relaxation_sub_le_of_mul_loss {a' μ' : ℝ → ℝ} {R₀' t c c' : ℝ} (ht : t₀ ≤ t)
    (ha : IntervalIntegrable a volume t₀ t) (ha' : IntervalIntegrable a' volume t₀ t)
    (hμ : IntervalIntegrable μ volume t₀ t) (hμ' : IntervalIntegrable μ' volume t₀ t)
    (h₀ : |R₀ - R₀'| ≤ c')
    (hc : ∀ u, t₀ < u → u ≤ t →
      |a u - a' u - (μ u - μ' u) * relaxation a' μ' t₀ R₀' u| ≤ c * μ u) :
    |relaxation a μ t₀ R₀ t - relaxation a' μ' t₀ R₀' t| ≤
      c + (c' - c) * Real.exp (-∫ u in t₀..t, μ u) := by
  refine (abs_relaxation_sub_le_relaxation ht ha ha' hμ hμ' (hμ.const_mul c) hc).trans ?_
  rw [relaxation_const_mul_loss c hμ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right h₀ c) (Real.exp_pos _).le)

/-- **A level that nothing takes from when it is empty stays nonnegative.** A level that starts
    nonnegative, and whose rate of change is never negative while it is at most `0`, stays
    nonnegative. -/
theorem nonneg_of_eq_add_integral {f g : ℝ → ℝ} {t₀ : ℝ}
    (hfg : ∀ t, t₀ ≤ t → IntervalIntegrable g volume t₀ t ∧ f t = f t₀ + ∫ u in t₀..t, g u)
    (hg : ∀ t, t₀ ≤ t → f t ≤ 0 → 0 ≤ g t) (h₀ : 0 ≤ f t₀) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ f t := by
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn f (Icc t₀ t) := by
    have hI : ContinuousOn (fun u => f t₀ + ∫ v in t₀..u, g v) (Icc t₀ t) := by
      rw [← uIcc_of_le ht]
      exact ((hfg t ht).1.absolutelyContinuousOnInterval_intervalIntegral
        (by simp)).continuousOn.const_add _
    exact hI.congr fun u hu => (hfg u hu.1).2
  -- The last time at which the level is not negative.
  set A := Icc t₀ t ∩ f ⁻¹' Ici 0 with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hne : A.Nonempty := ⟨t₀, left_mem_Icc.mpr ht, h₀⟩
  obtain ⟨hs, hfs⟩ := hAc.sSup_mem hne
  set s := sSup A with hsdef
  have hafter : ∀ u ∈ Ioc s t, f u < 0 := fun u hu => by
    by_contra hc
    exact absurd (le_csSup hAc.bddAbove ⟨⟨hs.1.trans hu.1.le, hu.2⟩, not_lt.mp hc⟩)
      (not_le.mpr hu.1)
  have hst := (hfg t ht).2
  have hss := (hfg s hs.1).2
  have hsplit := integral_add_adjacent_intervals (hfg s hs.1).1
    ((hfg t ht).1.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht]; exact hs)))
  have hpos : 0 ≤ ∫ u in s..t, g u := by
    rw [integral_of_le hs.2]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
      hg u (hs.1.trans hu.1.le) (hafter u hu).le
  have hfs' : 0 ≤ f s := hfs
  linarith
