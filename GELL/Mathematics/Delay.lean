module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Real

@[expose] public section

/-!
# Trajectories that respond with a delay

Results about maps from trajectories to trajectories, with no biology in them. `GELL.Ecology` uses
them for development in time: the state of an ecosystem at each time is what development makes of
its past.

**Well-posedness.** A map `Φ` responds with delay `δ` when its output at time `t` depends only on
its input up to `t - δ` (`Trajectory.RespondsWithDelay`). With a positive delay, the past
determines the trajectory: two trajectories that `Φ` reproduces and that agree up to some time
agree forever (`Trajectory.eq_of_respondsWithDelay`), and every history that `Φ` reproduces up to a
time extends to a trajectory that it reproduces at all times
(`Trajectory.exists_eq_of_respondsWithDelay`). As an initial-value problem: any history at all, up
to a time `t₀`, has exactly one continuation that `Φ` produces after `t₀`
(`Trajectory.existsUnique_of_respondsWithDelay`).

**Resilience.** `Φ` has sensitivities `a i j` and memory from `τ` to `δ` when the state of
component `i` at time `t` differs, between two trajectories, by at most `∑ j, a i j * c j` whenever
every component `j` differs by at most `c j` from `τ` to `δ` before
(`Trajectory.HasSensitivity`; `Trajectory.HasSensitivityOn` when the sensitivities and the
components that count change with time, among pairs of trajectories related by a relation). A
perturbation is a change of the history that comes from outside: two histories up to a time `t₀`,
each continued by `Φ` after `t₀`. When the sensitivities contract a vector of nonnegative weights
`v` at rate `r ≤ 1` (`∑ j, a i j * v j ≤ r * v i`), the perturbation never grows and shrinks by `r`
over each memory span `τ`, as long as they do (`Trajectory.dist_le_of_hasSensitivityOn`). When
`r < 1`, it is forgotten (`Trajectory.eventually_dist_le_of_hasSensitivityOn`,
`Trajectory.tendsto_dist_of_le_pow`). Only the components that matter at each time are followed,
such as the individuals alive. Conversely, a linear response whose sensitivities have an
eigenvector with eigenvalue `r ≥ 1`, or `r ≤ -1`, reproduces perturbations that never fade
(`Trajectory.le_dist_linearResponse`, `Trajectory.le_dist_linearResponse_of_one_le_abs`).
-/

open Filter Topology

namespace Trajectory

/-! ## Responding with a delay -/

section Time

variable {X : Type*}

/-- Development on trajectories responds with delay `δ` when its output at time `t` depends only
    on its input up to time `t - δ`. Here `X` is the state of a whole population, so the traits
    of each individual can respond to those of the others. -/
def RespondsWithDelay (Φ : (ℝ → X) → ℝ → X) (δ : ℝ) : Prop :=
  ∀ x y t, (∀ s ≤ t - δ, x s = y s) → Φ x t = Φ y t

/-- Development on trajectories is causal when its output at time `t` depends only on its input up
    to time `t`. -/
def IsCausal (Φ : (ℝ → X) → ℝ → X) : Prop :=
  ∀ x y t, (∀ s ≤ t, x s = y s) → Φ x t = Φ y t

/-- Responding with a delay is causal. -/
theorem RespondsWithDelay.isCausal {Φ : (ℝ → X) → ℝ → X} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : RespondsWithDelay Φ δ) : IsCausal Φ :=
  fun x y t hxy => h x y t fun s hs => hxy s (by linarith)

/-- With a positive delay, the past determines the trajectory: two trajectories that development
    reproduces and that agree up to time `t₀` agree at every time. -/
theorem eq_of_respondsWithDelay {Φ : (ℝ → X) → ℝ → X} {δ : ℝ} (hδ : 0 < δ)
    (hΦ : RespondsWithDelay Φ δ) {x y : ℝ → X} (hx : Φ x = x) (hy : Φ y = y) {t₀ : ℝ}
    (h₀ : ∀ s ≤ t₀, x s = y s) : x = y := by
  have key : ∀ n : ℕ, ∀ s ≤ t₀ + n * δ, x s = y s := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      intro s hs
      push_cast at hs
      calc x s = Φ x s := (congrFun hx s).symm
        _ = Φ y s := hΦ x y s fun u hu => ih u (by linarith)
        _ = y s := congrFun hy s
  funext t
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - t₀) / δ)
  exact key n t (by have := (div_le_iff₀ hδ).mp hn; linarith)

/-- With a positive delay, every history that development reproduces up to time `t₀` extends to a
    trajectory that development reproduces at every time: the method of steps, iterating
    development and keeping, at each time, an iterate that has settled there. With
    `eq_of_respondsWithDelay`, the trajectory exists and is unique. -/
theorem exists_eq_of_respondsWithDelay {Φ : (ℝ → X) → ℝ → X} {δ : ℝ} (hδ : 0 < δ)
    (hΦ : RespondsWithDelay Φ δ) {φ : ℝ → X} {t₀ : ℝ} (hφ : ∀ s ≤ t₀, Φ φ s = φ s) :
    ∃ x, Φ x = x ∧ ∀ s ≤ t₀, x s = φ s := by
  -- Each iterate settles one more step of length `δ`.
  have step : ∀ n : ℕ, ∀ s ≤ t₀ + n * δ, Φ^[n + 1] φ s = Φ^[n] φ s := by
    intro n
    induction n with
    | zero => simpa using hφ
    | succ n ih =>
      intro s hs
      push_cast at hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Φ n]
      exact hΦ _ _ s fun u hu => by
        have := ih u (by linarith)
        rwa [Function.iterate_succ_apply'] at this
  have settled : ∀ n m : ℕ, n ≤ m → ∀ s ≤ t₀ + n * δ, Φ^[m] φ s = Φ^[n] φ s := by
    intro n m hnm s hs
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      rw [step m s (by
        have : (n : ℝ) * δ ≤ m * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hδ.le
        linarith), ih]
  -- The number of steps after which time `s` has settled.
  set N : ℝ → ℕ := fun s => ⌈(s - t₀) / δ⌉₊ with hN
  have hNs : ∀ s, s ≤ t₀ + N s * δ := fun s => by
    have := (div_le_iff₀ hδ).mp (Nat.le_ceil ((s - t₀) / δ))
    linarith
  set x : ℝ → X := fun s => Φ^[N s] φ s with hx
  have agree : ∀ n : ℕ, ∀ s ≤ t₀ + n * δ, x s = Φ^[n] φ s := fun n s hs => by
    show Φ^[N s] φ s = Φ^[n] φ s
    rw [← settled (N s) (max (N s) n) (le_max_left _ _) s (hNs s),
      settled n (max (N s) n) (le_max_right _ _) s hs]
  refine ⟨x, funext fun t => ?_, fun s hs => by simpa using agree 0 s (by simpa using hs)⟩
  calc Φ x t = Φ (Φ^[N t] φ) t := hΦ _ _ t fun u hu => agree (N t) u (by linarith [hNs t])
    _ = Φ^[N t + 1] φ t := (Function.iterate_succ_apply' Φ (N t) φ).symm ▸ rfl
    _ = Φ^[N t] φ t := step (N t) t (hNs t)
    _ = x t := rfl

/-- **Induction by steps.** A property that holds during the delay before `t₀`, and that holds at
    each time after `t₀`, up to `T`, when it held one delay before, holds up to `T`. -/
theorem forall_of_delay_step {P : ℝ → Prop} {δ t₀ T : ℝ} (hδ : 0 < δ)
    (h₀ : ∀ t, t₀ - δ < t → t ≤ t₀ → P t)
    (hstep : ∀ t, t₀ < t → t ≤ T → P (t - δ) → P t) :
    ∀ t, t₀ - δ < t → t ≤ T → P t := by
  have key : ∀ n : ℕ, ∀ t, t₀ - δ < t → t ≤ T → t ≤ t₀ + n * δ → P t := by
    intro n
    induction n with
    | zero => intro t h₁ _ h₃; exact h₀ t h₁ (by simpa using h₃)
    | succ n ih =>
      intro t h₁ h₂ h₃
      rcases le_or_gt t t₀ with h | h
      · exact h₀ t h₁ h
      · push_cast at h₃
        exact hstep t h h₂ (ih (t - δ) (by linarith) (by linarith) (by linarith))
  intro t h₁ h₂
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - t₀) / δ)
  exact key n t h₁ h₂ (by have := (div_le_iff₀ hδ).mp hn; linarith)

/-- **The initial-value problem is well posed.** With a positive delay, any history up to a time
    `t₀` has exactly one continuation that development produces after `t₀`. The history itself
    need not be something development reproduces. -/
theorem existsUnique_of_respondsWithDelay {Φ : (ℝ → X) → ℝ → X} {δ : ℝ} (hδ : 0 < δ)
    (hΦ : RespondsWithDelay Φ δ) (φ : ℝ → X) (t₀ : ℝ) :
    ∃! x : ℝ → X, (∀ s ≤ t₀, x s = φ s) ∧ ∀ s, t₀ < s → x s = Φ x s := by
  classical
  -- Development that keeps the history up to `t₀`.
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ℝ → X) → ℝ → X, ∀ x s, Ψ x s = if s ≤ t₀ then φ s else Φ x s :=
    ⟨_, fun _ _ => rfl⟩
  have hΨd : RespondsWithDelay Ψ δ := fun x y t hxy => by
    rw [hΨ, hΨ]
    split_ifs
    · rfl
    · exact hΦ x y t hxy
  have hfix : ∀ x, Ψ x = x ↔ (∀ s ≤ t₀, x s = φ s) ∧ ∀ s, t₀ < s → x s = Φ x s := fun x => by
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have := congrFun h s
        rw [hΨ, ite_eq_left hs] at this
        exact this.symm
      · have := congrFun h s
        rw [hΨ, ite_eq_right (not_le.mpr hs)] at this
        exact this.symm
    · rintro ⟨h1, h2⟩
      funext s
      rw [hΨ]
      split_ifs with hs
      · exact (h1 s hs).symm
      · exact (h2 s (not_le.mp hs)).symm
  obtain ⟨x, hx, hxφ⟩ := exists_eq_of_respondsWithDelay hδ hΨd (φ := φ) (t₀ := t₀)
    fun s hs => by rw [hΨ, ite_eq_left hs]
  refine ⟨x, (hfix x).mp hx, fun y hy => ?_⟩
  exact eq_of_respondsWithDelay hδ hΨd ((hfix y).mpr hy) hx
    fun s hs => by rw [hy.1 s hs, hxφ s hs]

end Time

/-! ## Resilience: how perturbations fade -/

section Resilience

variable {ι X : Type*} [MetricSpace X]

/-- Development has sensitivities `a` and memory from `τ` to `δ` among the pairs of trajectories
    related by `R`, when only the components in `J t` count at time `t`: when each of them differs
    by at most `c j`, between two such trajectories, from time `t - τ` to `t - δ`, the developed
    state of any component `i` at time `t` differs by at most `∑ j ∈ J t, a t i j * c j`. The
    components that count may change with time, as individuals are born, and so may the
    sensitivities. The relation says which trajectories are compared, for instance those in which
    the same individuals are alive. -/
def HasSensitivityOn (R : (ℝ → ι → X) → (ℝ → ι → X) → Prop) (Φ : (ℝ → ι → X) → ℝ → ι → X)
    (J : ℝ → Finset ι) (a : ℝ → ι → ι → ℝ) (δ τ : ℝ) : Prop :=
  ∀ (x y : ℝ → ι → X), R x y → ∀ (t : ℝ) (c : ι → ℝ),
    (∀ j ∈ J t, ∀ s, t - τ ≤ s → s ≤ t - δ → dist (x s j) (y s j) ≤ c j) →
      ∀ i, dist (Φ x t i) (Φ y t i) ≤ ∑ j ∈ J t, a t i j * c j

/-- **Perturbations fade away.** When the distance between two trajectories is at most `r ^ n * B`
    from `n` memory spans after `t₀` on, with `r < 1`, it tends to `0`. This turns the bounds
    below, one for each number of spans, into limits. -/
theorem tendsto_dist_of_le_pow {Y : Type*} [PseudoMetricSpace Y] {x y : ℝ → Y} {t₀ τ r B : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n : ℕ, ∀ t, t₀ + n * τ ≤ t → dist (x t) (y t) ≤ r ^ n * B) :
    Tendsto (fun t => dist (x t) (y t)) atTop (𝓝 0) := by
  have hn : Tendsto (fun t : ℝ => ⌊(t - t₀) / τ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).atTop_div_const hτ)
  have hlim : Tendsto (fun t : ℝ => r ^ ⌊(t - t₀) / τ⌋₊ * B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hn).mul_const B
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop t₀] with t ht
  refine h _ t ?_
  have := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t - t₀) hτ.le))
  linarith

section Perturbation

variable {R : (ℝ → ι → X) → (ℝ → ι → X) → Prop} {Φ : (ℝ → ι → X) → ℝ → ι → X} {J : ℝ → Finset ι}
  {A : ℝ → Set ι} {a : ℝ → ι → ι → ℝ} {δ τ : ℝ} {v : ι → ℝ} {r : ℝ} {t₀ : ℝ} {x y : ℝ → ι → X}
  {B : ℝ}

/-- A step of development multiplies a bound `C * v` on the perturbation by `r`, for a component
    whose sensitivities contract the weights `v` at rate `r`. -/
private theorem dist_le_mul_of_step (hΦ : HasSensitivityOn R Φ J a δ τ) (hxy : R x y) {t C : ℝ}
    {i : ι} (hv : ∑ j ∈ J t, a t i j * v j ≤ r * v i) (hx : Φ x t = x t) (hy : Φ y t = y t)
    (hC : 0 ≤ C)
    (h : ∀ j ∈ J t, ∀ s, t - τ ≤ s → s ≤ t - δ → dist (x s j) (y s j) ≤ C * v j) :
    dist (x t i) (y t i) ≤ C * (r * v i) :=
  calc dist (x t i) (y t i) = dist (Φ x t i) (Φ y t i) := by rw [hx, hy]
    _ ≤ ∑ j ∈ J t, a t i j * (C * v j) := hΦ x y hxy t _ h i
    _ = C * ∑ j ∈ J t, a t i j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * (r * v i) := mul_le_mul_of_nonneg_left hv hC

/-- **Perturbations fade.** Take two histories up to a time `t₀` and their continuations, the
    trajectories that development produces after `t₀`, and follow the components `A t` that matter
    at each time, such as the individuals alive then; those that count for others must matter
    while they do. As long as the sensitivities of these components contract nonnegative weights
    `v` at rate `r ≤ 1`, from `t₀` to `T`, histories that differ by at most `B * v i` over the
    memory span before `t₀` have continuations that never differ by more, and that differ by at
    most `r ^ n * B * v i` once `n` memory spans have passed. The histories need not be something
    development produces: a perturbation comes from outside. -/
theorem dist_le_of_hasSensitivityOn (hΦ : HasSensitivityOn R Φ J a δ τ) (hδ : 0 < δ) (hτ : 0 < τ)
    (hv0 : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (hr1 : r ≤ 1) {T : ℝ}
    (hA : ∀ t, t₀ < t → t ≤ T → ∀ j ∈ J t, ∀ s, t - τ ≤ s → s ≤ t - δ → j ∈ A s)
    (hv : ∀ t, t₀ < t → t ≤ T → ∀ i ∈ A t, ∑ j ∈ J t, a t i j * v j ≤ r * v i) (hxy : R x y)
    (hx : ∀ t, t₀ < t → t ≤ T → Φ x t = x t) (hy : ∀ t, t₀ < t → t ≤ T → Φ y t = y t)
    (hB : 0 ≤ B)
    (hpast : ∀ s, t₀ - τ ≤ s → s ≤ t₀ → ∀ i ∈ A s, dist (x s i) (y s i) ≤ B * v i) :
    ∀ n : ℕ, ∀ t, t₀ + n * τ ≤ t → t ≤ T → ∀ i ∈ A t, dist (x t i) (y t i) ≤ r ^ n * B * v i := by
  -- The perturbation never grows: by steps of `δ` from the history.
  have steps : ∀ k : ℕ, ∀ t, t₀ - τ ≤ t → t ≤ T → t ≤ t₀ + k * δ → ∀ i ∈ A t,
      dist (x t i) (y t i) ≤ B * v i := by
    intro k
    induction k with
    | zero => intro t h₁ _ h₂ i hi; exact hpast t h₁ (by simpa using h₂) i hi
    | succ k ih =>
      intro t h₁ hT h₂ i hi
      rcases le_or_gt t t₀ with ht | ht
      · exact hpast t h₁ ht i hi
      · refine (dist_le_mul_of_step hΦ hxy (hv t ht hT i hi) (hx t ht hT) (hy t ht hT) hB
          fun j hj s hs₁ hs₂ => ih s (by linarith) (by linarith)
            (by push_cast at h₂; linarith) j (hA t ht hT j hj s hs₁ hs₂)).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv0 i) hr1) hB
  intro n
  induction n with
  | zero =>
    intro t ht hT i hi
    obtain ⟨k, hk⟩ := exists_nat_ge ((t - t₀) / δ)
    have h₁ : t₀ ≤ t := by simpa using ht
    have h₂ : t - t₀ ≤ k * δ := (div_le_iff₀ hδ).mp hk
    simpa using steps k t (by linarith) hT (by linarith) i hi
  | succ n ih =>
    intro t ht hT i hi
    push_cast at ht
    have ht' : t₀ < t := by
      have : 0 < ((n : ℝ) + 1) * τ := by positivity
      linarith
    refine (dist_le_mul_of_step hΦ hxy (hv t ht' hT i hi) (hx t ht' hT) (hy t ht' hT)
      (mul_nonneg (pow_nonneg hr n) hB) fun j hj s hs₁ hs₂ =>
        ih s (by linarith) (by linarith) j (hA t ht' hT j hj s hs₁ hs₂)).trans (le_of_eq ?_)
    ring

/-- **A perturbation of the history is forgotten.** When the sensitivities of the components that
    matter contract nonnegative weights at a rate `r < 1` at all times after `t₀`, the distance
    between the continuations of two histories fades away among them, whichever they are: it ends
    up below any `ε > 0`, in units of the weights. -/
theorem eventually_dist_le_of_hasSensitivityOn (hΦ : HasSensitivityOn R Φ J a δ τ) (hδ : 0 < δ)
    (hτ : 0 < τ) (hv0 : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (hr1 : r < 1)
    (hA : ∀ t, t₀ < t → ∀ j ∈ J t, ∀ s, t - τ ≤ s → s ≤ t - δ → j ∈ A s)
    (hv : ∀ t, t₀ < t → ∀ i ∈ A t, ∑ j ∈ J t, a t i j * v j ≤ r * v i) (hxy : R x y)
    (hx : ∀ t, t₀ < t → Φ x t = x t) (hy : ∀ t, t₀ < t → Φ y t = y t) (hB : 0 ≤ B)
    (hpast : ∀ s, t₀ - τ ≤ s → s ≤ t₀ → ∀ i ∈ A s, dist (x s i) (y s i) ≤ B * v i) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ i ∈ A t, dist (x t i) (y t i) ≤ ε * v i := by
  have hlim : Tendsto (fun n : ℕ => r ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const B
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (t₀ + n * τ)] with t ht i hi
  exact (dist_le_of_hasSensitivityOn hΦ hδ hτ hv0 hr hr1.le (T := t) (fun s h _ => hA s h)
    (fun s h _ => hv s h) hxy (fun s h _ => hx s h) (fun s h _ => hy s h) hB hpast n t ht le_rfl i
    hi).trans (mul_le_mul_of_nonneg_right hn.le (hv0 i))

end Perturbation

/-! ### Constant sensitivities, and linear responses -/

variable [Fintype ι]

/-- Development has the constant sensitivities `a` and memory from `τ` to `δ`, among all
    trajectories of finitely many components. -/
def HasSensitivity (Φ : (ℝ → ι → X) → ℝ → ι → X) (a : ι → ι → ℝ) (δ τ : ℝ) : Prop :=
  HasSensitivityOn (fun _ _ => True) Φ (fun _ => Finset.univ) (fun _ => a) δ τ

/-- Sensitivities among all trajectories hold among those related by any relation. -/
theorem HasSensitivity.on {Φ : (ℝ → ι → X) → ℝ → ι → X} {a : ι → ι → ℝ} {δ τ : ℝ}
    (h : HasSensitivity Φ a δ τ) (R : (ℝ → ι → X) → (ℝ → ι → X) → Prop) :
    HasSensitivityOn R Φ (fun _ => Finset.univ) (fun _ => a) δ τ :=
  fun x y _ => h x y trivial

/-- Bounded sensitivities to the past `δ` before imply a response with delay `δ`, so that the
    trajectory exists and is unique given its past. -/
theorem HasSensitivity.respondsWithDelay {Φ : (ℝ → ι → X) → ℝ → ι → X} {a : ι → ι → ℝ}
    {δ τ : ℝ} (h : HasSensitivity Φ a δ τ) : RespondsWithDelay Φ δ := by
  intro x y t hxy
  funext i
  have := h x y trivial t 0 (fun j _ s _ hs => by rw [hxy s hs, dist_self]; rfl) i
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact dist_le_zero.mp this

/-- Linear development with delay `δ`: the state of each component is the sensitivity-weighted
    sum of the states of all the components `δ` before, itself included when `a i i ≠ 0`. -/
def linearResponse (a : ι → ι → ℝ) (δ : ℝ) (x : ℝ → ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  ∑ j, a i j * x (t - δ) j

/-- Linear development has its coefficients as sensitivities, when they are nonnegative. -/
theorem hasSensitivity_linearResponse {a : ι → ι → ℝ} (ha : ∀ i j, 0 ≤ a i j) (δ : ℝ) :
    HasSensitivity (linearResponse a δ) a δ δ := by
  intro x y _ t c hc i
  rw [Real.dist_eq, linearResponse, linearResponse, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha i j)]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using hc j (Finset.mem_univ j) (t - δ) le_rfl le_rfl) (ha i j)

/-- A trajectory of linear development that grows by `r` at every delay: when `v` is an
    eigenvector of the sensitivities with eigenvalue `r > 0`, the trajectory `r ^ (t / δ) • v` is
    reproduced by development. -/
theorem linearResponse_eigen {a : ι → ι → ℝ} {δ : ℝ} (hδ : δ ≠ 0) {v : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (hav : ∀ i, ∑ j, a i j * v j = r * v i) :
    linearResponse a δ (fun t i => r ^ (t / δ) * v i) = fun t i => r ^ (t / δ) * v i := by
  funext t i
  simp only [linearResponse]
  have hsplit : r ^ ((t - δ) / δ) * r = r ^ (t / δ) := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    field_simp
    ring
  calc ∑ j, a i j * (r ^ ((t - δ) / δ) * v j) = r ^ ((t - δ) / δ) * ∑ j, a i j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = r ^ (t / δ) * v i := by rw [hav i, ← hsplit]; ring

/-- **Perturbations that never fade.** When the sensitivities have an eigenvector `v` with
    eigenvalue `r ≥ 1`, linear development reproduces both the trajectory `0` and a perturbation
    of it that remains at least `|v i|` for individual `i` at every time after `0`. -/
theorem le_dist_linearResponse {a : ι → ι → ℝ} {δ : ℝ} (hδ : 0 < δ) {v : ι → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hav : ∀ i, ∑ j, a i j * v j = r * v i) :
    linearResponse a δ (fun t i => r ^ (t / δ) * v i) = (fun t i => r ^ (t / δ) * v i) ∧
      linearResponse a δ (fun _ _ => 0) = (fun _ _ => 0) ∧
        ∀ t, 0 ≤ t → ∀ i, |v i| ≤ dist (r ^ (t / δ) * v i) 0 := by
  refine ⟨linearResponse_eigen hδ.ne' (by linarith) hav, funext fun t => funext fun i => by
    simp [linearResponse], fun t ht i => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow hr (div_nonneg ht hδ.le))

/-- A trajectory of linear development that is multiplied by `r` at every delay, for an eigenvalue
    `r ≠ 0` of either sign: `r ^ ⌊t / δ⌋ • v`. -/
theorem linearResponse_eigen_floor {a : ι → ι → ℝ} {δ : ℝ} (hδ : 0 < δ) {v : ι → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hav : ∀ i, ∑ j, a i j * v j = r * v i) :
    linearResponse a δ (fun t i => r ^ ⌊t / δ⌋ * v i) = fun t i => r ^ ⌊t / δ⌋ * v i := by
  funext t i
  simp only [linearResponse]
  have hfloor : ⌊(t - δ) / δ⌋ = ⌊t / δ⌋ - 1 := by
    rw [sub_div, div_self hδ.ne', Int.floor_sub_one]
  calc ∑ j, a i j * (r ^ ⌊(t - δ) / δ⌋ * v j) = r ^ ⌊(t - δ) / δ⌋ * ∑ j, a i j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = r ^ ⌊t / δ⌋ * v i := by
        rw [hav i, hfloor, zpow_sub_one₀ hr]
        field_simp

/-- **Perturbations that never fade, whatever the sign of the response.** When the sensitivities
    have an eigenvector `v` with an eigenvalue `r` of magnitude at least `1`, positive or negative,
    linear development reproduces both the trajectory `0` and a perturbation of it that remains at
    least `|v i|` for individual `i` at every time after `0`. With a negative eigenvalue the
    perturbation changes sign at every delay. -/
theorem le_dist_linearResponse_of_one_le_abs {a : ι → ι → ℝ} {δ : ℝ} (hδ : 0 < δ) {v : ι → ℝ}
    {r : ℝ} (hr : 1 ≤ |r|) (hav : ∀ i, ∑ j, a i j * v j = r * v i) :
    linearResponse a δ (fun t i => r ^ ⌊t / δ⌋ * v i) = (fun t i => r ^ ⌊t / δ⌋ * v i) ∧
      linearResponse a δ (fun _ _ => 0) = (fun _ _ => 0) ∧
        ∀ t, 0 ≤ t → ∀ i, |v i| ≤ dist (r ^ ⌊t / δ⌋ * v i) 0 := by
  have hr0 : r ≠ 0 := fun h => by
    rw [h, abs_zero] at hr
    linarith
  refine ⟨linearResponse_eigen_floor hδ hr0 hav, funext fun t => funext fun i => by
    simp [linearResponse], fun t ht i => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_zpow]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (one_le_zpow₀ hr (Int.floor_nonneg.mpr (div_nonneg ht hδ.le)))

end Resilience

end Trajectory
