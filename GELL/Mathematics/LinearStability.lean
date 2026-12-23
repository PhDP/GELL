module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-!
# Stability of linear equations

The solutions of a linear equation `y' = A y` in finite dimension all vanish exactly when every
eigenvalue of `A` has a negative real part. For a complex operator, the solutions vanish when the
real parts are negative (`tendsto_zero_of_eigenvalue_re_neg`): from a generalized eigenvector, the
solution is an exponential times a polynomial, and generalized eigenvectors span the space. For a
real matrix, whose eigenvalues may be complex, this is an equivalence
(`Matrix.forall_eigenvalue_re_neg_iff`).
-/

open Filter Topology Matrix

section Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The solution of `y' = A y` from an eigenvector is an exponential. -/
theorem hasDerivAt_exp_smul_of_mem_eigenspace {A : Module.End ℂ V} {μ : ℂ} {w : V}
    (hw : A w = μ • w) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (μ * t) • w) (A (Complex.exp (μ * t) • w)) t := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp (μ * t)) (Complex.exp (μ * t) * μ) t := by
    have h₁ : HasDerivAt (fun t : ℝ => μ * (t : ℂ)) μ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
    exact h₁.cexp
  refine (h.smul_const w).congr_deriv ?_
  rw [map_smul, hw, smul_smul]

/-- From a generalized eigenvector whose eigenvalue has a negative real part, there is a solution
    of `y' = A y` that vanishes: an exponential times a polynomial. -/
private theorem exists_solution_of_mem_maxGenEigenspace {A : Module.End ℂ V} {μ : ℂ}
    (hμ : μ.re < 0) {v : V} (hv : v ∈ A.maxGenEigenspace μ) :
    ∃ y : ℝ → V, (∀ t, HasDerivAt y (A (y t)) t) ∧ y 0 = v ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ v).mp hv
  set N : Module.End ℂ V := A - μ • 1 with hN
  -- The polynomial part.
  set p : ℝ → V := fun t => ∑ j ∈ Finset.range (k + 1), (((t : ℂ) ^ j / j.factorial) • (N ^ j) v)
  have hNk : (N ^ (k + 1)) v = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
  have hp : ∀ t, HasDerivAt p (N (p t)) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range (k + 1), HasDerivAt
        (fun t : ℝ => (((t : ℂ) ^ j / j.factorial) • (N ^ j) v))
        (((j * (t : ℂ) ^ (j - 1)) / j.factorial) • (N ^ j) v) t := fun j _ => by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow j).div_const (j.factorial : ℂ)
      simpa using h.smul_const ((N ^ j) v)
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero, p, map_sum, map_smul]
    rw [Finset.sum_range_succ, ← mul_apply_eq_comp N (N ^ k), ← pow_succ', hNk, smul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_apply_eq_comp N (N ^ j), ← pow_succ', Nat.add_sub_cancel, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  refine ⟨fun t => Complex.exp (μ * t) • p t, fun t => ?_, ?_, ?_⟩
  · have h : HasDerivAt (fun t : ℝ => Complex.exp (μ * t)) (Complex.exp (μ * t) * μ) t := by
      have h₁ : HasDerivAt (fun t : ℝ => μ * (t : ℂ)) μ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ
      exact h₁.cexp
    refine (h.smul (hp t)).congr_deriv ?_
    have hA : A (p t) = N (p t) + μ • p t := by simp [hN]
    rw [map_smul, hA, smul_add, smul_smul]
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, p]
    rw [Finset.sum_range_succ']
    simp
  · -- Each term is a power times an exponential that decays.
    have hterm : ∀ j ∈ Finset.range (k + 1), Tendsto (fun t : ℝ =>
        (Complex.exp (μ * t) * ((t : ℂ) ^ j / j.factorial)) • (N ^ j) v) atTop (𝓝 0) := by
      intro j _
      rw [← zero_smul ℂ ((N ^ j) v)]
      refine Tendsto.smul_const ?_ _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := (isLittleO_pow_exp_pos_mul_atTop j (neg_pos.mpr hμ)).tendsto_div_nhds_zero.div_const
        (j.factorial : ℝ)
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_mul, Complex.norm_exp, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
        Complex.norm_natCast, neg_mul, Real.exp_neg]
      have hre : (μ * t).re = μ.re * t := by simp
      rw [hre]
      field_simp
    have h := tendsto_finsetSum _ hterm
    rw [Finset.sum_const_zero] at h
    refine h.congr fun t => ?_
    simp only [p, Finset.smul_sum, smul_smul]

/-- **Negative real parts make every solution vanish.** In finite dimension, when every eigenvalue
    of `A` has a negative real part, every solution of `y' = A y` tends to `0`. -/
theorem tendsto_zero_of_eigenvalue_re_neg [FiniteDimensional ℂ V] {A : Module.End ℂ V}
    (h : ∀ μ : ℂ, A.HasEigenvalue μ → μ.re < 0) {y : ℝ → V} (hy : ∀ t, HasDerivAt y (A (y t)) t) :
    Tendsto y atTop (𝓝 0) := by
  -- The starting points of the solutions that vanish are a subspace.
  let W : Submodule ℂ V :=
    { carrier := {v | ∃ y : ℝ → V, (∀ t, HasDerivAt y (A (y t)) t) ∧ y 0 = v ∧
        Tendsto y atTop (𝓝 0)}
      add_mem' := by
        rintro v v' ⟨y, hy, rfl, hy0⟩ ⟨y', hy', rfl, hy0'⟩
        refine ⟨fun t => y t + y' t, fun t => ?_, rfl, by simpa using hy0.add hy0'⟩
        rw [map_add]
        exact (hy t).add (hy' t)
      zero_mem' := ⟨fun _ => 0, fun t => by simpa using hasDerivAt_const t (0 : V), rfl,
        tendsto_const_nhds⟩
      smul_mem' := by
        rintro c v ⟨y, hy, rfl, hy0⟩
        refine ⟨fun t => c • y t, fun t => ?_, rfl, by simpa using hy0.const_smul c⟩
        rw [map_smul]
        exact (hy t).const_smul c }
  have hW : W = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A]
    refine iSup_le fun μ v hv => ?_
    by_cases hv0 : v = 0
    · rw [hv0]
      exact W.zero_mem
    · refine exists_solution_of_mem_maxGenEigenspace (h μ ?_) hv
      exact (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) (by simp)).mp
        fun hbot => hv0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hv))
  obtain ⟨y', hy', h0, hlim⟩ : y 0 ∈ W := hW ▸ Submodule.mem_top
  have hlip : ∀ _ : ℝ, LipschitzOnWith ‖LinearMap.toContinuousLinearMap A‖₊ (fun x => A x)
      Set.univ := fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith.lipschitzOnWith
  have heq : y = y' := ODE_solution_unique_univ (v := fun _ x => A x) (s := fun _ => Set.univ)
    (t₀ := 0) hlip (fun t => ⟨hy t, trivial⟩) (fun t => ⟨hy' t, trivial⟩) h0.symm
  rw [heq]
  exact hlim

end Operator

/-! ## Real matrices -/

namespace Matrix

variable {n : Type*} [Fintype n] {J : Matrix n n ℝ}

/-- **Stability of a linear equation.** The eigenvalues of a real matrix `J`, which may be complex,
    all have negative real parts exactly when every solution of `x' = J x` tends to `0`. -/
theorem forall_eigenvalue_re_neg_iff :
    (∀ μ : ℂ, Module.End.HasEigenvalue (J.map Complex.ofRealHom).mulVecLin μ → μ.re < 0) ↔
      ∀ x : ℝ → n → ℝ, (∀ t, HasDerivAt x (J *ᵥ x t) t) → Tendsto x atTop (𝓝 0) := by
  constructor
  · intro h x hx
    -- A real solution is a complex one.
    have hy : ∀ t, HasDerivAt (fun t i => (x t i : ℂ))
        ((J.map Complex.ofRealHom).mulVecLin fun i => (x t i : ℂ)) t := fun t => by
      have hmap : (J.map Complex.ofRealHom).mulVecLin (fun i => (x t i : ℂ)) =
          fun i => ((J *ᵥ x t) i : ℂ) := by
        rw [mulVecLin_apply]
        exact (funext fun i => (RingHom.map_mulVec Complex.ofRealHom J (x t) i)).symm
      rw [hmap, hasDerivAt_pi]
      exact fun i => ((hasDerivAt_pi.mp (hx t)) i).ofReal_comp
    have hlim := tendsto_zero_of_eigenvalue_re_neg h hy
    rw [tendsto_pi_nhds] at hlim ⊢
    exact fun i => ((Complex.continuous_re.tendsto _).comp (hlim i)).congr fun t =>
      Complex.ofReal_re (x t i)
  · intro h μ hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hAw : (J.map Complex.ofRealHom).mulVecLin w = μ • w := hw.apply_eq_smul
    have hy := hasDerivAt_exp_smul_of_mem_eigenspace hAw
    -- The real and the imaginary parts of the exponential solution are real solutions.
    have hpart : ∀ L : ℂ →L[ℝ] ℝ,
        Tendsto (fun t : ℝ => fun i => L ((Complex.exp (μ * t) • w) i)) atTop (𝓝 0) := fun L => by
      refine h _ fun t => ?_
      rw [hasDerivAt_pi]
      intro i
      refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hy t) i)).congr_deriv ?_
      rw [mulVecLin_apply, mulVec, mulVec, dotProduct, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_apply, Complex.ofRealHom_eq_coe, ← Complex.real_smul, map_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw.2
    have hzero : Tendsto (fun t : ℝ => (Complex.exp (μ * t) • w) i) atTop (𝓝 0) := by
      have hre := (tendsto_pi_nhds.mp (hpart Complex.reCLM)) i
      have him := (tendsto_pi_nhds.mp (hpart Complex.imCLM)) i
      have hsum := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero] at hsum
      refine hsum.congr fun t => ?_
      simpa using Complex.re_add_im ((Complex.exp (μ * t) • w) i)
    -- An exponential that does not decay contradicts it.
    by_contra hneg
    have hbound : ∀ᶠ t : ℝ in atTop, ‖w i‖ ≤ ‖(Complex.exp (μ * t) • w) i‖ := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
      refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
      simpa using mul_nonneg (not_lt.mp hneg) ht
    have hle := ge_of_tendsto (hzero.norm) hbound
    rw [norm_zero] at hle
    exact hi (norm_le_zero_iff.mp hle)

end Matrix
