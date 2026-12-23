module

public import GELL.Ecology.Ecosystem
public import GELL.Mathematics.LinearStability
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

@[expose] public section

/-!
# Community matrices

The species-level view of stability, in which a community is a matrix. A community matrix is stable
when all its eigenvalues have negative real parts (`CommunityMatrix.IsStable`), that is when every
solution of `x' = J x` tends to `0` (`CommunityMatrix.isStable_iff_tendsto`).

**A matrix is not an ecosystem.** That the abundances of an ecosystem follow such an equation near
an equilibrium is what this view assumes. Nothing here derives it: the matrix built from the
individuals below is a definition, and its stability is a property of that matrix. The stability of
the ecosystem itself, for the traits of its individuals, is in `GELL.Ecology.Stability.Native` and
`GELL.Ecology.Stability.Pools`.

**Uniform interactions.** With self-regulation `d` and interactions of the same strength `σ`
among all `S` species (`CommunityMatrix.fixedStrength`), the eigenvalues are `σ (S - 1) - d` and
`-d - σ` (`CommunityMatrix.eigenvalue_fixedStrength`). The matrix is stable exactly when both are
negative (`CommunityMatrix.isStable_fixedStrength_iff`): cooperation is destabilized by diversity
(May 1972), and competition weaker than self-regulation is stable at every diversity (the pattern
of Coyte et al. 2015). When each species divides a budget `b` among the others
(`CommunityMatrix.splitStrength`), the matrix is stable exactly when `b < d` and
`-b < d (S - 1)` (`CommunityMatrix.isStable_splitStrength_iff`): diversity never destabilizes.

**From individuals.** The community matrix of a community whose traits are indexed by species is
the per-capita interaction of each species with each species, self-regulation included
(`Community.communityMatrix`). When every individual regulates its own species by at least `d`
and its interactions with the other species sum, in magnitude, to at most `b < d`, the matrix is
stable for every number of species (Gershgorin; `Community.isStable_communityMatrix`), and stays
so when its rows are scaled by abundances (`CommunityMatrix.isStable_rowScaled`; Gibbs et al.
2018). Development that divides a budget among the species present
(`LifeHistoryProgram.withSplitEffort`), as foragers do that share a fixed effort among their prey
(Kondoh 2003), makes such individuals (`Ecosystem.isStable_communityMatrix_of_hasBudget`).

## References

* Coyte, K. Z., Schluter, J. & Foster, K. R. (2015). The ecology of the microbiome: networks,
  competition, and stability. *Science* 350, 663–666.
* Gibbs, T., Grilli, J., Rogers, T. & Allesina, S. (2018). Effect of population abundances on the
  stability of large random ecosystems. *Phys. Rev. E* 98, 022410.
* Kondoh, M. (2003). Foraging adaptation and the relationship between food-web complexity and
  stability. *Science* 299, 1388–1391.
* May, R. M. (1972). Will a large complex system be stable? *Nature* 238, 413–414.
-/

open Matrix

/-! ## Stable community matrices -/

namespace CommunityMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A community matrix is stable when all its eigenvalues have negative real parts. Then, and only
    then, every solution of `x' = J x` tends to `0` (`isStable_iff_tendsto`). This is a property of
    the matrix: that `J` describes small perturbations of an equilibrium of an ecosystem is an
    assumption about the ecosystem, which nothing here proves. -/
def IsStable (J : Matrix n n ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (J.map Complex.ofRealHom).mulVecLin μ → μ.re < 0

omit [DecidableEq n] in
/-- **What stability means.** A community matrix is stable exactly when every solution of
    `x' = J x` tends to `0`. -/
theorem isStable_iff_tendsto {J : Matrix n n ℝ} :
    IsStable J ↔ ∀ x : ℝ → n → ℝ, (∀ t, HasDerivAt x (J *ᵥ x t) t) →
      Filter.Tendsto x Filter.atTop (nhds 0) :=
  Matrix.forall_eigenvalue_re_neg_iff

/-- A community matrix whose self-regulation outweighs, in every row, the sum of the magnitudes of
    the interactions is stable (Gershgorin). -/
theorem isStable_of_diag_add_sum_lt {J : Matrix n n ℝ}
    (h : ∀ k, J k k + ∑ j ∈ Finset.univ.erase k, |J k j| < 0) : IsStable J := by
  intro μ hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hre : μ.re - J k k ≤ ‖μ - (J.map Complex.ofRealHom) k k‖ := by
    have := Complex.re_le_norm (μ - (J.map Complex.ofRealHom) k k)
    simpa using this
  have hnorm : ∑ j ∈ Finset.univ.erase k, ‖(J.map Complex.ofRealHom) k j‖ =
      ∑ j ∈ Finset.univ.erase k, |J k j| := by
    simp
  linarith [h k, hnorm ▸ hk]

/-- A community matrix with self-regulation `d` in which the interactions of every row sum, in
    magnitude, to at most `b < d` is stable. -/
theorem isStable_of_budget {J : Matrix n n ℝ} {d b : ℝ} (hdiag : ∀ k, J k k = -d)
    (hrow : ∀ k, ∑ j ∈ Finset.univ.erase k, |J k j| ≤ b) (hbd : b < d) : IsStable J :=
  isStable_of_diag_add_sum_lt fun k => by linarith [hdiag k, hrow k]

omit [DecidableEq n] in
/-- A community matrix with a real eigenvalue that is not negative is not stable. -/
theorem not_isStable_of_eigenvector {J : Matrix n n ℝ} {v : n → ℝ} {l : ℝ} (hv : v ≠ 0)
    (h : J *ᵥ v = l • v) (hl : 0 ≤ l) : ¬ IsStable J := by
  intro hJ
  have hw : (Complex.ofRealHom ∘ v) ≠ 0 := fun h0 => hv (funext fun i => by
    simpa using congrFun h0 i)
  have hev : Module.End.HasEigenvalue (J.map Complex.ofRealHom).mulVecLin (l : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := Complex.ofRealHom ∘ v)
      ⟨Module.End.mem_eigenspace_iff.mpr (funext fun i => by
        rw [Matrix.mulVecLin_apply, ← RingHom.map_mulVec, h]
        simp), hw⟩
  have := hJ _ hev
  simp only [Complex.ofReal_re] at this
  linarith

/-- Scaling each row of a diagonally dominant community matrix by a positive abundance keeps it
    stable: the abundances at equilibrium change how fast perturbations decay, not whether they do
    (as Gibbs et al. 2018 found for large random communities). -/
theorem isStable_rowScaled {M : Matrix n n ℝ} {w : n → ℝ} (hw : ∀ k, 0 < w k)
    (h : ∀ k, M k k + ∑ j ∈ Finset.univ.erase k, |M k j| < 0) :
    IsStable (Matrix.of fun k j => w k * M k j) := by
  refine isStable_of_diag_add_sum_lt fun k => ?_
  simp only [Matrix.of_apply, abs_mul, abs_of_pos (hw k), ← Finset.mul_sum, ← mul_add]
  exact mul_neg_of_pos_of_neg (hw k) (h k)

/-! ### Uniform interactions -/

/-- The community matrix of the species `n` with self-regulation `d` and interactions of strength
    `σ` among all of them. -/
def fixedStrength (n : Type*) [DecidableEq n] (d σ : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => if i = j then -d else σ

/-- A row with `a` on the diagonal and `b` elsewhere: `a - b` times the entry, plus `b` times the
    sum of all entries. -/
private theorem sum_ite_mul {R : Type*} [CommRing R] (a b : R) (v : n → R) (i : n) :
    ∑ j, (if i = j then a else b) * v j = (a - b) * v i + b * ∑ j, v j := by
  have hrow : ∀ j, (if i = j then a else b) * v j =
      b * v j + if i = j then (a - b) * v j else 0 := fun j => by
    split_ifs <;> ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

/-- The row of a uniform community matrix: self-regulation, and the same effect of all the
    others. -/
theorem fixedStrength_mulVec (d σ : ℝ) (v : n → ℝ) (i : n) :
    (fixedStrength n d σ *ᵥ v) i = -(d + σ) * v i + σ * ∑ j, v j := by
  have h := sum_ite_mul (-d) σ v i
  simp only [mulVec, dotProduct, fixedStrength, of_apply]
  rw [h]
  ring

/-- The row of a uniform community matrix, over the complex numbers. -/
theorem fixedStrength_map_mulVec (d σ : ℝ) (v : n → ℂ) (i : n) :
    (((fixedStrength n d σ).map Complex.ofRealHom) *ᵥ v) i =
      -((d : ℂ) + σ) * v i + σ * ∑ j, v j := by
  have h := sum_ite_mul (-(d : ℂ)) (σ : ℂ) v i
  have hentry : ∀ j, ((fixedStrength n d σ).map Complex.ofRealHom) i j =
      if i = j then -(d : ℂ) else (σ : ℂ) := fun j => by
    simp only [fixedStrength, map_apply, of_apply]
    split_ifs <;> simp
  simp only [mulVec, dotProduct, hentry]
  rw [h]
  ring

/-- **Fixed interactions: diversity destabilizes** (May 1972). With interactions of fixed strength
    `σ > 0` among all `S` species, the community matrix is unstable as soon as `σ (S - 1) ≥ d`:
    adding species adds interactions to everyone, until they outweigh self-regulation. -/
theorem not_isStable_fixedStrength [Nonempty n] {d σ : ℝ}
    (h : d ≤ σ * (Fintype.card n - 1)) : ¬ IsStable (fixedStrength n d σ) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine not_isStable_of_eigenvector (v := fun _ => 1) (l := σ * (Fintype.card n - 1) - d)
    (fun h0 => by simpa using congrFun h0 i₀) (funext fun i => ?_) (by linarith)
  rw [fixedStrength_mulVec]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **The spectrum of uniform interactions.** With interactions of the same strength `σ`, of
    either sign, among all `S` species, every eigenvalue of the community matrix is
    `σ (S - 1) - d`, for the eigenvector that weighs all species equally, or `-d - σ`, for the
    differences between species. -/
theorem eigenvalue_fixedStrength {d σ : ℝ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((fixedStrength n d σ).map Complex.ofRealHom).mulVecLin μ) :
    μ = (σ : ℂ) * (Fintype.card n - 1) - d ∨ μ = -((d : ℂ) + σ) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hev : ∀ i, -((d : ℂ) + σ) * v i + σ * ∑ j, v j = μ * v i := fun i => by
    have h := congrFun (Module.End.mem_eigenspace_iff.mp hv.1) i
    rw [Matrix.mulVecLin_apply, fixedStrength_map_mulVec] at h
    simpa using h
  by_cases hT : ∑ j, v j = 0
  · -- Eigenvectors that sum to zero have the eigenvalue `-d - σ`.
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
    have h := hev i
    rw [hT, mul_zero, add_zero] at h
    exact Or.inr (mul_right_cancel₀ hi h).symm
  · -- The others have the eigenvalue `σ (S - 1) - d`.
    have hsum : -((d : ℂ) + σ) * ∑ j, v j + Fintype.card n * (σ * ∑ j, v j) = μ * ∑ j, v j := by
      have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hev i
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using this
    refine Or.inl (mul_right_cancel₀ hT ?_).symm
    rw [← hsum]
    ring

/-- With uniform interactions, the community matrix is stable as soon as its two eigenvalues,
    `σ (S - 1) - d` and `-d - σ`, are negative. -/
theorem isStable_fixedStrength {d σ : ℝ} (h₁ : σ * (Fintype.card n - 1) < d) (h₂ : -σ < d) :
    IsStable (fixedStrength n d σ) := by
  intro μ hμ
  rcases eigenvalue_fixedStrength hμ with hμ' | hμ'
  · rw [hμ']
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.one_re, Complex.sub_im, Complex.natCast_im, Complex.one_im]
    linarith
  · rw [hμ']
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith

/-- With at least two species and uniform interactions `σ ≤ -d`, competition stronger than
    self-regulation, the community matrix is not stable: the difference between two species
    grows. -/
theorem not_isStable_fixedStrength_of_le_neg [Nontrivial n] {d σ : ℝ} (h : d ≤ -σ) :
    ¬ IsStable (fixedStrength n d σ) := by
  obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne n
  -- The difference between two species.
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = fun i =>
      (if i = i₀ then 1 else 0) - if i = i₁ then 1 else 0 := ⟨_, rfl⟩
  have hsum : ∑ j, v j = 0 := by
    simp [hv, Finset.sum_sub_distrib]
  have hne : v ≠ 0 := fun hv0 => by
    have := congrFun hv0 i₀
    simp [hv, h01] at this
  refine not_isStable_of_eigenvector (v := v) (l := -d - σ) hne (funext fun i => ?_)
    (by linarith)
  rw [fixedStrength_mulVec, hsum, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Uniform interactions: when diversity matters.** With at least two species and interactions
    of the same strength `σ` among all `S` of them, the community matrix is stable exactly when
    `σ (S - 1) < d` and `-σ < d`. Cooperation (`σ > 0`) is destabilized by diversity; competition
    (`σ < 0`) is stable at every diversity when it is weaker than self-regulation (the pattern of
    Coyte et al. 2015). -/
theorem isStable_fixedStrength_iff [Nontrivial n] {d σ : ℝ} :
    IsStable (fixedStrength n d σ) ↔ σ * (Fintype.card n - 1) < d ∧ -σ < d := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => isStable_fixedStrength h.1 h.2⟩
  · by_contra hc
    exact not_isStable_fixedStrength (not_lt.mp hc) h
  · by_contra hc
    exact not_isStable_fixedStrength_of_le_neg (not_lt.mp hc) h

/-- Fixed competition weaker than self-regulation is stable at every diversity. -/
theorem isStable_fixedStrength_competition [Nonempty n] {d σ : ℝ} (hσ : 0 ≤ σ) (hσd : σ < d) :
    IsStable (fixedStrength n d (-σ)) := by
  refine isStable_fixedStrength ?_ (by linarith)
  have h1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  nlinarith [mul_nonneg hσ (sub_nonneg.mpr h1)]

/-- The community matrix of the species `n` with self-regulation `d` in which each species divides
    a budget `b` equally among the others. -/
noncomputable def splitStrength (n : Type*) [Fintype n] [DecidableEq n] (d b : ℝ) :
    Matrix n n ℝ :=
  fixedStrength n d (b / (Fintype.card n - 1))

/-- **Divided interactions: the sign does not matter.** With at least two species that each divide
    a budget `b` among the `S - 1` others, the community matrix is stable exactly when `b < d`
    and `-b < d (S - 1)`. Divided cooperation (`0 ≤ b < d`) is stable at every diversity, with the
    leading eigenvalue `b - d` whatever the number of species; divided competition is stable ever
    more easily as species are added. -/
theorem isStable_splitStrength_iff [Nontrivial n] {d b : ℝ} :
    IsStable (splitStrength n d b) ↔ b < d ∧ -b < d * (Fintype.card n - 1) := by
  have hpos : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [splitStrength, isStable_fixedStrength_iff, div_mul_cancel₀ _ hpos.ne', ← neg_div,
    div_lt_iff₀ hpos]

/-- **Divided interactions: diversity does not destabilize.** When each species divides a budget
    `b` among the others, the community matrix is stable at every diversity as soon as
    `|b| < d`. -/
theorem isStable_splitStrength {d b : ℝ} (hbd : |b| < d) : IsStable (splitStrength n d b) := by
  rcases subsingleton_or_nontrivial n with hn | hn
  · refine isStable_of_diag_add_sum_lt fun k => ?_
    have hempty : Finset.univ.erase k = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj =>
        Finset.ne_of_mem_erase hj (Subsingleton.elim j k)
    rw [hempty, Finset.sum_empty, add_zero]
    simp only [splitStrength, fixedStrength, of_apply, ↓reduceIte]
    linarith [abs_nonneg b]
  · have h1 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.one_lt_card
    have hd : 0 < d := (abs_nonneg b).trans_lt hbd
    refine isStable_splitStrength_iff.mpr ⟨(le_abs_self b).trans_lt hbd, ?_⟩
    have : -b < d := (neg_le_abs b).trans_lt hbd
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (Fintype.card n : ℝ) - 1)
      hd.le]

end CommunityMatrix

/-! ## Interactions developed by individuals -/

variable {S K P ι : Type*} {G : S → Type*}

namespace Community

variable (C : Community S G S ι)

/-- The per-capita interaction of species `s` with species `s'` at time `t`, for individuals whose
    traits are indexed by species: the mean, over the members of `s` weighted by the probability
    that they are alive, of their trait toward `s'` (`0` for a species without living members). -/
noncomputable def interaction (t : Time) (s s' : S) : ℝ :=
  (∑ i ∈ C.members s t, (C i).aliveProb t * (C i).traitsAt t s') / C.expectedAbundance s t

/-- When the interactions of every member of a species with the species of `T` sum, in magnitude,
    to at most `b`, so do the per-capita interactions of the species, whatever the number of
    species. -/
theorem sum_abs_interaction_le {b : ℝ} (hb : 0 ≤ b) {t : Time} {s : S} {T : Finset S}
    (h : ∀ i ∈ C.members s t, ∑ s' ∈ T, |(C i).traitsAt t s'| ≤ b) :
    ∑ s' ∈ T, |C.interaction t s s'| ≤ b := by
  set E := C.expectedAbundance s t with hE
  by_cases hE0 : E = 0
  · simp [interaction, ← hE, hE0, hb]
  have hEpos : 0 < E := lt_of_le_of_ne (C.expectedAbundance_nonneg s t) (Ne.symm hE0)
  have hw : ∀ i, 0 ≤ (C i).aliveProb t := fun i => (C i).aliveProb_nonneg t
  calc ∑ s' ∈ T, |C.interaction t s s'|
      ≤ ∑ s' ∈ T, (∑ i ∈ C.members s t, (C i).aliveProb t * |(C i).traitsAt t s'|) / E := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [interaction, ← hE, abs_div, abs_of_pos hEpos]
        refine div_le_div_of_nonneg_right ?_ hEpos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]
    _ = (∑ i ∈ C.members s t, (C i).aliveProb t * ∑ s' ∈ T, |(C i).traitsAt t s'|) / E := by
        rw [← Finset.sum_div, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (∑ i ∈ C.members s t, (C i).aliveProb t * b) / E :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i)) hEpos.le
    _ = b := by
        rw [← Finset.sum_mul, ← expectedAbundance_eq_sum, ← hE, mul_div_assoc, mul_comm,
          div_mul_cancel₀ _ hE0]

/-- When every member of a species that may be alive regulates its own species by at least `d`,
    so does the species per capita. -/
theorem interaction_self_le {d : ℝ} {t : Time} {s : S} (hs : 0 < C.expectedAbundance s t)
    (h : ∀ i ∈ C.members s t, (C i).traitsAt t s ≤ -d) : C.interaction t s s ≤ -d := by
  rw [interaction, div_le_iff₀ hs, expectedAbundance_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_comm (-d)]
  exact mul_le_mul_of_nonneg_left (h i hi) ((C i).aliveProb_nonneg t)

/-- The community matrix built from the individuals: the per-capita interaction of each species
    with each species. Its diagonal is the self-regulation of each species, the mean trait of its
    members toward their own species. This is a definition: the matrix is not derived as the
    linearization of what the ecosystem does. -/
noncomputable def communityMatrix (t : Time) : Matrix S S ℝ :=
  Matrix.of fun s s' => C.interaction t s s'

/-- The entries of the community matrix are the per-capita interactions. -/
@[simp] theorem communityMatrix_apply (t : Time) (s s' : S) :
    C.communityMatrix t s s' = C.interaction t s s' :=
  rfl

/-- In a community whose species all have living members, in which every individual regulates its
    own species by at least `d` and interacts with the other species with magnitudes that sum to
    at most `b < d`, self-regulation outweighs the interactions in every row of the community
    matrix. -/
theorem communityMatrix_diag_add_sum_lt [Fintype S] [DecidableEq S] {b d : ℝ} (hb : 0 ≤ b)
    {t : Time}
    (hpresent : ∀ s, 0 < C.expectedAbundance s t)
    (hself : ∀ i, (C i).traitsAt t (C i).species ≤ -d)
    (h : ∀ i, ∑ s' ∈ Finset.univ.erase (C i).species, |(C i).traitsAt t s'| ≤ b) (hbd : b < d)
    (s : S) :
    C.communityMatrix t s s + ∑ s' ∈ Finset.univ.erase s, |C.communityMatrix t s s'| < 0 := by
  have hmem : ∀ i ∈ C.members s t, (C i).species = s := fun i hi => (C.mem_members.mp hi).2
  have h₁ : C.interaction t s s ≤ -d :=
    C.interaction_self_le (hpresent s) fun i hi => by simpa [hmem i hi] using hself i
  have h₂ : ∑ s' ∈ Finset.univ.erase s, |C.interaction t s s'| ≤ b :=
    C.sum_abs_interaction_le hb fun i hi => by simpa [hmem i hi] using h i
  simp only [communityMatrix_apply]
  linarith

/-- When every individual regulates its own species more than it interacts, in total magnitude,
    with the others, the community matrix built from the individuals is stable, for every
    number of species. Nothing is assumed of the matrix: its diagonal and its interactions both
    come from the traits of the individuals. -/
theorem isStable_communityMatrix [Fintype S] [DecidableEq S] {b d : ℝ} (hb : 0 ≤ b) {t : Time}
    (hpresent : ∀ s, 0 < C.expectedAbundance s t)
    (hself : ∀ i, (C i).traitsAt t (C i).species ≤ -d)
    (h : ∀ i, ∑ s' ∈ Finset.univ.erase (C i).species, |(C i).traitsAt t s'| ≤ b) (hbd : b < d) :
    CommunityMatrix.IsStable (C.communityMatrix t) :=
  CommunityMatrix.isStable_of_diag_add_sum_lt
    (C.communityMatrix_diag_add_sum_lt hb hpresent hself h hbd)

/-- The community matrix built from budgeted individuals stays stable when the row of every
    species is scaled by a positive abundance: abundances change how fast perturbations decay,
    not whether they do. -/
theorem isStable_communityMatrix_rowScaled [Fintype S] [DecidableEq S] {b d : ℝ} (hb : 0 ≤ b)
    {t : Time}
    (hpresent : ∀ s, 0 < C.expectedAbundance s t)
    (hself : ∀ i, (C i).traitsAt t (C i).species ≤ -d)
    (h : ∀ i, ∑ s' ∈ Finset.univ.erase (C i).species, |(C i).traitsAt t s'| ≤ b) (hbd : b < d)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) :
    CommunityMatrix.IsStable (Matrix.of fun s s' => w s * C.communityMatrix t s s') :=
  CommunityMatrix.isStable_rowScaled hw
    (C.communityMatrix_diag_add_sum_lt hb hpresent hself h hbd)

end Community

/-! ## Development with a budget -/

namespace LifeHistoryProgram

/-- Development allocates a budget `b`: whatever the genome and the environment, the traits of the
    individual toward the other species, its interactions with them, sum in magnitude to at most
    `b` at every age. -/
def HasBudget [Fintype S] [DecidableEq S] (dev : LifeHistoryProgram S G K P S) (b : ℝ) : Prop :=
  ∀ s g σ a, ∑ s' ∈ Finset.univ.erase s, |(dev s g σ).traits a s'| ≤ b

/-- Development regulates its own species by at least `d`: whatever the genome and the
    environment, the trait of the individual toward its own species is at most `-d` at every
    age. -/
def SelfRegulates (dev : LifeHistoryProgram S G K P S) (d : ℝ) : Prop :=
  ∀ s g σ a, (dev s g σ).traits a s ≤ -d

/-- The species present in an environment: those of the other individuals that may be alive. -/
def presentSpecies [DecidableEq S] (e : Environment S K P S) : Finset S :=
  (e.others.map Prod.fst).toFinset

/-- Flexible development: the life histories of `base`, with traits that divide a budget `b`
    equally among the other species present in the environment met `δ` earlier. The trait toward
    the individual's own species, its self-regulation, is that of `base`. -/
noncomputable def withSplitEffort [DecidableEq S] (base : LifeHistoryProgram S G K P S) (b δ : ℝ) :
    LifeHistoryProgram S G K P S :=
  fun s g σ => { base s g σ with
    traits := fun a s' =>
      if s' = s then (base s g σ).traits a s
      else if s' ∈ presentSpecies (σ (a - δ)) then
        b / ((presentSpecies (σ (a - δ))).erase s).card
      else 0 }

/-- Dividing a budget among the other species present allocates that budget, however many species
    there are. -/
theorem hasBudget_withSplitEffort [Fintype S] [DecidableEq S] (base : LifeHistoryProgram S G K P S)
    {b : ℝ} (hb : 0 ≤ b) (δ : ℝ) : (base.withSplitEffort b δ).HasBudget b := by
  intro s g σ a
  set T := (presentSpecies (σ (a - δ))).erase s with hT
  have hterm : ∀ s' ∈ Finset.univ.erase s,
      |((base.withSplitEffort b δ) s g σ).traits a s'| = if s' ∈ T then b / T.card else 0 :=
    fun s' hs' => by
      have hne : s' ≠ s := Finset.ne_of_mem_erase hs'
      simp only [withSplitEffort, hne, ↓reduceIte, hT, Finset.mem_erase, ne_eq, not_false_eq_true,
        true_and]
      split_ifs <;> simp [abs_of_nonneg, hb, div_nonneg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have hsub : Finset.univ.erase s ∩ T = T :=
    Finset.inter_eq_right.mpr fun s' hs' =>
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hs', Finset.mem_univ _⟩
  rw [hsub]
  rcases T.eq_empty_or_nonempty with hT0 | hT0
  · simp [hT0, hb]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hT0.card_pos.ne')]

/-- Dividing a budget among the other species leaves self-regulation to the rest of
    development. -/
theorem selfRegulates_withSplitEffort [DecidableEq S] {base : LifeHistoryProgram S G K P S}
    {d : ℝ} (hbase : base.SelfRegulates d) (b δ : ℝ) :
    (base.withSplitEffort b δ).SelfRegulates d := by
  intro s g σ a
  simpa [withSplitEffort] using hbase s g σ a

/-- Dividing a budget with a delay responds with that delay, when the rest of development does. -/
theorem respondsWithDelay_withSplitEffort [DecidableEq S] {base : LifeHistoryProgram S G K P S}
    {δ : ℝ} (hbase : base.RespondsWithDelay δ) (b : ℝ) :
    (base.withSplitEffort b δ).RespondsWithDelay δ := by
  intro s g σ σ' a hσ
  obtain ⟨hs, htr, hr⟩ := hbase s g σ σ' a hσ
  refine ⟨hs, ?_, hr⟩
  funext s'
  simp only [withSplitEffort, hσ (a - δ) le_rfl, htr]

end LifeHistoryProgram

namespace Ecosystem

variable [Fintype S] [DecidableEq S]

/-- **Flexible individuals: no complexity–stability trade-off.** In an ecosystem developed by a
    program that regulates its own species by at least `d` and allocates a budget `b < d` to the
    others, the community matrix built from the individuals is stable whenever all the species
    have living members, whatever the number of species and the pattern of their interactions. -/
theorem isStable_communityMatrix_of_hasBudget {dev : LifeHistoryProgram S G K P S} {b d : ℝ}
    (hb : 0 ≤ b) (hdev : dev.HasBudget b) (hself : dev.SelfRegulates d)
    {E : Ecosystem S G K P S ι} (hE : E.IsDeveloped dev) (hbd : b < d) {t : Time}
    (hpresent : ∀ s, 0 < E.expectedAbundance s t) :
    CommunityMatrix.IsStable (E.toCommunity.communityMatrix t) :=
  E.toCommunity.isStable_communityMatrix hb hpresent
    (fun i => by
      show (E i).lifeHistory.traits ((E i).age t) (E i).species ≤ -d
      rw [hE i]
      exact hself _ _ _ _)
    (fun i => by
      show ∑ s' ∈ Finset.univ.erase (E i).species,
        |(E i).lifeHistory.traits ((E i).age t) s'| ≤ b
      rw [hE i]
      exact hdev _ _ _ _) hbd

end Ecosystem
