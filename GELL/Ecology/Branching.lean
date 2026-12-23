module

public import GELL.Ecology.Species
public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Genetics.Quantitative.Relatives
public import GELL.Mathematics.Gaussian

@[expose] public section

/-!
# Evolutionary branching and standing variation

Adaptive dynamics studies a population of clones that all carry the same traits, the residents, and
asks whether a rare mutant with other traits grows (Geritz et al. 1998). In the competition model of
Dieckmann & Doebeli (1999), individuals compete most with those that resemble them, and numbers are
limited most away from an optimum: both are Gaussian (`competition`, `carryingCapacity`), here with
matrices of widths `A` and `K`, so that traits can interact. This module keeps the model and drops
the assumption that every individual carries the same traits. Growth is that of an individual in any
population, a distribution of trait vectors (`growthIn`): clones, normally distributed traits, or
the individuals of an environment.

**Clones.** Among clones at the optimum, at their carrying capacity, an individual with other traits
grows exactly when competition is narrower than the carrying capacity in its direction
(`growthIn_clones_pos_iff`): the fitness minimum of adaptive dynamics, from which the population is
predicted to split in two (evolutionary branching). One such direction is enough, and traits that
interact offer more of them (Doebeli & Ispolatov 2010).

**Standing variation.** Among individuals whose traits are normally distributed around the optimum
with covariance matrix `V`, growth has a closed form (`growthIn_normal`), in which variation widens
competition from `A` to `A + V`. The mean is a fitness minimum in the directions in which `A + V` is
narrower than `K` only (`growthIn_normal_lt_iff`), and a fitness maximum in the others. With
`A + V = K`, every trait vector has the same growth (`growthIn_normal_flat`; Roughgarden 1972;
Slatkin 1979).

**Variation fills every fitness minimum** (`exists_normal_equilibrium`). Whatever the widths `A` and
`K`, and whatever the interactions between traits, there is a population with normally distributed
traits, a single cluster around the optimum, in which every individual replaces itself and no
individual with other traits grows. It varies only in directions in which selection is disruptive
among clones. The fitness minimum belongs to populations without variation, for any number of
traits. The theorem gives this population, not that others tend to it.

**Outcrossing.** In that population selection does not act, and mating keeps its distribution when
segregation restores what the averaging of parents loses. With normally distributed segregation, as
under the infinitesimal model (Barton et al. 2017), offspring have half of the covariance of their
parents, plus that of segregation (`offspringFactors_covariance`): the distribution of the offspring
is that of the parents when segregation gives the other half (`normalTraits_offspring`), and
narrower or wider otherwise. At a locus with two alleles, whatever selection did to the parents,
heterozygotes are at least twice as frequent after random mating as the rarer homozygote
(`min_homozygous_le_half_heterozygous`, `randomMatingNext_min_le`): the intermediates between two
clusters are produced again at every generation. For any trait and any number of linked loci, the
mean of a family is the mean of the breeding values of its parents (`expect_cross_predictedValue`),
and the variance among midparents is half that among parents (`Var_midparent`). Individuals that all
can produce fertile offspring together are one species, whatever their traits
(`Community.conspecific_of_rel`).

**In a community.** The others of an environment are a population as well, each counted with the
probability that it is alive (`Environment.traits`, `competition_traits`), so that the results on
growth apply to each individual of an ecosystem.

## References

* Barton, N. H., Etheridge, A. M. & Véber, A. (2017). The infinitesimal model: definition,
  derivation, and implications. *Theor. Popul. Biol.* 118, 50–73.
* Dieckmann, U. & Doebeli, M. (1999). On the origin of species by sympatric speciation. *Nature*
  400, 354–357.
* Doebeli, M. & Ispolatov, I. (2010). Complexity and diversity. *Science* 328, 494–497.
* Geritz, S. A. H., Kisdi, É., Meszéna, G. & Metz, J. A. J. (1998). Evolutionarily singular
  strategies and the adaptive growth and branching of the evolutionary tree. *Evol. Ecol.* 12,
  35–57.
* Roughgarden, J. (1972). Evolution of niche width. *Am. Nat.* 106, 683–718.
* Slatkin, M. (1979). Frequency- and density-dependent selection on a quantitative character.
  *Genetics* 93, 755–771.
-/

open Matrix MeasureTheory
open scoped NNReal

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ## Competition among trait vectors -/

/-- The competition that an individual with traits `x` feels in the population `μ`, a distribution
    of trait vectors whose total mass is the number of individuals. An individual with the same
    traits counts for `1`, and others for less as their traits differ, over the width `A`. -/
noncomputable def competition (A : Matrix D D ℝ) (μ : Measure (D → ℝ)) (x : D → ℝ) : ℝ :=
  ∫ y, gaussian A⁻¹ (x - y) ∂μ

/-- The number that individuals with traits `x` reach alone: `K₀` at the optimum `0`, declining away
    from it over the width `K`. -/
noncomputable def carryingCapacity (K₀ : ℝ≥0) (K : Matrix D D ℝ) (x : D → ℝ) : ℝ :=
  K₀ * gaussian K⁻¹ x

/-- The growth of an individual with traits `x` in the population `μ`, with logistic competition:
    `1 - competition / carrying capacity`. It is `0` when the individual just replaces itself. -/
noncomputable def growthIn (K₀ : ℝ≥0) (K A : Matrix D D ℝ) (μ : Measure (D → ℝ)) (x : D → ℝ) : ℝ :=
  1 - competition A μ x / carryingCapacity K₀ K x

/-- When competition is itself a Gaussian of width `C`, growth depends on the mismatches for the two
    widths. -/
private theorem growthIn_of_competition {K₀ : ℝ≥0} {K A C : Matrix D D ℝ} {μ : Measure (D → ℝ)}
    {c : ℝ} {x : D → ℝ} (h : competition A μ x = c * gaussian C⁻¹ x) :
    growthIn K₀ K A μ x = 1 - c / K₀ * Real.exp (mismatch K⁻¹ x - mismatch C⁻¹ x) := by
  rw [growthIn, h, carryingCapacity, mul_div_mul_comm, gaussian, gaussian, ← Real.exp_sub,
    neg_sub_neg]

/-! ## Clones: the fitness minimum of adaptive dynamics -/

/-- The growth of an individual among `N` clones that all carry the optimal traits. -/
theorem growthIn_clones (K₀ N : ℝ≥0) (K A : Matrix D D ℝ) (x : D → ℝ) :
    growthIn K₀ K A (N • Measure.dirac 0) x =
      1 - N / K₀ * Real.exp (mismatch K⁻¹ x - mismatch A⁻¹ x) := by
  refine growthIn_of_competition ?_
  rw [competition, integral_smul_nnreal_measure, integral_dirac, sub_zero, NNReal.smul_def,
    smul_eq_mul]

/-- **The fitness minimum of adaptive dynamics.** Among clones that all carry the optimal traits, at
    their carrying capacity, an individual with traits `x` grows exactly when competition is
    narrower than the carrying capacity in the direction of `x`. -/
theorem growthIn_clones_pos_iff {K₀ : ℝ≥0} (hK₀ : K₀ ≠ 0) (K A : Matrix D D ℝ) (x : D → ℝ) :
    0 < growthIn K₀ K A (K₀ • Measure.dirac 0) x ↔ mismatch K⁻¹ x < mismatch A⁻¹ x := by
  rw [growthIn_clones, div_self (NNReal.coe_ne_zero.mpr hK₀), one_mul, sub_pos,
    Real.exp_lt_one_iff, sub_neg]

/-- When competition is narrower than the carrying capacity in every direction, every other trait
    vector grows among the clones. -/
theorem growthIn_clones_pos {K₀ : ℝ≥0} (hK₀ : K₀ ≠ 0) {K A : Matrix D D ℝ} (hA : A.PosDef)
    (hK : K.PosDef) (h : (K - A).PosDef) {x : D → ℝ} (hx : x ≠ 0) :
    0 < growthIn K₀ K A (K₀ • Measure.dirac 0) x :=
  (growthIn_clones_pos_iff hK₀ K A x).mpr (mismatch_inv_lt hA hK h hx)

/-! ## Standing variation -/

section Normal

variable {F : Type*} [Fintype F] [DecidableEq F] {K₀ N : ℝ≥0} {K A : Matrix D D ℝ}

/-- **Growth among varying individuals.** In a population of `N` individuals whose traits are
    normally distributed around the optimum with covariance matrix `M Mᵀ`, competition is felt over
    the width `A + M Mᵀ`. -/
theorem growthIn_normal (hA : A.PosDef) (K₀ N : ℝ≥0) (K : Matrix D D ℝ) (M : Matrix D F ℝ)
    (x : D → ℝ) :
    growthIn K₀ K A (N • normalTraits M) x =
      1 - N * √(A.det / (A + M * Mᵀ).det) / K₀ *
        Real.exp (mismatch K⁻¹ x - mismatch (A + M * Mᵀ)⁻¹ x) := by
  refine growthIn_of_competition ?_
  rw [competition, integral_smul_nnreal_measure, integral_gaussian_normalTraits hA,
    NNReal.smul_def, smul_eq_mul, mul_assoc]

/-- **Selection between two trait vectors** in a population with normally distributed traits. With
    `x = 0`, the mean, individuals with traits `y` grow faster exactly when
    `mismatch K⁻¹ y < mismatch (A + M Mᵀ)⁻¹ y`: the mean is a fitness minimum in the directions in
    which competition, widened by variation, is narrower than the carrying capacity. -/
theorem growthIn_normal_lt_iff (hA : A.PosDef) (hK₀ : K₀ ≠ 0) (hN : N ≠ 0) (K : Matrix D D ℝ)
    (M : Matrix D F ℝ) (x y : D → ℝ) :
    growthIn K₀ K A (N • normalTraits M) x < growthIn K₀ K A (N • normalTraits M) y ↔
      mismatch K⁻¹ y - mismatch (A + M * Mᵀ)⁻¹ y < mismatch K⁻¹ x - mismatch (A + M * Mᵀ)⁻¹ x := by
  have hc : 0 < N * √(A.det / (A + M * Mᵀ).det) / K₀ :=
    div_pos (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN))
      (Real.sqrt_pos.mpr (div_pos hA.det_pos (posDef_add_mul_transpose hA M).det_pos)))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK₀))
  rw [growthIn_normal hA, growthIn_normal hA, sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ hc,
    Real.exp_lt_exp]

/-- **Variation fills the fitness minimum.** When variation widens competition to the width of the
    carrying capacity, every trait vector has the same growth: there is no fitness minimum, and no
    selection at all. -/
theorem growthIn_normal_flat (hA : A.PosDef) (K₀ N : ℝ≥0) {M : Matrix D F ℝ}
    (h : A + M * Mᵀ = K) (x : D → ℝ) :
    growthIn K₀ K A (N • normalTraits M) x = 1 - N * √(A.det / K.det) / K₀ := by
  rw [growthIn_normal hA, h, sub_self, Real.exp_zero, mul_one]

/-- **Variation fills every fitness minimum.** Whatever the width of competition `A` and that of the
    carrying capacity `K`, there is a population with normally distributed traits, around the
    optimum, in which every individual replaces itself and no individual with other traits grows.
    Its individuals differ from the mean only in directions in which selection is disruptive among
    clones. -/
theorem exists_normal_equilibrium (hA : A.PosDef) (hK : K.PosDef) (hK₀ : K₀ ≠ 0) :
    ∃ (M : Matrix D D ℝ) (N : ℝ≥0), N ≠ 0 ∧
      (∀ u, growthIn K₀ K A (N • normalTraits M) (M *ᵥ u) = 0) ∧
      (∀ x, growthIn K₀ K A (N • normalTraits M) x ≤ 0) ∧
      ∀ u, M *ᵥ u ≠ 0 → mismatch K⁻¹ (M *ᵥ u) < mismatch A⁻¹ (M *ᵥ u) := by
  -- Along the axes that the two widths have in common, variation fills what competition lacks.
  obtain ⟨T, k, hT, hk, hAT, hKT⟩ := exists_common_axes hA hK
  have hU := hT.isUnit
  obtain ⟨v, hv⟩ : ∃ v : D → ℝ, v = fun d => √(max (k d) 1 - 1) := ⟨_, rfl⟩
  have hvv : ∀ d, v d * v d = max (k d) 1 - 1 := fun d => by
    rw [hv]
    exact Real.mul_self_sqrt (sub_nonneg.mpr (le_max_right _ _))
  have hc : ∀ d, 0 < max (k d) 1 := fun d => one_pos.trans_le (le_max_right _ _)
  have hC : A + T * diagonal v * (T * diagonal v)ᵀ =
      T * diagonal (fun d => max (k d) 1) * Tᵀ := by
    have h : (1 : Matrix D D ℝ) + diagonal v * diagonal v = diagonal fun d => max (k d) 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
      exact congrArg diagonal (funext fun d => by rw [hvv]; ring)
    rw [transpose_mul, diagonal_transpose, hAT, ← h, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  -- The coordinates of an individual along these axes.
  have hcoord : ∀ u d, (T⁻¹ *ᵥ ((T * diagonal v) *ᵥ u)) d = v d * u d := fun u d => by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.one_mul, mulVec_diagonal]
  have hA' : ∀ x, mismatch A⁻¹ x = (∑ d, (T⁻¹ *ᵥ x) d ^ 2 / 1) / 2 := fun x => by
    rw [← mismatch_inv_axes T (fun _ => one_pos), hAT, diagonal_one, Matrix.mul_one]
  have hrat : 0 < A.det / (A + T * diagonal v * (T * diagonal v)ᵀ).det :=
    div_pos hA.det_pos (posDef_add_mul_transpose hA _).det_pos
  obtain ⟨c, hcdef⟩ :
      ∃ c, c = √(A.det / (A + T * diagonal v * (T * diagonal v)ᵀ).det) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcdef]; exact Real.sqrt_pos.mpr hrat
  have hK₀' : 0 < (K₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK₀)
  -- Growth, for the number at which the mean replaces itself.
  have hgrowth : ∀ x, growthIn K₀ K A
      ((K₀ / c : ℝ).toNNReal • normalTraits (T * diagonal v)) x =
        1 - Real.exp ((∑ d, (T⁻¹ *ᵥ x) d ^ 2 / k d) / 2 -
          (∑ d, (T⁻¹ *ᵥ x) d ^ 2 / max (k d) 1) / 2) := fun x => by
    rw [growthIn_normal hA, ← hcdef, hC, ← mismatch_inv_axes T hc, ← mismatch_inv_axes T hk,
      ← hKT, Real.coe_toNNReal _ (div_pos hK₀' hcpos).le, div_mul_cancel₀ _ hcpos.ne',
      div_self hK₀'.ne', one_mul]
  refine ⟨T * diagonal v, (K₀ / c : ℝ).toNNReal, (Real.toNNReal_pos.mpr (div_pos hK₀' hcpos)).ne',
    fun u => ?_, fun x => ?_, fun u hu => ?_⟩
  · -- Someone that varies along an axis does so where the two widths are equal.
    have hterm : ∀ d, (v d * u d) ^ 2 / k d = (v d * u d) ^ 2 / max (k d) 1 := fun d => by
      rcases le_total (k d) 1 with h | h
      · have : v d = 0 := by
          have := hvv d
          rw [max_eq_right h, sub_self] at this
          exact mul_self_eq_zero.mp this
        rw [this]
        simp
      · rw [max_eq_left h]
    rw [hgrowth]
    simp only [hcoord, hterm, sub_self, Real.exp_zero]
  · rw [hgrowth, sub_nonpos, Real.one_le_exp_iff, sub_nonneg]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => ?_) zero_le_two
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hk d) (le_max_left _ _)
  · have hne : ∃ d, v d * u d ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hu ?_
      rw [← mulVec_mulVec, show diagonal v *ᵥ u = 0 from
        funext fun d => (mulVec_diagonal v u d).trans (hall d), mulVec_zero]
    obtain ⟨d₀, hd₀⟩ := hne
    have hk1 : ∀ d, v d * u d ≠ 0 → 1 < k d := fun d hd => by
      by_contra hle
      have := hvv d
      rw [max_eq_right (not_lt.mp hle), sub_self] at this
      exact hd (by rw [mul_self_eq_zero.mp this, zero_mul])
    rw [hA', hKT, mismatch_inv_axes T hk]
    simp only [hcoord]
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun d _ => ?_)
      ⟨d₀, Finset.mem_univ _, ?_⟩) two_pos
    · by_cases hd : v d * u d = 0
      · simp [hd]
      · exact div_le_div_of_nonneg_left (sq_nonneg _) one_pos (hk1 d hd).le
    · exact div_lt_div_of_pos_left (by positivity) one_pos (hk1 d₀ hd₀)

end Normal

/-! ## Mating -/

section Mating

variable {F E : Type*} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]

/-- What the traits of an offspring depend on, when the traits of the population depend on normal
    factors by `M`: the factors of its two parents, drawn independently in the population, each
    passing half of its traits, and those of segregation, which act by `Q`. -/
noncomputable def offspringFactors (M : Matrix D F ℝ) (Q : Matrix D E ℝ) :
    Matrix D ((F ⊕ F) ⊕ E) ℝ :=
  fromCols (fromCols ((1 / 2 : ℝ) • M) ((1 / 2 : ℝ) • M)) Q

omit [Fintype D] [DecidableEq D] [DecidableEq F] [DecidableEq E] in
/-- An offspring has the mean traits of its parents, plus what segregation adds. -/
theorem offspringFactors_mulVec (M : Matrix D F ℝ) (Q : Matrix D E ℝ) (u v : F → ℝ) (s : E → ℝ) :
    offspringFactors M Q *ᵥ Sum.elim (Sum.elim u v) s =
      (1 / 2 : ℝ) • (M *ᵥ u + M *ᵥ v) + Q *ᵥ s := by
  simp only [offspringFactors, fromCols_mulVec_sumElim, smul_mulVec, smul_add]

omit [Fintype D] [DecidableEq D] [DecidableEq F] [DecidableEq E] in
/-- **Mating halves the covariance, and segregation adds its own.** -/
theorem offspringFactors_covariance (M : Matrix D F ℝ) (Q : Matrix D E ℝ) :
    offspringFactors M Q * (offspringFactors M Q)ᵀ = (1 / 2 : ℝ) • (M * Mᵀ) + Q * Qᵀ := by
  rw [offspringFactors, transpose_fromCols, transpose_fromCols, fromCols_mul_fromRows,
    fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← add_smul]
  norm_num

/-- **Mating keeps the distribution** of normal traits, whatever their number and their
    covariances, when the covariance matrix of segregation is half that of the parents. -/
theorem normalTraits_offspring {M : Matrix D F ℝ} {Q : Matrix D E ℝ}
    (h : Q * Qᵀ = (1 / 2 : ℝ) • (M * Mᵀ)) : normalTraits (offspringFactors M Q) = normalTraits M :=
  normalTraits_eq_of_covariance_eq (by
    rw [offspringFactors_covariance, h, ← add_smul]
    norm_num)

end Mating

/-! ## The same competition in an environment -/

section InEnvironment

variable {S K P : Type*}

/-- The others of an environment as a population of trait vectors, each counted with the probability
    that it is alive. -/
noncomputable def Environment.traits (e : Environment S K P D) : Measure (D → ℝ) :=
  (e.others.map fun o => ENNReal.ofReal o.2.1 • Measure.dirac o.2.2).sum

/-- The competition that an individual feels in its environment sums over the others, each counted
    with the probability that it is alive. -/
theorem competition_traits (A : Matrix D D ℝ) {e : Environment S K P D}
    (h : ∀ o ∈ e.others, 0 ≤ o.2.1) (x : D → ℝ) :
    competition A e.traits x = (e.others.map fun o => o.2.1 * gaussian A⁻¹ (x - o.2.2)).sum := by
  obtain ⟨g, hg⟩ : ∃ g : (D → ℝ) → ℝ, g = fun y => gaussian A⁻¹ (x - y) := ⟨_, rfl⟩
  -- By adding the others one at a time.
  have hsum : ∀ m : Multiset (S × ℝ × (D → ℝ)), (∀ o ∈ m, 0 ≤ o.2.1) →
      Integrable g (m.map fun o => ENNReal.ofReal o.2.1 • Measure.dirac o.2.2).sum ∧
        ∫ y, g y ∂(m.map fun o => ENNReal.ofReal o.2.1 • Measure.dirac o.2.2).sum =
          (m.map fun o => o.2.1 * g o.2.2).sum := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons o m ih =>
      intro hm
      obtain ⟨hint, heq⟩ := ih fun o' ho' => hm o' (Multiset.mem_cons_of_mem ho')
      have hdirac : Integrable g (ENNReal.ofReal o.2.1 • Measure.dirac o.2.2) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine ⟨hdirac.add_measure hint, ?_⟩
      rw [integral_add_measure hdirac hint, heq, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (hm o (Multiset.mem_cons_self o m)), smul_eq_mul]
  have := (hsum e.others h).2
  rw [hg] at this
  exact this

end InEnvironment
