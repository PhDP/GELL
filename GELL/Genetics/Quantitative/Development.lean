module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Contracting
public import GELL.Genetics.Quantitative.Multivariate

@[expose] public section

/-!
# Development

How genomes become vectors of traits. An individual develops its traits from its genome in the
environment it experiences: the abiotic conditions, through plasticity, and the traits of the
other individuals, through interacting phenotypes. Since the others develop too, the trait
vectors of a population are a fixed point of development, a *developmental equilibrium*
(`IsDevelopmentalEquilibrium`). Genomes and environments enter through the developmental map
(`DevelopmentalMap`), so this file applies to any genome and any environment. The developmental
equilibria, reaction norms and interacting phenotypes stand on their own; `GELL.Ecology` uses
development in time (`GELL.Mathematics.Delay`), through which a delay makes the past determine an
ecosystem (`Ecosystem.eq_of_isDevelopedBy_of_respondsWithDelay`).

Treating traits as a fixed point assumes that development settles before traits act on fitness.
There may be no equilibrium or many. There is exactly one when development is a contraction, and
repeated rounds of development then converge to it (Banach 1922), or when development ignores
traits.

**Development in time.** With explicit time, development maps trajectories to trajectories, and a
delay makes the past determine the trajectory: see `GELL.Mathematics.Delay`.

**Reaction norms.** A linear reaction norm `z = b + B a` responds to abiotic variables `a : K → ℝ`
through the plasticity matrix `B`. When genotypes and environments are uncorrelated,
`P = G + B P_a Bᵀ`: the variance of the environments enters `P` through plasticity (Via & Lande
1985).

**Interacting phenotypes.** In the linear model of Moore, Brodie & Wolf (1997), individual `i`
develops `zᵢ = cᵢ + Ψ z̄₋ᵢ`: its own value `cᵢ`, from its genome and abiotic conditions, plus its
response `Ψ` to the mean trait vector of the others. In a population of `n ≥ 2` individuals, the
equilibrium is unique when `1 - Ψ` and `1 + Ψ/(n - 1)` are invertible. Then:
* the mean trait vector is `z̄ = (1 - Ψ)⁻¹ c̄`, so interactions multiply any change of `c̄`, as
  by selection, by `(1 - Ψ)⁻¹` (the social multiplier);
* `P = M P_c Mᵀ` with `M = (1 + Ψ/(n - 1))⁻¹`, the inverse of the `deviationMatrix`, which tends to
  `1` in large populations (`tendsto_inv_deviationMatrix`): there, interactions move the mean and
  leave the variances as they are.

With a linear reaction norm for `c`, the two combine:
`P = M (G + B P_a Bᵀ) Mᵀ`, the variance from genes, from abiotic conditions, and from the others.

## References

* Banach, S. (1922). Sur les opérations dans les ensembles abstraits et leur application aux
  équations intégrales. *Fund. Math.* 3, 133–181.
* Moore, A. J., Brodie, E. D. III & Wolf, J. B. (1997). Interacting phenotypes and the
  evolutionary process: I. Direct and indirect genetic effects of social interactions.
  *Evolution* 51, 1352–1362.
* Via, S. & Lande, R. (1985). Genotype-environment interaction and the evolution of phenotypic
  plasticity. *Evolution* 39, 505–522.
-/

open Matrix

variable {ι D : Type*}

/-! ## Developmental equilibria -/

/-- A developmental map for a population `ι` with traits `D`: the trait vector each individual
    develops when the population has trait vectors `z`. Genomes and environments are fixed inside
    the map. -/
abbrev DevelopmentalMap (ι D : Type*) := (ι → D → ℝ) → ι → D → ℝ

/-- A developmental equilibrium: trait vectors that development reproduces, a fixed point of the
    developmental map. -/
def IsDevelopmentalEquilibrium (Φ : DevelopmentalMap ι D) (z : ι → D → ℝ) : Prop :=
  Φ z = z

/-- An equilibrium is a trait assignment that development reproduces for every individual. -/
theorem isDevelopmentalEquilibrium_iff {Φ : DevelopmentalMap ι D} {z : ι → D → ℝ} :
    IsDevelopmentalEquilibrium Φ z ↔ ∀ i, Φ z i = z i :=
  funext_iff

/-- When development is a contraction, as when traits respond weakly enough to those of the
    others, there is exactly one developmental equilibrium (Banach 1922). -/
theorem existsUnique_developmentalEquilibrium [Fintype ι] [Fintype D] {Φ : DevelopmentalMap ι D}
    {K : NNReal} (h : ContractingWith K Φ) : ∃! z, IsDevelopmentalEquilibrium Φ z :=
  ⟨ContractingWith.fixedPoint _ h, h.fixedPoint_isFixedPt, fun _ hz => h.fixedPoint_unique hz⟩

/-- ...and repeated rounds of development converge to it from any trait vectors. -/
theorem tendsto_iterate_developmentalMap [Fintype ι] [Fintype D] {Φ : DevelopmentalMap ι D}
    {K : NNReal} (h : ContractingWith K Φ) (z₀ : ι → D → ℝ) :
    Filter.Tendsto (fun n => Φ^[n] z₀) Filter.atTop (nhds (ContractingWith.fixedPoint _ h)) :=
  h.tendsto_iterate_fixedPoint z₀

/-- Development that ignores traits: what each individual develops does not depend on the trait
    vectors of the population, as when it responds to the abiotic conditions and to which
    individuals are present, but not to their traits. -/
def IgnoresTraits (Φ : DevelopmentalMap ι D) : Prop :=
  ∀ z z', Φ z = Φ z'

/-- When development ignores traits, genomes and environments determine the trait vectors: there
    is exactly one developmental equilibrium. -/
theorem existsUnique_developmentalEquilibrium_of_ignoresTraits {Φ : DevelopmentalMap ι D}
    (h : IgnoresTraits Φ) : ∃! z, IsDevelopmentalEquilibrium Φ z :=
  ⟨Φ 0, h _ _, fun z hz => hz.symm.trans (h z 0)⟩

/-- Development that responds to the traits of the others can have no equilibrium: two
    individuals that each develop every trait one unit above the other's. -/
theorem developmentalEquilibrium_may_not_exist (d₀ : D) :
    ∃ Φ : DevelopmentalMap (Fin 2) D, ¬ ∃ z, IsDevelopmentalEquilibrium Φ z := by
  refine ⟨fun z i d => (∑ j, z j d) - z i d + 1, ?_⟩
  rintro ⟨z, hz⟩
  have h0 := congrFun (congrFun hz 0) d₀
  have h1 := congrFun (congrFun hz 1) d₀
  simp only [Fin.sum_univ_two] at h0 h1
  linarith

/-- ...or many: two individuals that each develop the other's traits are at equilibrium whenever
    they share a trait vector, whichever it is. -/
theorem developmentalEquilibrium_may_not_be_unique :
    ∃ Φ : DevelopmentalMap (Fin 2) D, ∀ v : D → ℝ, IsDevelopmentalEquilibrium Φ fun _ => v :=
  ⟨fun z i d => (∑ j, z j d) - z i d, fun v => funext fun i => funext fun d => by
    show (∑ _j : Fin 2, v d) - v d = v d
    rw [Fin.sum_univ_two]
    ring⟩

/-! ## Reaction norms -/

section ReactionNorm

variable {K : Type*} [Fintype ι] [Fintype K]

/-- A linear reaction norm: in abiotic conditions `a : K → ℝ`, the trait vector `b + B a`, where
    `B d k` is the response of trait `d` to abiotic variable `k`, its plasticity. -/
def linearReactionNorm (b : D → ℝ) (B : Matrix D K ℝ) (a : K → ℝ) : D → ℝ :=
  b + B *ᵥ a

/-- The mean trait vector of linear reaction norms is the reaction norm of the means:
    `z̄ = b̄ + B ā`. -/
theorem meanVec_linearReactionNorm (b : ι → D → ℝ) (B : Matrix D K ℝ) (a : ι → K → ℝ) :
    meanVec (fun i => linearReactionNorm (b i) B (a i)) = meanVec b + B *ᵥ meanVec a := by
  rw [← meanVec_mulVec, ← meanVec_add]
  rfl

/-- Without correlation between genotypes and environments, linear reaction norms have
    `P = G + B P_a Bᵀ`: the variance of the abiotic conditions enters `P` through plasticity
    (Via & Lande 1985). Here `b` holds the intercept of each individual's genotype and `a` the
    abiotic conditions it experiences. -/
theorem phenotypicMatrix_linearReactionNorm (b : ι → D → ℝ) (B : Matrix D K ℝ) (a : ι → K → ℝ)
    (h : ∀ d k, Cov[fun i => b i d, fun i => a i k] = 0) :
    phenotypicMatrix (fun i => linearReactionNorm (b i) B (a i)) =
      phenotypicMatrix b + B * phenotypicMatrix a * Bᵀ := by
  have hsplit : (fun i => linearReactionNorm (b i) B (a i)) = b + fun i => B *ᵥ a i := by
    funext i
    simp [linearReactionNorm]
  have hC : ∀ d₁ d₂, Cov[fun i => b i d₁, fun i => (B *ᵥ a i) d₂] = 0 := fun d₁ d₂ => by
    change Cov[fun i => b i d₁, fun i => ∑ k, B d₂ k * a i k] = 0
    rw [Cov_linearCombination]
    simp [h]
  rw [hsplit, phenotypicMatrix_add_of_uncorrelated b _ hC]
  exact congrArg (geneticMatrix b + ·) (covMatrix_mulVec B B a a)

end ReactionNorm

/-! ## Interacting phenotypes -/

section Interacting

variable [Fintype ι] [Fintype D]

/-- The mean trait vector of the others, `z̄₋ᵢ = (∑ⱼ zⱼ - zᵢ)/(n - 1)`. An individual alone has no
    others, and the value is then `0` (`othersMean_of_subsingleton`): in `socialMap`, it develops
    its own value. -/
noncomputable def othersMean (z : ι → D → ℝ) (i : ι) : D → ℝ :=
  fun d => ((∑ j, z j d) - z i d) / (Fintype.card ι - 1)

omit [Fintype D] in
/-- An individual alone has no others: their mean trait vector is `0`. -/
theorem othersMean_of_subsingleton [Subsingleton ι] (z : ι → D → ℝ) (i : ι) :
    othersMean z i = 0 := by
  funext d
  have h : ∑ j, z j d = z i d := Fintype.sum_subsingleton (fun j => z j d) i
  rw [othersMean, h, sub_self, zero_div, Pi.zero_apply]

/-- Linear interacting phenotypes (Moore, Brodie & Wolf 1997): individual `i` develops
    `cᵢ + Ψ z̄₋ᵢ`, its own value `cᵢ` (from its genome and abiotic conditions) plus its response
    to the mean trait vector of the others, where `Ψ d d'` is the effect of the others' trait `d'`
    on trait `d`. -/
noncomputable def socialMap (c : ι → D → ℝ) (Ψ : Matrix D D ℝ) : DevelopmentalMap ι D :=
  fun z i => c i + Ψ *ᵥ othersMean z i

/-- **The response to the others' mean is a contraction when its effects are small.** When the
    effects of the others' traits on each trait sum, in magnitude, to at most `r`, two states of a
    population whose individuals differ by at most `B` develop into states that differ by at most
    `r * B`. -/
theorem dist_socialMap_le (hn : 2 ≤ Fintype.card ι) {c : ι → D → ℝ} {Ψ : Matrix D D ℝ} {r B : ℝ}
    (hr : 0 ≤ r) (hΨ : ∀ d, ∑ d', |Ψ d d'| ≤ r) {z z' : ι → D → ℝ} (hB : 0 ≤ B)
    (h : ∀ j, dist (z j) (z' j) ≤ B) (i : ι) :
    dist (socialMap c Ψ z i) (socialMap c Ψ z' i) ≤ r * B := by
  classical
  have hn1 : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  -- The means of the others differ by at most `B`.
  have hmean : ∀ d, |othersMean z i d - othersMean z' i d| ≤ B := fun d => by
    have hsum : othersMean z i d - othersMean z' i d =
        (∑ j ∈ Finset.univ.erase i, (z j d - z' j d)) / (Fintype.card ι - 1) := by
      rw [othersMean, othersMean, ← sub_div, Finset.sum_erase_eq_sub (Finset.mem_univ i),
        Finset.sum_sub_distrib]
      ring
    rw [hsum, abs_div, abs_of_pos hn1, div_le_iff₀ hn1]
    calc |∑ j ∈ Finset.univ.erase i, (z j d - z' j d)|
        ≤ ∑ _j ∈ Finset.univ.erase i, B := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => (dist_le_pi_dist (z j) (z' j) d).trans (h j))
      _ = B * (Fintype.card ι - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  refine (dist_pi_le_iff (mul_nonneg hr hB)).mpr fun d => ?_
  rw [Real.dist_eq]
  calc |socialMap c Ψ z i d - socialMap c Ψ z' i d|
      = |∑ d', Ψ d d' * (othersMean z i d' - othersMean z' i d')| := by
        simp only [socialMap, Pi.add_apply, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        rw [add_sub_add_left_eq_sub]
    _ ≤ ∑ d', |Ψ d d'| * B := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun d' _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmean d') (abs_nonneg _))
    _ ≤ r * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hΨ d) hB

variable [Nonempty ι]

omit [Fintype D] in
/-- The others' mean trait vector is the population's, moved away from oneself:
    `z̄₋ᵢ = z̄ - (zᵢ - z̄)/(n - 1)`. -/
theorem othersMean_eq (hn : 2 ≤ Fintype.card ι) (z : ι → D → ℝ) (i : ι) :
    othersMean z i = meanVec z - ((Fintype.card ι : ℝ) - 1)⁻¹ • (z i - meanVec z) := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  funext d
  simp only [othersMean, meanVec, 𝔼_eq_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype D] in
/-- The mean of the others' means is the mean of the population. -/
theorem meanVec_othersMean (hn : 2 ≤ Fintype.card ι) (z : ι → D → ℝ) :
    meanVec (othersMean z) = meanVec z := by
  have h : othersMean z = fun i => meanVec z - ((Fintype.card ι : ℝ) - 1)⁻¹ • (z i - meanVec z) :=
    funext (othersMean_eq hn z)
  rw [h, meanVec_sub, meanVec_const]
  have h0 : meanVec (fun i => ((Fintype.card ι : ℝ) - 1)⁻¹ • (z i - meanVec z)) = 0 := by
    funext d
    simp only [meanVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    rw [𝔼_const_mul, 𝔼_sub_const, sub_self, mul_zero]
  rw [h0, sub_zero]

variable {c : ι → D → ℝ} {Ψ : Matrix D D ℝ} {z : ι → D → ℝ} [DecidableEq D]

omit [Fintype D] in
variable (ι) in
/-- The matrix `1 + Ψ/(n - 1)` that takes the deviation of an individual from the mean, at the
    equilibrium of linear interacting phenotypes, to the deviation of its own value
    (`deviation_socialEquilibrium`). It differs from `1` because an individual is not among its own
    others: they are, on average, on the other side of the mean. -/
noncomputable def deviationMatrix (Ψ : Matrix D D ℝ) : Matrix D D ℝ :=
  1 + ((Fintype.card ι : ℝ) - 1)⁻¹ • Ψ

/-- **In large populations, interactions leave deviations as they are**: the inverse of the
    `deviationMatrix` tends to `1` as the number of individuals grows. -/
theorem tendsto_inv_deviationMatrix (Ψ : Matrix D D ℝ) :
    Filter.Tendsto (fun n : ℕ => (deviationMatrix (Fin n) Ψ)⁻¹) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ => ((Fintype.card (Fin n) : ℝ) - 1)⁻¹) Filter.atTop
      (nhds 0) := by
    simp only [Fintype.card_fin]
    exact Filter.Tendsto.inv_tendsto_atTop
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hM : Filter.Tendsto (fun n : ℕ => deviationMatrix (Fin n) Ψ) Filter.atTop (nhds 1) := by
    unfold deviationMatrix
    have h := (tendsto_const_nhds (x := (1 : Matrix D D ℝ))).add (h0.smul_const Ψ)
    rwa [zero_smul, add_zero] at h
  have hdet : Filter.Tendsto (fun n : ℕ => (deviationMatrix (Fin n) Ψ).det) Filter.atTop
      (nhds 1) := by
    have h := ((continuous_id.matrix_det (R := ℝ)).tendsto (1 : Matrix D D ℝ)).comp hM
    rwa [id, det_one] at h
  have hadj : Filter.Tendsto (fun n : ℕ => (deviationMatrix (Fin n) Ψ).adjugate) Filter.atTop
      (nhds 1) := by
    have h := ((continuous_id.matrix_adjugate (R := ℝ)).tendsto (1 : Matrix D D ℝ)).comp hM
    rwa [id, adjugate_one] at h
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  simpa using (hdet.inv₀ one_ne_zero).smul hadj

/-- At an equilibrium of linear interacting phenotypes, the mean trait vector solves
    `(1 - Ψ) z̄ = c̄`. -/
theorem meanVec_socialEquilibrium (hn : 2 ≤ Fintype.card ι)
    (h : IsDevelopmentalEquilibrium (socialMap c Ψ) z) : (1 - Ψ) *ᵥ meanVec z = meanVec c := by
  have hz : z = fun i => c i + Ψ *ᵥ othersMean z i := h.symm
  have hm : meanVec z = meanVec c + Ψ *ᵥ meanVec z := by
    conv_lhs => rw [hz]
    rw [meanVec_add, meanVec_mulVec, meanVec_othersMean hn]
  rw [sub_mulVec, one_mulVec]
  exact sub_eq_of_eq_add hm

/-- ...and each individual deviates from the mean as `(1 + Ψ/(n - 1)) (zᵢ - z̄) = cᵢ - c̄`. -/
theorem deviation_socialEquilibrium (hn : 2 ≤ Fintype.card ι)
    (h : IsDevelopmentalEquilibrium (socialMap c Ψ) z) (i : ι) :
    deviationMatrix ι Ψ *ᵥ (z i - meanVec z) = c i - meanVec c := by
  have hci : c i = z i - Ψ *ᵥ othersMean z i := eq_sub_of_add_eq (congrFun h i)
  have hm : meanVec c = meanVec z - Ψ *ᵥ meanVec z := by
    rw [← meanVec_socialEquilibrium hn h, sub_mulVec, one_mulVec]
  rw [hci, hm, othersMean_eq hn]
  simp only [deviationMatrix, add_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul]
  module

/-- Solving `A v = w` for invertible `A`. -/
theorem eq_nonsing_inv_mulVec {A : Matrix D D ℝ} (hA : IsUnit A.det) {v w : D → ℝ}
    (h : A *ᵥ v = w) : v = A⁻¹ *ᵥ w := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]

/-- The equilibrium of linear interacting phenotypes:
    `zᵢ = (1 - Ψ)⁻¹ c̄ + (1 + Ψ/(n - 1))⁻¹ (cᵢ - c̄)`. -/
noncomputable def socialEquilibrium (c : ι → D → ℝ) (Ψ : Matrix D D ℝ) : ι → D → ℝ :=
  fun i => (1 - Ψ)⁻¹ *ᵥ meanVec c +
    (deviationMatrix ι Ψ)⁻¹ *ᵥ (c i - meanVec c)

/-- Every equilibrium is `socialEquilibrium c Ψ` when `1 - Ψ` and `1 + Ψ/(n - 1)` are
    invertible. -/
theorem eq_socialEquilibrium (hn : 2 ≤ Fintype.card ι) (h₁ : IsUnit (1 - Ψ).det)
    (h₂ : IsUnit (deviationMatrix ι Ψ).det)
    (h : IsDevelopmentalEquilibrium (socialMap c Ψ) z) : z = socialEquilibrium c Ψ := by
  have hmean := eq_nonsing_inv_mulVec h₁ (meanVec_socialEquilibrium hn h)
  funext i
  have hdev := eq_nonsing_inv_mulVec h₂ (deviation_socialEquilibrium hn h i)
  simp only [socialEquilibrium]
  rw [← hmean, ← hdev]
  abel

/-- The mean trait vector at the social equilibrium is `(1 - Ψ)⁻¹ c̄`. -/
theorem meanVec_socialEquilibrium_eq :
    meanVec (socialEquilibrium c Ψ) = (1 - Ψ)⁻¹ *ᵥ meanVec c := by
  unfold socialEquilibrium
  rw [meanVec_add, meanVec_const, meanVec_mulVec, meanVec_sub, meanVec_const, sub_self,
    mulVec_zero, add_zero]

/-- `socialEquilibrium c Ψ` is an equilibrium when `1 - Ψ` and `1 + Ψ/(n - 1)` are invertible. -/
theorem isDevelopmentalEquilibrium_socialEquilibrium (hn : 2 ≤ Fintype.card ι)
    (h₁ : IsUnit (1 - Ψ).det) (h₂ : IsUnit (deviationMatrix ι Ψ).det) :
    IsDevelopmentalEquilibrium (socialMap c Ψ) (socialEquilibrium c Ψ) := by
  have hQ : Ψ * (1 - Ψ)⁻¹ = (1 - Ψ)⁻¹ - 1 := by
    have := mul_nonsing_inv (1 - Ψ) h₁
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at this
    rw [eq_sub_iff_add_eq, add_comm]
    exact this.symm
  have hM : ((Fintype.card ι : ℝ) - 1)⁻¹ • (Ψ * (deviationMatrix ι Ψ)⁻¹) =
      1 - (deviationMatrix ι Ψ)⁻¹ := by
    have := mul_nonsing_inv _ h₂
    nth_rewrite 1 [deviationMatrix] at this
    rw [add_mul, one_mul, smul_mul_assoc] at this
    rw [eq_sub_iff_add_eq, add_comm]
    exact this
  have hΨQ : ∀ v, Ψ *ᵥ ((1 - Ψ)⁻¹ *ᵥ v) = (1 - Ψ)⁻¹ *ᵥ v - v := fun v => by
    rw [mulVec_mulVec, hQ, sub_mulVec, one_mulVec]
  have hΨM : ∀ w, ((Fintype.card ι : ℝ) - 1)⁻¹ •
      (Ψ *ᵥ ((deviationMatrix ι Ψ)⁻¹ *ᵥ w)) =
        w - (deviationMatrix ι Ψ)⁻¹ *ᵥ w := fun w => by
    rw [mulVec_mulVec, ← smul_mulVec, hM, sub_mulVec, one_mulVec]
  funext i
  show c i + Ψ *ᵥ othersMean (socialEquilibrium c Ψ) i = socialEquilibrium c Ψ i
  rw [othersMean_eq hn, meanVec_socialEquilibrium_eq]
  simp only [socialEquilibrium, add_sub_cancel_left]
  rw [mulVec_sub, mulVec_smul, hΨQ, hΨM]
  abel

/-- Linear interacting phenotypes have exactly one equilibrium when `1 - Ψ` and `1 + Ψ/(n - 1)`
    are invertible. -/
theorem existsUnique_socialEquilibrium (hn : 2 ≤ Fintype.card ι) (h₁ : IsUnit (1 - Ψ).det)
    (h₂ : IsUnit (deviationMatrix ι Ψ).det) :
    ∃! z, IsDevelopmentalEquilibrium (socialMap c Ψ) z :=
  ⟨socialEquilibrium c Ψ, isDevelopmentalEquilibrium_socialEquilibrium hn h₁ h₂,
    fun _ hz => eq_socialEquilibrium hn h₁ h₂ hz⟩

/-- At the equilibrium, `P = M P_c Mᵀ` with `M = (1 + Ψ/(n - 1))⁻¹`: interactions rescale the
    variances by a factor that tends to `1` in large populations (`tendsto_inv_deviationMatrix`). -/
theorem phenotypicMatrix_socialEquilibrium (hn : 2 ≤ Fintype.card ι) (h₁ : IsUnit (1 - Ψ).det)
    (h₂ : IsUnit (deviationMatrix ι Ψ).det)
    (h : IsDevelopmentalEquilibrium (socialMap c Ψ) z) :
    phenotypicMatrix z = (deviationMatrix ι Ψ)⁻¹ * phenotypicMatrix c *
      ((deviationMatrix ι Ψ)⁻¹)ᵀ := by
  have hz : z = fun i => (deviationMatrix ι Ψ)⁻¹ *ᵥ c i +
      ((1 - Ψ)⁻¹ *ᵥ meanVec c - (deviationMatrix ι Ψ)⁻¹ *ᵥ meanVec c) := by
    rw [eq_socialEquilibrium hn h₁ h₂ h]
    funext i
    simp only [socialEquilibrium, mulVec_sub]
    abel
  rw [hz]
  exact phenotypicMatrix_linear _ _ c

/-- The social multiplier: when the own values change from `c` to `c'`, as by selection, the mean
    trait vector changes by `(1 - Ψ)⁻¹` times the change of their mean. -/
theorem meanVec_sub_socialEquilibrium (hn : 2 ≤ Fintype.card ι) (h₁ : IsUnit (1 - Ψ).det)
    {c' z' : ι → D → ℝ} (h : IsDevelopmentalEquilibrium (socialMap c Ψ) z)
    (h' : IsDevelopmentalEquilibrium (socialMap c' Ψ) z') :
    meanVec z' - meanVec z = (1 - Ψ)⁻¹ *ᵥ (meanVec c' - meanVec c) := by
  rw [mulVec_sub, ← eq_nonsing_inv_mulVec h₁ (meanVec_socialEquilibrium hn h),
    ← eq_nonsing_inv_mulVec h₁ (meanVec_socialEquilibrium hn h')]

/-- Genes, abiotic conditions and the others together: when each individual's own value is a
    linear reaction norm with intercepts uncorrelated with the abiotic conditions, the equilibrium
    has `P = M (G + B P_a Bᵀ) Mᵀ`. -/
theorem phenotypicMatrix_socialEquilibrium_linearReactionNorm {K : Type*} [Fintype K]
    (hn : 2 ≤ Fintype.card ι) (h₁ : IsUnit (1 - Ψ).det)
    (h₂ : IsUnit (deviationMatrix ι Ψ).det) (b : ι → D → ℝ) (B : Matrix D K ℝ)
    (a : ι → K → ℝ) (hba : ∀ d k, Cov[fun i => b i d, fun i => a i k] = 0)
    (h : IsDevelopmentalEquilibrium (socialMap (fun i => linearReactionNorm (b i) B (a i)) Ψ) z) :
    phenotypicMatrix z = (deviationMatrix ι Ψ)⁻¹ *
      (phenotypicMatrix b + B * phenotypicMatrix a * Bᵀ) *
        ((deviationMatrix ι Ψ)⁻¹)ᵀ := by
  rw [phenotypicMatrix_socialEquilibrium hn h₁ h₂ h, phenotypicMatrix_linearReactionNorm b B a hba]

end Interacting
