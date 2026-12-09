module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import GELL.Genetics.Genotype
public import GELL.Genetics.Population.AlleleFreq
public import GELL.Genetics.Quantitative.GeneticArchitecture
public import GELL.Mathematics.Frequencies

@[expose] public section

/-!
# Mendel's second law and two-locus linkage disequilibrium

Formalizes two-locus gamete (haplotype) frequencies, gametic linkage disequilibrium
`D(a, b) = P(a, b) - p₁(a) p₂(b)`, recombination with rate `r` under random mating
(Robbins 1918; Geiringer 1944; Gillespie 2004), and the diploid dosage covariance
`Cov[dose a, dose b] = 2 D(a, b)` linking linkage disequilibrium to multi-locus additive
variance (Bulmer 1971).

Unlike single-locus Hardy–Weinberg proportions—which are reached in one generation of random
mating—two-locus gametic phase equilibrium decays geometrically as `D_t = (1 - r)^t D_0`,
halving each generation even for unlinked loci obeying Mendel's second law (`r = 1/2`).

## References

* Bulmer, M. G. (1971). The effect of selection on genetic variability. *Am. Nat.* 105, 201–211.
* Geiringer, H. (1944). On the probability theory of linkage in Mendelian heredity.
  *Ann. Math. Stat.* 15, 25–57.
* Gillespie, J. H. (2004). *Population Genetics: A Concise Guide* (2nd ed.). Johns Hopkins
  University Press.
* Robbins, R. B. (1918). Some applications of mathematics to breeding problems III.
  *Genetics* 3, 375–389.
-/

variable {l₁ l₂ : Locus}

/-- A two-locus haplotype (gamete) frequency distribution across loci `l₁` and `l₂`. -/
abbrev TwoLocusFreq (l₁ l₂ : Locus) := FreqDist (Allele l₁ × Allele l₂)

namespace TwoLocusFreq

/-- Marginal allele-frequency distribution at locus `l₁`. -/
noncomputable def marginal₁ (P : TwoLocusFreq l₁ l₂) : AlleleFreq l₁ where
  freq a := ∑ b : Allele l₂, P.prob (a, b)
  nonneg a := Finset.sum_nonneg fun b _ => P.nonneg (a, b)
  total := by
    rw [← Fintype.sum_prod_type]
    exact P.total

/-- Marginal allele-frequency distribution at locus `l₂`. -/
noncomputable def marginal₂ (P : TwoLocusFreq l₁ l₂) : AlleleFreq l₂ where
  freq b := ∑ a : Allele l₁, P.prob (a, b)
  nonneg b := Finset.sum_nonneg fun a _ => P.nonneg (a, b)
  total := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact P.total

/-- Gametic linkage disequilibrium between allele `a` at `l₁` and allele `b` at `l₂`:
    `D(a, b) = P(a, b) - p₁(a) p₂(b)`. -/
noncomputable def linkageDiseq (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) : ℝ :=
  P.prob (a, b) - (P.marginal₁).freq a * (P.marginal₂).freq b

/-- Two-locus linkage equilibrium: every haplotype frequency equals the product of its marginals. -/
def InLinkageEquilibrium (P : TwoLocusFreq l₁ l₂) : Prop :=
  ∀ a b, P.linkageDiseq a b = 0

/-- Summing `D(a, b)` over all alleles `b` at locus `l₂` gives `0`. -/
theorem sum_linkageDiseq_right (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) :
    ∑ b : Allele l₂, P.linkageDiseq a b = 0 := by
  unfold linkageDiseq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (P.marginal₂).total, mul_one]
  exact sub_self _

/-- Summing `D(a, b)` over all alleles `a` at locus `l₁` gives `0`. -/
theorem sum_linkageDiseq_left (P : TwoLocusFreq l₁ l₂) (b : Allele l₂) :
    ∑ a : Allele l₁, P.linkageDiseq a b = 0 := by
  unfold linkageDiseq
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (P.marginal₁).total, one_mul]
  exact sub_self _

/-- For two biallelic loci, `D(A, B) = P(A, B) P(a, b) - P(A, b) P(a, B)`. -/
theorem linkageDiseq_eq_det (b₁ b₂ : BiallelicLocus) (P : TwoLocusFreq b₁.locus b₂.locus) :
    P.linkageDiseq b₁.alleleA b₂.alleleA =
      P.prob (b₁.alleleA, b₂.alleleA) * P.prob (b₁.allelea, b₂.allelea) -
        P.prob (b₁.alleleA, b₂.allelea) * P.prob (b₁.allelea, b₂.alleleA) := by
  have htot : P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.alleleA, b₂.allelea) +
      P.prob (b₁.allelea, b₂.alleleA) + P.prob (b₁.allelea, b₂.allelea) = 1 := by
    have h := P.total
    rw [Fintype.sum_prod_type, b₁.sum_alleles] at h
    simp_rw [b₂.sum_alleles] at h
    linarith
  unfold linkageDiseq marginal₁ marginal₂
  dsimp only
  rw [b₂.sum_alleles, b₁.sum_alleles]
  calc P.prob (b₁.alleleA, b₂.alleleA) -
        (P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.alleleA, b₂.allelea)) *
          (P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.allelea, b₂.alleleA))
      = P.prob (b₁.alleleA, b₂.alleleA) *
          (P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.alleleA, b₂.allelea) +
            P.prob (b₁.allelea, b₂.alleleA) + P.prob (b₁.allelea, b₂.allelea)) -
        (P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.alleleA, b₂.allelea)) *
          (P.prob (b₁.alleleA, b₂.alleleA) + P.prob (b₁.allelea, b₂.alleleA)) := by
        rw [htot, mul_one]
    _ = P.prob (b₁.alleleA, b₂.alleleA) * P.prob (b₁.allelea, b₂.allelea) -
          P.prob (b₁.alleleA, b₂.allelea) * P.prob (b₁.allelea, b₂.alleleA) := by ring

/-! ## Random union of haplotypes and recombination -/

/-- Gamete transmission probability from a diploid carrying ordered haplotypes `h₁, h₂` into
    offspring gamete `g` under recombination fraction `r`: with probability `(1 - r)/2` each
    parental haplotype is transmitted intact, and with probability `r/2` each recombinant haplotype
    `(h₁.1, h₂.2)` or `(h₂.1, h₁.2)` is formed. -/
noncomputable def gameteTransmission (r : ℝ)
    (h₁ h₂ g : Allele l₁ × Allele l₂) : ℝ :=
  ((1 - r) / 2) * ((if h₁ = g then 1 else 0) + (if h₂ = g then 1 else 0)) +
    (r / 2) * ((if (h₁.1, h₂.2) = g then 1 else 0) + (if (h₂.1, h₁.2) = g then 1 else 0))

/-- Under random union of haplotypes `P` and recombination rate `r`, the next-generation haplotype
    frequency equals `(1 - r) P(a, b) + r p₁(a) p₂(b)` (Robbins 1918; Geiringer 1944). -/
theorem sum_gameteTransmission_eq (r : ℝ) (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    ∑ h₁ : Allele l₁ × Allele l₂, ∑ h₂ : Allele l₁ × Allele l₂,
        P.prob h₁ * P.prob h₂ * gameteTransmission r h₁ h₂ (a, b) =
      (1 - r) * P.prob (a, b) + r * ((P.marginal₁).freq a * (P.marginal₂).freq b) := by
  have h1 : (∑ h₁, ∑ h₂, P.prob h₁ * P.prob h₂ * (if h₁ = (a, b) then (1 : ℝ) else 0)) =
      P.prob (a, b) := by
    have hinner : ∀ h₁, (∑ h₂, P.prob h₁ * P.prob h₂ * (if h₁ = (a, b) then (1 : ℝ) else 0)) =
        if h₁ = (a, b) then P.prob h₁ else 0 := fun h₁ => by
      by_cases h : h₁ = (a, b)
      · subst h; simp only [↓reduceIte, mul_one, ← Finset.mul_sum, P.total]
      · simp [h]
    simp_rw [hinner, Fintype.sum_ite_eq']
  have h2 : (∑ h₁, ∑ h₂, P.prob h₁ * P.prob h₂ * (if h₂ = (a, b) then (1 : ℝ) else 0)) =
      P.prob (a, b) := by
    rw [Finset.sum_comm]
    have hinner : ∀ h₂, (∑ h₁, P.prob h₁ * P.prob h₂ * (if h₂ = (a, b) then (1 : ℝ) else 0)) =
        if h₂ = (a, b) then P.prob h₂ else 0 := fun h₂ => by
      by_cases h : h₂ = (a, b)
      · subst h
        simp only [↓reduceIte, mul_one, ← Finset.sum_mul, P.total, one_mul]
      · simp [h]
    simp_rw [hinner, Fintype.sum_ite_eq']
  have h3 : (∑ h₁ : Allele l₁ × Allele l₂, ∑ h₂ : Allele l₁ × Allele l₂,
      P.prob h₁ * P.prob h₂ * (if (h₁.1, h₂.2) = (a, b) then (1 : ℝ) else 0)) =
      (P.marginal₁).freq a * (P.marginal₂).freq b := by
    have hsplit : ∀ h₁ h₂ : Allele l₁ × Allele l₂,
        P.prob h₁ * P.prob h₂ * (if (h₁.1, h₂.2) = (a, b) then (1 : ℝ) else 0) =
          (if h₁.1 = a then P.prob h₁ else 0) * (if h₂.2 = b then P.prob h₂ else 0) := fun h₁ h₂ => by
      by_cases ha : h₁.1 = a <;> by_cases hb : h₂.2 = b <;> simp [ha, hb]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · rw [Fintype.sum_prod_type]
      have hx : ∀ x : Allele l₁, (∑ y : Allele l₂, if x = a then P.prob (x, y) else 0) =
          if x = a then (P.marginal₁).freq x else 0 := fun x => by
        by_cases h : x = a <;> simp [h, marginal₁]
      simp_rw [hx, Fintype.sum_ite_eq']
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hy : ∀ y : Allele l₂, (∑ x : Allele l₁, if y = b then P.prob (x, y) else 0) =
          if y = b then (P.marginal₂).freq y else 0 := fun y => by
        by_cases h : y = b <;> simp [h, marginal₂]
      simp_rw [hy, Fintype.sum_ite_eq']
  have h4 : (∑ h₁ : Allele l₁ × Allele l₂, ∑ h₂ : Allele l₁ × Allele l₂,
      P.prob h₁ * P.prob h₂ * (if (h₂.1, h₁.2) = (a, b) then (1 : ℝ) else 0)) =
      (P.marginal₁).freq a * (P.marginal₂).freq b := by
    rw [Finset.sum_comm]
    have hsw : ∀ h₂ h₁ : Allele l₁ × Allele l₂,
        P.prob h₁ * P.prob h₂ * (if (h₂.1, h₁.2) = (a, b) then (1 : ℝ) else 0) =
          P.prob h₂ * P.prob h₁ * (if (h₂.1, h₁.2) = (a, b) then (1 : ℝ) else 0) := fun _ _ => by ring
    simp_rw [hsw]
    exact h3
  have hexp : ∀ h₁ h₂ : Allele l₁ × Allele l₂,
      P.prob h₁ * P.prob h₂ * gameteTransmission r h₁ h₂ (a, b) =
        ((1 - r) / 2) * (P.prob h₁ * P.prob h₂ * (if h₁ = (a, b) then (1 : ℝ) else 0)) +
        ((1 - r) / 2) * (P.prob h₁ * P.prob h₂ * (if h₂ = (a, b) then (1 : ℝ) else 0)) +
        (r / 2) * (P.prob h₁ * P.prob h₂ * (if (h₁.1, h₂.2) = (a, b) then (1 : ℝ) else 0)) +
        (r / 2) * (P.prob h₁ * P.prob h₂ * (if (h₂.1, h₁.2) = (a, b) then (1 : ℝ) else 0)) := by
    intro h₁ h₂; unfold gameteTransmission; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4]
  ring

/-- Next-generation two-locus haplotype distribution after one round of random mating and
    recombination at rate `r ∈ [0, 1]` (equivalently `r ∈ [0, 1/2]` biologically, with `r = 1/2`
    being Mendel's second law of independent assortment). -/
noncomputable def recombinationNext (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : TwoLocusFreq l₁ l₂) : TwoLocusFreq l₁ l₂ where
  prob g := (1 - r) * P.prob g + r * ((P.marginal₁).freq g.1 * (P.marginal₂).freq g.2)
  nonneg g := by
    have h1 : 0 ≤ (1 - r) * P.prob g := mul_nonneg (by linarith) (P.nonneg g)
    have h2 : 0 ≤ r * ((P.marginal₁).freq g.1 * (P.marginal₂).freq g.2) :=
      mul_nonneg hr0 (mul_nonneg ((P.marginal₁).nonneg g.1) ((P.marginal₂).nonneg g.2))
    linarith
  total := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total, Fintype.sum_prod_type,
      ← Fintype.sum_mul_sum, (P.marginal₁).total, (P.marginal₂).total]
    ring

/-- Recombination under random mating preserves marginal allele frequencies at locus `l₁`. -/
@[simp] theorem recombinationNext_marginal₁ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r hr0 hr1).marginal₁ = P.marginal₁ := by
  ext a
  simp only [marginal₁, recombinationNext, Finset.sum_add_distrib, ← Finset.mul_sum,
    (P.marginal₂).total, mul_one]
  ring

/-- Recombination under random mating preserves marginal allele frequencies at locus `l₂`. -/
@[simp] theorem recombinationNext_marginal₂ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r hr0 hr1).marginal₂ = P.marginal₂ := by
  ext b
  simp only [marginal₂, recombinationNext, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, (P.marginal₁).total, one_mul]
  ring

/-- Robbins (1918) and Geiringer (1944): one generation of random mating with recombination rate `r`
    multiplies linkage disequilibrium by `1 - r`, i.e., `D' = (1 - r) D`. -/
theorem linkageDiseq_recombinationNext (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    (P.recombinationNext r hr0 hr1).linkageDiseq a b = (1 - r) * P.linkageDiseq a b := by
  unfold linkageDiseq
  rw [recombinationNext_marginal₁, recombinationNext_marginal₂]
  simp only [recombinationNext]
  ring

/-- After `t` generations of random mating with recombination rate `r`, linkage disequilibrium
    decays geometrically: `D_t = (1 - r)^t D_0`. -/
theorem linkageDiseq_recombinationIter (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    ∀ t : ℕ, ((recombinationNext r hr0 hr1)^[t] P).linkageDiseq a b =
      (1 - r) ^ t * P.linkageDiseq a b
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', linkageDiseq_recombinationNext,
      linkageDiseq_recombinationIter r hr0 hr1 P a b t, pow_succ']
    ring

/-- Mendel's second law (independent assortment, `r = 1/2`): linkage disequilibrium halves each
    generation (`D' = D / 2`) rather than vanishing in one generation. -/
theorem linkageDiseq_independentAssortment (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    (P.recombinationNext (1 / 2) (by norm_num) (by norm_num)).linkageDiseq a b =
      P.linkageDiseq a b / 2 := by
  rw [linkageDiseq_recombinationNext]
  ring

/-- Unlike single-locus Hardy–Weinberg, two-locus linkage disequilibrium does not vanish in one
    generation whenever `D ≠ 0` and `r < 1` (including Mendel's second law `r = 1/2`). -/
theorem linkageDiseq_not_one_gen {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : TwoLocusFreq l₁ l₂} {a : Allele l₁} {b : Allele l₂}
    (hD : P.linkageDiseq a b ≠ 0) :
    (P.recombinationNext r hr0 hr1.le).linkageDiseq a b ≠ 0 := by
  rw [linkageDiseq_recombinationNext]
  exact mul_ne_zero (sub_ne_zero.mpr hr1.ne') hD

/-! ## Bridge to quantitative genetics: diploid dosage covariance equals `2 D` -/

/-- Under random union of two-locus haplotypes `P`, the covariance of diploid allelic dosages
    `x₁ = dose a` and `x₂ = dose b` equals `2 D(a, b)` (linking gametic linkage disequilibrium
    directly to the cross-locus variance term in `Var_generalMultiBreedingValue`; Bulmer 1971). -/
theorem cov_dosages_twoLocusRandomUnion (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    let d₁ : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂) → ℝ :=
      fun hh => (DiploidGenotype.dose a (DiploidGenotype.mk hh.1.1 hh.2.1) : ℝ)
    let d₂ : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂) → ℝ :=
      fun hh => (DiploidGenotype.dose b (DiploidGenotype.mk hh.1.2 hh.2.2) : ℝ)
    let Ex₁ : ℝ := ∑ hh, d₁ hh * (P.prob hh.1 * P.prob hh.2)
    let Ex₂ : ℝ := ∑ hh, d₂ hh * (P.prob hh.1 * P.prob hh.2)
    (∑ hh, d₁ hh * d₂ hh * (P.prob hh.1 * P.prob hh.2)) - Ex₁ * Ex₂ =
      2 * P.linkageDiseq a b := by
  intro d₁ d₂ Ex₁ Ex₂
  have hind₁ : ∀ x : Allele l₁ × Allele l₂,
      (∑ y : Allele l₁ × Allele l₂, (if x.1 = a then (1 : ℝ) else 0) * (P.prob x * P.prob y)) =
        if x.1 = a then P.prob x else 0 := fun x => by
    by_cases h : x.1 = a
    · simp only [h, ↓reduceIte, one_mul, ← Finset.mul_sum, P.total, mul_one]
    · simp [h]
  have hsum_a : (∑ x : Allele l₁ × Allele l₂, if x.1 = a then P.prob x else 0) =
      (P.marginal₁).freq a := by
    rw [Fintype.sum_prod_type]
    have hx : ∀ u : Allele l₁, (∑ v : Allele l₂, if u = a then P.prob (u, v) else 0) =
        if u = a then (P.marginal₁).freq u else 0 := fun u => by
      by_cases h : u = a <;> simp [h, marginal₁]
    simp_rw [hx, Fintype.sum_ite_eq']
  have hsum_b : (∑ x : Allele l₁ × Allele l₂, if x.2 = b then P.prob x else 0) =
      (P.marginal₂).freq b := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hy : ∀ v : Allele l₂, (∑ u : Allele l₁, if v = b then P.prob (u, v) else 0) =
        if v = b then (P.marginal₂).freq v else 0 := fun v => by
      by_cases h : v = b <;> simp [h, marginal₂]
    simp_rw [hy, Fintype.sum_ite_eq']
  have hsum_ab : (∑ x : Allele l₁ × Allele l₂,
      (if x.1 = a then (1 : ℝ) else 0) * (if x.2 = b then (1 : ℝ) else 0) * P.prob x) =
      P.prob (a, b) := by
    have hite : ∀ x : Allele l₁ × Allele l₂,
        (if x.1 = a then (1 : ℝ) else 0) * (if x.2 = b then (1 : ℝ) else 0) * P.prob x =
          if x = (a, b) then P.prob x else 0 := fun ⟨u, v⟩ => by
      by_cases hu : u = a <;> by_cases hv : v = b <;> simp [hu, hv]
    simp_rw [hite, Fintype.sum_ite_eq']
  have hEx₁ : Ex₁ = 2 * (P.marginal₁).freq a := by
    unfold Ex₁ d₁
    rw [Fintype.sum_prod_type]
    simp_rw [DiploidGenotype.dose_mk, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_add_distrib]
    have ht1 : (∑ x : Allele l₁ × Allele l₂, ∑ y : Allele l₁ × Allele l₂,
        (if x.1 = a then (1 : ℝ) else 0) * (P.prob x * P.prob y)) = (P.marginal₁).freq a := by
      simp_rw [hind₁]; exact hsum_a
    have ht2 : (∑ x : Allele l₁ × Allele l₂, ∑ y : Allele l₁ × Allele l₂,
        (if y.1 = a then (1 : ℝ) else 0) * (P.prob x * P.prob y)) = (P.marginal₁).freq a := by
      rw [Finset.sum_comm]
      have hsw : ∀ y x : Allele l₁ × Allele l₂,
          (if y.1 = a then (1 : ℝ) else 0) * (P.prob x * P.prob y) =
            (if y.1 = a then (1 : ℝ) else 0) * (P.prob y * P.prob x) := fun _ _ => by ring
      simp_rw [hsw, hind₁]; exact hsum_a
    rw [ht1, ht2]; ring
  have hEx₂ : Ex₂ = 2 * (P.marginal₂).freq b := by
    unfold Ex₂ d₂
    rw [Fintype.sum_prod_type]
    simp_rw [DiploidGenotype.dose_mk, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, Finset.sum_add_distrib]
    have hind₂ : ∀ x : Allele l₁ × Allele l₂,
        (∑ y : Allele l₁ × Allele l₂, (if x.2 = b then (1 : ℝ) else 0) * (P.prob x * P.prob y)) =
          if x.2 = b then P.prob x else 0 := fun x => by
      by_cases h : x.2 = b
      · simp only [h, ↓reduceIte, one_mul, ← Finset.mul_sum, P.total, mul_one]
      · simp [h]
    have ht1 : (∑ x : Allele l₁ × Allele l₂, ∑ y : Allele l₁ × Allele l₂,
        (if x.2 = b then (1 : ℝ) else 0) * (P.prob x * P.prob y)) = (P.marginal₂).freq b := by
      simp_rw [hind₂]; exact hsum_b
    have ht2 : (∑ x : Allele l₁ × Allele l₂, ∑ y : Allele l₁ × Allele l₂,
        (if y.2 = b then (1 : ℝ) else 0) * (P.prob x * P.prob y)) = (P.marginal₂).freq b := by
      rw [Finset.sum_comm]
      have hsw : ∀ y x : Allele l₁ × Allele l₂,
          (if y.2 = b then (1 : ℝ) else 0) * (P.prob x * P.prob y) =
            (if y.2 = b then (1 : ℝ) else 0) * (P.prob y * P.prob x) := fun _ _ => by ring
      simp_rw [hsw, hind₂]; exact hsum_b
    rw [ht1, ht2]; ring
  have hProd : (∑ hh, d₁ hh * d₂ hh * (P.prob hh.1 * P.prob hh.2)) =
      2 * P.prob (a, b) + 2 * ((P.marginal₁).freq a * (P.marginal₂).freq b) := by
    unfold d₁ d₂
    rw [Fintype.sum_prod_type]
    have hexp : ∀ x y : Allele l₁ × Allele l₂,
        (DiploidGenotype.dose a (DiploidGenotype.mk x.1 y.1) : ℝ) *
          (DiploidGenotype.dose b (DiploidGenotype.mk x.2 y.2) : ℝ) * (P.prob x * P.prob y) =
        ((if x.1 = a then (1 : ℝ) else 0) * (if x.2 = b then (1 : ℝ) else 0) * P.prob x) * P.prob y +
        ((if x.1 = a then P.prob x else 0) * (if y.2 = b then P.prob y else 0)) +
        ((if y.1 = a then P.prob y else 0) * (if x.2 = b then P.prob x else 0)) +
        P.prob x * ((if y.1 = a then (1 : ℝ) else 0) * (if y.2 = b then (1 : ℝ) else 0) * P.prob y) := by
      intro x y
      simp only [DiploidGenotype.dose_mk, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases hxa : x.1 = a <;> by_cases hya : y.1 = a <;>
        by_cases hxb : x.2 = b <;> by_cases hyb : y.2 = b <;>
        simp [hxa, hya, hxb, hyb] <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      P.total, mul_one, one_mul, hsum_ab, hsum_a, hsum_b]
    rw [← Finset.mul_sum, hsum_b]
    ring
  rw [hProd, hEx₁, hEx₂]
  unfold linkageDiseq
  ring

end TwoLocusFreq
