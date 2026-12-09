module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import GELL.Genetics.Genotype
public import GELL.Genetics.Population.AlleleFreq
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# The Hardy–Weinberg principle

Under random mating and Mendelian segregation at an autosomal locus (no selection, mutation,
migration, or drift), genotype frequencies equal products of allele frequencies (Hardy 1908;
Weinberg 1908).

This module has the actual formula (`hardyWeinberg`) but also its one-generation derivation
for a shared gamete pool (`randomMatingNext_eq_hardyWeinberg`), the two-sex case that reaches
equilibrium in 2 generations after an `F₁` heterozygote excess (Robertson 1965), expected and observed
heterozygosity, and Wright's `F_IS` (Wright 1951, 1965; multi-locus ratio of sums following Nei
1977 and Weir & Cockerham 1984).

## References

* Hardy, G. H. (1908). Mendelian proportions in a mixed population. *Science* 28, 49–50.
* Nei, M. (1977). F-statistics and analysis of gene diversity in subdivided populations.
  *Ann. Hum. Genet.* 41, 225–233.
* Robertson, A. (1965). The interpretation of genotypic ratios in domestic animal populations.
  *Anim. Prod.* 7, 319–324.
* Weinberg, W. (1908). Über den Nachweis der Vererbung beim Menschen. *Jahresh. Ver. Vaterl.
  Naturkd. Württemb.* 64, 369–382.
* Weir, B. S. & Cockerham, C. C. (1984). Estimating F-statistics for the analysis of population
  structure. *Evolution* 38, 1358–1370.
* Wright, S. (1951). The genetical structure of populations. *Ann. Eugen.* 15, 323–354.
* Wright, S. (1965). The interpretation of population structure by F-statistics with special
  regard to systems of mating. *Evolution* 19, 395–420.
-/

variable {l : Locus}

/-! ## The formula -/

/-- The Hardy–Weinberg genotype frequencies for allele frequencies `p`:
    `p a ^ 2` for the homozygote `aa`, and `2 * p a * p b` for the heterozygote `ab`.

    Stated through `Sym2.lift` because a genotype is an unordered pair: the two arguments
    may be swapped without changing the answer, which is what the lifted function's
    symmetry proof records (see *Genotype.lean*). -/
noncomputable def hardyWeinberg (p : AlleleFreq l) : DiploidGenotype l → ℝ :=
  Sym2.lift ⟨fun a b => (if a = b then 1 else 2) * (p.freq a * p.freq b), by
    intro a b
    dsimp only
    rcases eq_or_ne a b with h | h
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right h.symm]; ring⟩

@[simp] theorem hardyWeinberg_mk (p : AlleleFreq l) (a b : Allele l) :
    hardyWeinberg p (DiploidGenotype.mk a b) = (if a = b then 1 else 2) * (p.freq a * p.freq b) := rfl

/-- A homozygote gets `p a ^ 2`. -/
@[simp] theorem hardyWeinberg_homozygous (p : AlleleFreq l) (a : Allele l) :
    hardyWeinberg p (DiploidGenotype.mk a a) = p.freq a ^ 2 := by simp; ring

/-- A heterozygote gets `2 * p a * p b`. -/
theorem hardyWeinberg_heterozygous (p : AlleleFreq l) {a b : Allele l} (h : a ≠ b) :
    hardyWeinberg p (DiploidGenotype.mk a b) = 2 * p.freq a * p.freq b := by
  rw [hardyWeinberg_mk, ite_eq_right h]; ring

/-- Diploid genotype frequencies are never negative. -/
theorem hardyWeinberg_nonneg (p : AlleleFreq l) (g : DiploidGenotype l) : 0 ≤ hardyWeinberg p g := by
  induction g using DiploidGenotype.ind with
  | h a b =>
    rw [hardyWeinberg_mk]
    have h2 : (0 : ℝ) ≤ (if a = b then (1 : ℝ) else 2) := by split <;> norm_num
    exact mul_nonneg h2 (mul_nonneg (p.nonneg a) (p.nonneg b))

/-! ## Two-sex gamete pairing (`F₁` zygotes) and random union of gametes -/

/-- Midpoint gamete pool `(p_m + p_f) / 2` inherited equally by autosomal `F₁` sons and daughters. -/
noncomputable def AlleleFreq.midpoint (pm pf : AlleleFreq l) : AlleleFreq l where
  freq a := (pm.freq a + pf.freq a) / 2
  nonneg a := by linarith [pm.nonneg a, pf.nonneg a]
  total := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, pm.total, pf.total]
    norm_num

/-- `F₁` zygote distribution formed by pairing male gametes `pm` with female gametes `pf`:
    `p_m(a) p_f(a)` for homozygotes and `p_m(a) p_f(b) + p_m(b) p_f(a)` for heterozygotes. -/
noncomputable def twoSexZygotes (pm pf : AlleleFreq l) : DiploidGenotype l → ℝ :=
  Sym2.lift ⟨fun a b =>
    if a = b then pm.freq a * pf.freq a else pm.freq a * pf.freq b + pm.freq b * pf.freq a, by
      intro a b
      dsimp only
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · rw [ite_eq_right hab, ite_eq_right hab.symm]; ring⟩

/-- When male and female gamete pools agree, `twoSexZygotes p p` is `hardyWeinberg p`. -/
@[simp] theorem twoSexZygotes_self (p : AlleleFreq l) (g : DiploidGenotype l) :
    twoSexZygotes p p g = hardyWeinberg p g := by
  induction g using DiploidGenotype.ind with
  | h a b =>
    change (if a = b then p.freq a * p.freq a else p.freq a * p.freq b + p.freq b * p.freq a) = _
    rw [hardyWeinberg_mk]
    split_ifs with h
    · subst h; ring
    · ring

theorem twoSexZygotes_eq_randomUnion (pm pf : AlleleFreq l) (g : DiploidGenotype l) :
    ∑ ab ∈ Finset.univ.filter (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2 = g),
      pm.freq ab.1 * pf.freq ab.2 = twoSexZygotes pm pf g := by
  induction g using DiploidGenotype.ind with
  | h a b =>
    rcases eq_or_ne a b with rfl | hab
    · have hset : (Finset.univ.filter
          (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2 = DiploidGenotype.mk a a))
          = {(a, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          DiploidGenotype.mk_eq_mk_iff, Prod.mk.injEq]
        tauto
      rw [hset, Finset.sum_singleton]
      change pm.freq a * pf.freq a = (if a = a then _ else _)
      simp
    · have hset : (Finset.univ.filter
          (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2 = DiploidGenotype.mk a b))
          = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, DiploidGenotype.mk_eq_mk_iff, Prod.mk.injEq]
      have hne : ((a, b) : Allele l × Allele l) ≠ (b, a) := fun hcon => hab (congrArg Prod.fst hcon)
      rw [hset, Finset.sum_pair hne]
      change _ = (if a = b then _ else _)
      rw [ite_eq_right hab]

theorem twoSexZygotes_nonneg (pm pf : AlleleFreq l) (g : DiploidGenotype l) :
    0 ≤ twoSexZygotes pm pf g := by
  rw [← twoSexZygotes_eq_randomUnion]
  exact Finset.sum_nonneg fun ab _ => mul_nonneg (pm.nonneg ab.1) (pf.nonneg ab.2)

theorem sum_mul_twoSexZygotes (pm pf : AlleleFreq l) (F : DiploidGenotype l → ℝ) :
    ∑ g, F g * twoSexZygotes pm pf g =
      ∑ ab : Allele l × Allele l,
        F (DiploidGenotype.mk ab.1 ab.2) * (pm.freq ab.1 * pf.freq ab.2) := by
  rw [← Finset.sum_fiberwise Finset.univ
    (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2)
    (fun ab => F (DiploidGenotype.mk ab.1 ab.2) * (pm.freq ab.1 * pf.freq ab.2))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← twoSexZygotes_eq_randomUnion pm pf g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [(Finset.mem_filter.1 hab).2]

theorem twoSexZygotes_sum_eq_one (pm pf : AlleleFreq l) : ∑ g, twoSexZygotes pm pf g = 1 := by
  have h := sum_mul_twoSexZygotes pm pf (fun _ => 1)
  simp only [one_mul] at h
  rw [h, Fintype.sum_prod_type, ← Fintype.sum_mul_sum, pm.total, pf.total, mul_one]

/-- Allele frequencies of `twoSexZygotes pm pf` equal the midpoint `(p_m + p_f) / 2`. -/
theorem alleleFreq_of_twoSexZygotes (pm pf : AlleleFreq l) (a : Allele l) :
    ∑ g, (DiploidGenotype.dose a g : ℝ) / 2 * twoSexZygotes pm pf g =
      (pm.freq a + pf.freq a) / 2 := by
  rw [sum_mul_twoSexZygotes, Fintype.sum_prod_type]
  simp_rw [DiploidGenotype.dose_mk, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_div, add_mul, Finset.sum_add_distrib, ite_div, zero_div, ite_mul, zero_mul]
  have h1 : (∑ x : Allele l, ∑ y : Allele l,
      if x = a then 1 / 2 * (pm.freq x * pf.freq y) else 0) = pm.freq a / 2 := by
    have hx : ∀ x : Allele l,
        (∑ y : Allele l, if x = a then 1 / 2 * (pm.freq x * pf.freq y) else 0) =
          if x = a then 1 / 2 * pm.freq x else 0 := fun x => by
      by_cases h : x = a
      · subst h
        simp only [↓reduceIte]
        simp_rw [← mul_assoc, ← Finset.mul_sum, pf.total, mul_one]
      · simp [h]
    simp_rw [hx, Fintype.sum_ite_eq' a (fun x => 1 / 2 * pm.freq x)]
    ring
  have h2 : (∑ x : Allele l, ∑ y : Allele l,
      if y = a then 1 / 2 * (pm.freq x * pf.freq y) else 0) = pf.freq a / 2 := by
    simp_rw [Fintype.sum_ite_eq' a (fun y => 1 / 2 * (pm.freq _ * pf.freq y)),
      show ∀ x : Allele l, 1 / 2 * (pm.freq x * pf.freq a) = pm.freq x * (pf.freq a / 2) from
        fun _ => by ring, ← Finset.sum_mul, pm.total, one_mul]
  linarith

/-- Hardy–Weinberg frequency = total weight of the ordered gamete pairs giving that genotype. -/
theorem hardyWeinberg_eq_randomUnion (p : AlleleFreq l) (g : DiploidGenotype l) :
    ∑ ab ∈ Finset.univ.filter (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2 = g),
      p.freq ab.1 * p.freq ab.2 = hardyWeinberg p g := by
  rw [← twoSexZygotes_self p g]
  exact twoSexZygotes_eq_randomUnion p p g

/-- Averaging any quantity `F` over the Hardy–Weinberg genotype distribution is the same as
    averaging it over independently drawn pairs of gametes. Every sum below is an instance
    of this with a different `F`. -/
theorem sum_mul_hardyWeinberg (p : AlleleFreq l) (F : DiploidGenotype l → ℝ) :
    ∑ g, F g * hardyWeinberg p g
      = ∑ ab : Allele l × Allele l, F (DiploidGenotype.mk ab.1 ab.2) * (p.freq ab.1 * p.freq ab.2) := by
  simp_rw [← twoSexZygotes_self p]
  exact sum_mul_twoSexZygotes p p F

/-! ## Consequences -/

/-- The Hardy–Weinberg genotype frequencies are a distribution and thus they sum to 1. -/
theorem hardyWeinberg_sum_eq_one (p : AlleleFreq l) : ∑ g, hardyWeinberg p g = 1 := by
  simp_rw [← twoSexZygotes_self p]
  exact twoSexZygotes_sum_eq_one p p

/-- Hardy–Weinberg preserves allele frequencies: counting allele `a` across the genotype
    distribution (each diploid contributing `dose / 2`) gives back `p a`. -/
theorem alleleFreq_of_hardyWeinberg (p : AlleleFreq l) (a : Allele l) :
    ∑ g, (DiploidGenotype.dose a g : ℝ) / 2 * hardyWeinberg p g = p.freq a := by
  simp_rw [← twoSexZygotes_self p]
  rw [alleleFreq_of_twoSexZygotes p p a]
  ring

/-! ## Extracting allele frequencies & the dynamical Hardy–Weinberg theorem -/

/-- The allele frequencies of *any* diploid genotype distribution `P`, which are those of its
    gamete pool under fair segregation and equal fertility (with fertility selection or meiotic
    drive the two differ; see `diploidGeneSelection_gameteShare`). -/
noncomputable def alleleFreqOfDist (P : DiploidGenotype l → ℝ)
    (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) : AlleleFreq l where
  freq a := ∑ g, (DiploidGenotype.dose a g : ℝ) / 2 * P g
  nonneg a := Finset.sum_nonneg fun g _ => mul_nonneg (by positivity) (hP0 g)
  total := by
    rw [Finset.sum_comm]
    have hdose : ∀ g : DiploidGenotype l,
        (∑ a : Allele l, (DiploidGenotype.dose a g : ℝ) / 2 * P g) = P g := fun g => by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
      have h2 : (∑ a : Allele l, (DiploidGenotype.dose a g : ℝ)) = 2 := by
        exact_mod_cast DiploidGenotype.sum_dose g
      rw [h2]; ring
    simp_rw [hdose]
    exact hP1

@[simp] theorem alleleFreqOfDist_hardyWeinberg (p : AlleleFreq l) :
    alleleFreqOfDist (hardyWeinberg p) (hardyWeinberg_nonneg p) (hardyWeinberg_sum_eq_one p) = p := by
  ext a
  exact alleleFreq_of_hardyWeinberg p a

/-- Mendelian segregation from diploid parents `g₁` and `g₂` into offspring genotype `g`: each
    parent independently transmits each of its two allele copies with probability `1/2`. -/
noncomputable def mendelianSegregation (g₁ g₂ g : DiploidGenotype l) : ℝ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : Allele l × Allele l => DiploidGenotype.mk ab.1 ab.2 = g),
    ((DiploidGenotype.dose ab.1 g₁ : ℝ) / 2) * ((DiploidGenotype.dose ab.2 g₂ : ℝ) / 2)

/-- One generation of random mating across a diploid genotype distribution `P`. -/
noncomputable def randomMatingNext (P : DiploidGenotype l → ℝ) (g : DiploidGenotype l) : ℝ :=
  ∑ g₁, ∑ g₂, P g₁ * P g₂ * mendelianSegregation g₁ g₂ g

/-- One generation of random mating with Mendelian segregation produces Hardy–Weinberg proportions
    (autosomal locus, infinite population, same allele frequencies in both sexes). -/
theorem randomMatingNext_eq_hardyWeinberg (P : DiploidGenotype l → ℝ)
    (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) (g : DiploidGenotype l) :
    randomMatingNext P g = hardyWeinberg (alleleFreqOfDist P hP0 hP1) g := by
  set p := alleleFreqOfDist P hP0 hP1
  rw [← hardyWeinberg_eq_randomUnion p g]
  unfold randomMatingNext mendelianSegregation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext g₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Finset.sum_comm]
  have hfact : (∑ x : DiploidGenotype l, ∑ y : DiploidGenotype l,
      P x * P y * ((DiploidGenotype.dose ab.1 x : ℝ) / 2 * ((DiploidGenotype.dose ab.2 y : ℝ) / 2)))
      = (∑ x, (DiploidGenotype.dose ab.1 x : ℝ) / 2 * P x) *
          (∑ y, (DiploidGenotype.dose ab.2 y : ℝ) / 2 * P y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact hfact

/-- Random mating preserves allele frequencies from one generation to the next. -/
theorem alleleFreqOfDist_randomMatingNext (P : DiploidGenotype l → ℝ)
    (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) :
    alleleFreqOfDist (randomMatingNext P)
      (fun g => by rw [randomMatingNext_eq_hardyWeinberg P hP0 hP1]; exact hardyWeinberg_nonneg _ g)
      (by simp_rw [randomMatingNext_eq_hardyWeinberg P hP0 hP1]; exact hardyWeinberg_sum_eq_one _)
      = alleleFreqOfDist P hP0 hP1 := by
  ext a
  simp_rw [alleleFreqOfDist, randomMatingNext_eq_hardyWeinberg P hP0 hP1]
  exact alleleFreq_of_hardyWeinberg _ a

/-- Once reached in generation 1, Hardy–Weinberg proportions remain invariant under subsequent
    generations of random mating. -/
theorem randomMatingNext_idem (P : DiploidGenotype l → ℝ)
    (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) (g : DiploidGenotype l) :
    randomMatingNext (randomMatingNext P) g = randomMatingNext P g := by
  have heq : randomMatingNext P = hardyWeinberg (alleleFreqOfDist P hP0 hP1) :=
    funext (randomMatingNext_eq_hardyWeinberg P hP0 hP1)
  rw [heq, randomMatingNext_eq_hardyWeinberg _ (hardyWeinberg_nonneg _)
    (hardyWeinberg_sum_eq_one _), alleleFreqOfDist_hardyWeinberg]

/-! ### Two-sex autosomal random mating: heterozygote excess in `F₁`, Hardy–Weinberg in `F₂` -/

/-- `F₁` homozygote deficit when male and female allele frequencies differ (Robertson 1965):
    `p_m(a) p_f(a) = ((p_m(a) + p_f(a))/2)² - ((p_m(a) - p_f(a))/2)²`. -/
theorem twoSexZygotes_homozygous (pm pf : AlleleFreq l) (a : Allele l) :
    twoSexZygotes pm pf (DiploidGenotype.mk a a) =
      (AlleleFreq.midpoint pm pf).freq a ^ 2 - ((pm.freq a - pf.freq a) / 2) ^ 2 := by
  change (if a = a then pm.freq a * pf.freq a else _) = _
  simp only [↓reduceIte, AlleleFreq.midpoint]
  ring

/-- One generation of autosomal random mating between male genotype distribution `Pm` and female
    genotype distribution `Pf`. -/
noncomputable def twoSexRandomMatingNext (Pm Pf : DiploidGenotype l → ℝ)
    (g : DiploidGenotype l) : ℝ :=
  ∑ gm, ∑ gf, Pm gm * Pf gf * mendelianSegregation gm gf g

theorem twoSexRandomMatingNext_eq (Pm Pf : DiploidGenotype l → ℝ)
    (hPm0 : ∀ g, 0 ≤ Pm g) (hPm1 : ∑ g, Pm g = 1)
    (hPf0 : ∀ g, 0 ≤ Pf g) (hPf1 : ∑ g, Pf g = 1) (g : DiploidGenotype l) :
    twoSexRandomMatingNext Pm Pf g =
      twoSexZygotes (alleleFreqOfDist Pm hPm0 hPm1) (alleleFreqOfDist Pf hPf0 hPf1) g := by
  rw [← twoSexZygotes_eq_randomUnion]
  unfold twoSexRandomMatingNext mendelianSegregation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext gm; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp only [alleleFreqOfDist]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun gm _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun gf _ => by ring

/-- Autosomal `F₁` offspring equalize male and female allele frequencies to `(p_m + p_f) / 2`.
    (At an X-linked locus, `twoSexZygotes pm pf` still gives the daughters' genotype distribution
    and allele frequency, but sons are hemizygous and inherit only `pf`, so the sexes do not
    equalize in one generation and instead approach equilibrium in damped oscillations.) -/
theorem alleleFreqOfDist_twoSexZygotes (pm pf : AlleleFreq l) :
    alleleFreqOfDist (twoSexZygotes pm pf) (twoSexZygotes_nonneg pm pf)
      (twoSexZygotes_sum_eq_one pm pf) = AlleleFreq.midpoint pm pf := by
  ext a
  exact alleleFreq_of_twoSexZygotes pm pf a

/-- With unequal initial allele frequencies between sexes, random mating at an autosomal locus
    reaches Hardy–Weinberg proportions in generation 2 at the midpoint frequencies
    `(p_m + p_f) / 2` (this relies on both sexes sharing `twoSexZygotes pm pf` in `F₁`, which
    fails at an X-linked locus; see `alleleFreqOfDist_twoSexZygotes`). -/
theorem twoSex_generation2_eq_hardyWeinberg (pm pf : AlleleFreq l)
    (g : DiploidGenotype l) :
    randomMatingNext (twoSexZygotes pm pf) g =
      hardyWeinberg (AlleleFreq.midpoint pm pf) g := by
  rw [randomMatingNext_eq_hardyWeinberg _ (twoSexZygotes_nonneg pm pf)
    (twoSexZygotes_sum_eq_one pm pf), alleleFreqOfDist_twoSexZygotes]

/-! ## Gene diversity, observed heterozygosity, and Wright's `F_IS` -/

/-- Nei's expected heterozygosity (gene diversity): the chance that two gametes drawn from
    the pool carry different alleles. -/
noncomputable def expectedHeterozygosity (p : AlleleFreq l) : ℝ := 1 - ∑ a, p.freq a ^ 2

/-- Observed heterozygosity of a genotype distribution `P`: total frequency of heterozygotes. -/
def observedHeterozygosityDist (P : DiploidGenotype l → ℝ) : ℝ :=
  ∑ g with DiploidGenotype.IsHeterozygous g, P g

/-- Under Hardy–Weinberg the homozygotes account for `∑ p a ^ 2`. -/
theorem sum_homozygous (p : AlleleFreq l) :
    ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg p g = ∑ a, p.freq a ^ 2 := by
  rw [Finset.sum_filter]
  have hind : ∀ g : DiploidGenotype l, (if DiploidGenotype.IsHomozygous g then hardyWeinberg p g else 0)
      = (if DiploidGenotype.IsHomozygous g then (1 : ℝ) else 0) * hardyWeinberg p g :=
    fun _ => by split <;> ring
  simp_rw [hind, sum_mul_hardyWeinberg p, Fintype.sum_prod_type, DiploidGenotype.isHomozygous_iff,
    ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [@eq_comm _ x, Fintype.sum_ite_eq' x (fun y => p.freq x * p.freq y), sq]

/-- Under Hardy–Weinberg the heterozygotes account for exactly the gene diversity. -/
theorem sum_heterozygous (p : AlleleFreq l) :
    ∑ g with DiploidGenotype.IsHeterozygous g, hardyWeinberg p g = expectedHeterozygosity p := by
  have hsplit : (∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg p g)
      + (∑ g with DiploidGenotype.IsHeterozygous g, hardyWeinberg p g) = ∑ g, hardyWeinberg p g :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [sum_homozygous, hardyWeinberg_sum_eq_one] at hsplit
  unfold expectedHeterozygosity
  linarith

/-- Under two-sex autosomal random mating, `F₁` homozygotes account for `∑ p_m(a) p_f(a)`. -/
theorem sum_homozygous_twoSexZygotes (pm pf : AlleleFreq l) :
    ∑ g with DiploidGenotype.IsHomozygous g, twoSexZygotes pm pf g =
      ∑ a, pm.freq a * pf.freq a := by
  rw [Finset.sum_filter]
  have hind : ∀ g : DiploidGenotype l,
      (if DiploidGenotype.IsHomozygous g then twoSexZygotes pm pf g else 0) =
        (if DiploidGenotype.IsHomozygous g then (1 : ℝ) else 0) * twoSexZygotes pm pf g :=
    fun _ => by split <;> ring
  simp_rw [hind, sum_mul_twoSexZygotes pm pf, Fintype.sum_prod_type, DiploidGenotype.isHomozygous_iff,
    ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [@eq_comm _ x, Fintype.sum_ite_eq' x (fun y => pm.freq x * pf.freq y)]

/-- Robertson's (1965) `F₁` heterozygote excess under unequal male and female allele frequencies:
    observed `F₁` heterozygosity exceeds Hardy–Weinberg `H_E` at the midpoint `(p_m + p_f) / 2` by
    `(1/4) ∑ (p_m(a) - p_f(a))²` (exact dual of the Wahlund heterozygote deficit). -/
theorem twoSexZygotes_heterozygote_excess (pm pf : AlleleFreq l) :
    observedHeterozygosityDist (twoSexZygotes pm pf) =
      expectedHeterozygosity (AlleleFreq.midpoint pm pf) +
        (1 / 4) * ∑ a, (pm.freq a - pf.freq a) ^ 2 := by
  have hsplit : (∑ g with DiploidGenotype.IsHomozygous g, twoSexZygotes pm pf g)
      + (∑ g with DiploidGenotype.IsHeterozygous g, twoSexZygotes pm pf g) =
        ∑ g, twoSexZygotes pm pf g :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [sum_homozygous_twoSexZygotes, twoSexZygotes_sum_eq_one] at hsplit
  have hdiff : ∑ a, ((AlleleFreq.midpoint pm pf).freq a ^ 2 - pm.freq a * pf.freq a) =
      (1 / 4) * ∑ a, (pm.freq a - pf.freq a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [AlleleFreq.midpoint]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  unfold observedHeterozygosityDist expectedHeterozygosity
  linarith

/-- Two-sex autosomal `F₁` observed heterozygosity is never below midpoint Hardy–Weinberg `H_E`. -/
theorem expectedHeterozygosity_le_twoSexZygotes (pm pf : AlleleFreq l) :
    expectedHeterozygosity (AlleleFreq.midpoint pm pf) ≤
      observedHeterozygosityDist (twoSexZygotes pm pf) := by
  rw [twoSexZygotes_heterozygote_excess]
  have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ a, (pm.freq a - pf.freq a) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Wright's inbreeding coefficient `F_IS = 1 - H_O / H_E` at a single polymorphic locus
    (`0 < H_E`). Note: at a monomorphic locus (`H_E = 0`), Lean's `0 / 0 = 0` convention yields
    the junk value `1 - 0 = 1`; across multiple loci, use `multiLocusFIS`. -/
noncomputable def inbreedingCoeffDist (P : DiploidGenotype l → ℝ)
    (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) : ℝ :=
  1 - observedHeterozygosityDist P / expectedHeterozygosity (alleleFreqOfDist P hP0 hP1)

/-- Multi-locus `F_IS` as a ratio of sums `1 - (∑ H_O) / (∑ H_E)` (Nei 1977; cf. Weir &
    Cockerham 1984 for the ratio-of-sums principle in variance-component sample estimators),
    meaningful when at least one locus is polymorphic (`0 < ∑ H_E`, since monomorphic loci
    contribute `0` to both sums; if all loci are monomorphic, `1 - 0 / 0 = 1`). -/
noncomputable def multiLocusFIS {κ : Type*} [Fintype κ] {L : κ → Locus}
    (P : (k : κ) → DiploidGenotype (L k) → ℝ)
    (hP0 : ∀ k g, 0 ≤ P k g) (hP1 : ∀ k, ∑ g, P k g = 1) : ℝ :=
  1 - (∑ k, observedHeterozygosityDist (P k)) /
        (∑ k, expectedHeterozygosity (alleleFreqOfDist (P k) (hP0 k) (hP1 k)))

/-! ## Empirical finite diploid populations -/

section EmpiricalPopulation

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Empirical allele frequencies of a finite diploid population `g : ι → DiploidGenotype l`. -/
noncomputable def alleleFreqOfPop (g : ι → DiploidGenotype l) : AlleleFreq l where
  freq a := 𝔼[fun i => (DiploidGenotype.dose a (g i) : ℝ) / 2]
  nonneg a := le_𝔼_of_forall_le fun i => by positivity
  total := by
    rw [← 𝔼_finsetSum]
    have hall : (fun i => ∑ a : Allele l, (DiploidGenotype.dose a (g i) : ℝ) / 2) = fun _ => 1 := by
      funext i
      rw [← Finset.sum_div]
      have h2 : (∑ a : Allele l, (DiploidGenotype.dose a (g i) : ℝ)) = 2 := by
        exact_mod_cast DiploidGenotype.sum_dose (g i)
      rw [h2]; norm_num
    rw [hall, 𝔼_const]

/-- Empirical observed heterozygosity of a finite diploid population. -/
noncomputable def observedHeterozygosity (g : ι → DiploidGenotype l) : ℝ :=
  𝔼[fun i => if DiploidGenotype.IsHeterozygous (g i) then 1 else 0]

end EmpiricalPopulation

/-! ## The proposition -/

/-- The genotype distribution `P` is in Hardy–Weinberg proportions for allele frequencies
    `p`. This is the form the principle usually takes in a derivation: an assumption. -/
def IsHardyWeinberg (P : DiploidGenotype l → ℝ) (p : AlleleFreq l) : Prop :=
  ∀ g, P g = hardyWeinberg p g

/-- The genotype distribution `P` is in Hardy–Weinberg proportions for some allele frequencies. -/
def InHardyWeinbergProportions (P : DiploidGenotype l → ℝ) : Prop :=
  ∃ p : AlleleFreq l, IsHardyWeinberg P p

theorem IsHardyWeinberg.inProportions {P : DiploidGenotype l → ℝ} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) : InHardyWeinbergProportions P := ⟨p, h⟩

/-- The formula satisfies its own proposition. -/
theorem isHardyWeinberg_hardyWeinberg (p : AlleleFreq l) :
    IsHardyWeinberg (hardyWeinberg p) p := fun _ => rfl

/-- A population in Hardy–Weinberg proportions has genotype frequencies summing to one. -/
theorem IsHardyWeinberg.sum_eq_one {P : DiploidGenotype l → ℝ} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) : ∑ g, P g = 1 := by
  rw [Finset.sum_congr rfl fun g _ => h g, hardyWeinberg_sum_eq_one]

/-- A population in Hardy–Weinberg proportions has nonnegative genotype frequencies. -/
theorem IsHardyWeinberg.nonneg {P : DiploidGenotype l → ℝ} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) (g : DiploidGenotype l) : 0 ≤ P g :=
  (h g) ▸ hardyWeinberg_nonneg p g

/-- Wright's inbreeding coefficient `F_IS` vanishes in any polymorphic Hardy–Weinberg
    population. -/
theorem IsHardyWeinberg.inbreedingCoeffDist_eq_zero {P : DiploidGenotype l → ℝ} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) (hH : 0 < expectedHeterozygosity p) :
    inbreedingCoeffDist P h.nonneg h.sum_eq_one = 0 := by
  have hP : P = hardyWeinberg p := funext h
  subst hP
  simp only [inbreedingCoeffDist, alleleFreqOfDist_hardyWeinberg, observedHeterozygosityDist,
    sum_heterozygous, div_self hH.ne', sub_self]
