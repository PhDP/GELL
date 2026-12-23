module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import GELL.Genetics.Gametes

@[expose] public section

/-!
# The Hardy–Weinberg principle

Under random mating and Mendelian segregation at an autosomal locus (no selection, mutation,
migration, or drift), genotype frequencies equal products of allele frequencies (Hardy 1908;
Weinberg 1908).

Genotype distributions are finite distributions (`GenotypeFreq`), and those of zygotes are built
from what makes them. Two gametes drawn independently from two pools unite (`twoSexZygotes`);
Hardy–Weinberg proportions are the case of a single pool (`hardyWeinberg`), with frequencies
`p²` and `2pq` (`hardyWeinberg_mk`). The offspring of two genotypes are the zygotes of their
gametes (`mendelianSegregation`), and one generation of random mating averages them over the
matings (`randomMatingNext`): it gives Hardy–Weinberg proportions at the allele frequencies of
the parents (`randomMatingNext_eq_hardyWeinberg`). When the two sexes differ, equilibrium takes
two generations, after an `F₁` heterozygote excess (Robertson 1965).

The module also has expected and observed heterozygosity, and Wright's `F_IS` (Wright 1951, 1965;
multi-locus ratio of sums following Nei 1977 and Weir & Cockerham 1984). The inbred distribution
with coefficient `F` has `F_IS = F` (`inbreedingCoeffDist_inbredDist`), and a finite population
has its own genotype distribution (`genotypeFreqOfPop`), allele frequencies and `F_IS`.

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

/-- The distribution of diploid genotypes at a locus, such as that of a population or of the
    zygotes of one generation: a finite distribution over the genotypes. -/
abbrev GenotypeFreq (l : Locus) := FreqDist (DiploidGenotype l)

/-! ## The random union of gametes -/

/-- The zygotes formed by the random union of gametes from two pools, such as those of the males
    (`pm`) and of the females (`pf`): one gamete is drawn from each, independently. -/
def twoSexZygotes (pm pf : AlleleFreq l) : GenotypeFreq l :=
  (pm.prod pf).map fun ab => DiploidGenotype.mk ab.1 ab.2

/-- Averaging any quantity over the zygotes is averaging it over the pairs of gametes that make
    them. -/
theorem expect_twoSexZygotes (pm pf : AlleleFreq l) (x : DiploidGenotype l → ℝ) :
    (twoSexZygotes pm pf).expect x =
      pm.expect fun a => pf.expect fun b => x (DiploidGenotype.mk a b) := by
  rw [twoSexZygotes, FreqDist.expect_map, FreqDist.expect_prod]

/-- The frequencies of the zygotes: `p_m(a) p_f(a)` for homozygotes, and
    `p_m(a) p_f(b) + p_m(b) p_f(a)` for heterozygotes. -/
theorem twoSexZygotes_mk (pm pf : AlleleFreq l) (a b : Allele l) :
    twoSexZygotes pm pf (DiploidGenotype.mk a b) =
      if a = b then pm.freq a * pf.freq a else pm.freq a * pf.freq b + pm.freq b * pf.freq a := by
  -- Two alleles make this genotype in one order, or in either when they differ.
  have hind : ∀ x y : Allele l,
      (if DiploidGenotype.mk x y = DiploidGenotype.mk a b then (1 : ℝ) else 0) =
        if a = b then (if x = a then 1 else 0) * if y = a then 1 else 0
        else (if x = a then 1 else 0) * (if y = b then 1 else 0) +
          (if x = b then 1 else 0) * if y = a then 1 else 0 := by
    intro x y
    simp only [DiploidGenotype.mk_eq_mk_iff]
    by_cases hab : a = b
    · subst hab
      by_cases hx : x = a <;> simp [hx]
    · by_cases hx : x = a
      · subst hx
        simp [hab]
      · by_cases hx' : x = b
        · subst hx'
          simp [hx, hab]
        · simp [hx, hx']
  rw [← FreqDist.expect_ite_eq, expect_twoSexZygotes]
  simp only [hind]
  split_ifs with hab
  · exact FreqDist.expect_ite_mul_ite pm pf a a
  · simp only [FreqDist.expect_add, FreqDist.expect_ite_mul_ite]

/-- **Hardy–Weinberg proportions**: the zygotes formed by the random union of gametes from one
    pool with allele frequencies `p`. The homozygote `aa` has frequency `p a ^ 2`, and the
    heterozygote `ab` has frequency `2 * p a * p b` (`hardyWeinberg_mk`). -/
def hardyWeinberg (p : AlleleFreq l) : GenotypeFreq l := twoSexZygotes p p

/-- The Hardy–Weinberg frequency of the genotype made of alleles `a` and `b`. -/
@[simp] theorem hardyWeinberg_mk (p : AlleleFreq l) (a b : Allele l) :
    hardyWeinberg p (DiploidGenotype.mk a b) =
      (if a = b then 1 else 2) * (p.freq a * p.freq b) := by
  rw [hardyWeinberg, twoSexZygotes_mk]
  split_ifs with h
  · rw [h, one_mul]
  · ring

/-- A homozygote gets `p a ^ 2`. -/
theorem hardyWeinberg_homozygous (p : AlleleFreq l) (a : Allele l) :
    hardyWeinberg p (DiploidGenotype.mk a a) = p.freq a ^ 2 := by
  rw [hardyWeinberg_mk, ite_eq_left rfl, one_mul, sq]

/-- A heterozygote gets `2 * p a * p b`. -/
theorem hardyWeinberg_heterozygous (p : AlleleFreq l) {a b : Allele l} (h : a ≠ b) :
    hardyWeinberg p (DiploidGenotype.mk a b) = 2 * p.freq a * p.freq b := by
  rw [hardyWeinberg_mk, ite_eq_right h, mul_assoc]

/-- Averaging any quantity over Hardy–Weinberg proportions is averaging it over two gametes drawn
    independently from the pool. -/
theorem expect_hardyWeinberg (p : AlleleFreq l) (x : DiploidGenotype l → ℝ) :
    (hardyWeinberg p).expect x =
      p.expect fun a => p.expect fun b => x (DiploidGenotype.mk a b) :=
  expect_twoSexZygotes p p x

/-! ## The gamete pool of a population -/

/-- The allele frequencies of *any* diploid genotype distribution `P`, which are those of its
    gamete pool under fair segregation and equal fertility (with fertility selection or meiotic
    drive the two differ; see `diploidGeneSelection_gameteShare`). -/
noncomputable def alleleFreqOfDist (P : GenotypeFreq l) : AlleleFreq l :=
  P.pool DiploidGenotype.gametes

/-- Averaging over the gamete pool is averaging, over the genotypes, the averages over their
    gametes. -/
theorem expect_alleleFreqOfDist (P : GenotypeFreq l) (v : Allele l → ℝ) :
    (alleleFreqOfDist P).expect v = P.expect fun g => g.gametes.expect v :=
  FreqDist.expect_pool P _ v

/-- The frequency of an allele in a genotype distribution: half its mean dose. -/
theorem alleleFreqOfDist_freq (P : GenotypeFreq l) (a : Allele l) :
    (alleleFreqOfDist P).freq a = P.expect fun g => (DiploidGenotype.dose a g : ℝ) / 2 := by
  simp only [← DiploidGenotype.gametes_freq]
  rfl

/-- **Random union conserves allele frequencies.** The allele frequencies of the zygotes are the
    means of those of the two pools of gametes. -/
theorem alleleFreqOfDist_twoSexZygotes (pm pf : AlleleFreq l) :
    alleleFreqOfDist (twoSexZygotes pm pf) = FreqDist.midpoint pm pf := by
  refine FreqDist.ext_expect fun v => ?_
  simp only [expect_alleleFreqOfDist, expect_twoSexZygotes, DiploidGenotype.expect_gametes_mk,
    FreqDist.expect_div_const, FreqDist.expect_add, FreqDist.expect_const,
    FreqDist.expect_midpoint]

/-- The allele frequencies of Hardy–Weinberg proportions are those they were built from. -/
@[simp] theorem alleleFreqOfDist_hardyWeinberg (p : AlleleFreq l) :
    alleleFreqOfDist (hardyWeinberg p) = p := by
  rw [hardyWeinberg, alleleFreqOfDist_twoSexZygotes, FreqDist.midpoint_self]

/-! ## One generation of random mating -/

/-- The offspring of two diploid parents: the zygotes formed by a gamete of each, under Mendel's
    first law. -/
noncomputable def mendelianSegregation (g₁ g₂ : DiploidGenotype l) : GenotypeFreq l :=
  twoSexZygotes g₁.gametes g₂.gametes

/-- One generation of autosomal random mating between males with the genotype distribution `Pm` and
    females with the genotype distribution `Pf`: a mating is drawn at random, then an offspring of
    that mating. -/
noncomputable def twoSexRandomMatingNext (Pm Pf : GenotypeFreq l) : GenotypeFreq l :=
  (Pm.prod Pf).pool fun g => mendelianSegregation g.1 g.2

/-- The frequency of a genotype among the offspring: the matings that produce it, weighted by
    Mendelian segregation. -/
theorem twoSexRandomMatingNext_apply (Pm Pf : GenotypeFreq l) (g : DiploidGenotype l) :
    twoSexRandomMatingNext Pm Pf g = ∑ gm, ∑ gf, Pm gm * Pf gf * mendelianSegregation gm gf g := by
  show ∑ x, (Pm.prod Pf) x * _ = _
  simp only [FreqDist.prod_prob, Fintype.sum_prod_type]

/-- Random mating with Mendelian segregation is the random union of the gamete pools of the two
    sexes. -/
theorem twoSexRandomMatingNext_eq (Pm Pf : GenotypeFreq l) :
    twoSexRandomMatingNext Pm Pf =
      twoSexZygotes (alleleFreqOfDist Pm) (alleleFreqOfDist Pf) := by
  refine FreqDist.ext_expect fun x => ?_
  simp only [twoSexRandomMatingNext, FreqDist.expect_pool, FreqDist.expect_prod,
    mendelianSegregation, expect_twoSexZygotes, expect_alleleFreqOfDist]
  congr 1
  funext g
  rw [FreqDist.expect_comm]

/-- One generation of random mating across a diploid genotype distribution `P`: two-sex random
    mating in which both sexes have the genotype frequencies `P`. -/
noncomputable def randomMatingNext (P : GenotypeFreq l) : GenotypeFreq l :=
  twoSexRandomMatingNext P P

/-- One generation of random mating with Mendelian segregation produces Hardy–Weinberg proportions
    (autosomal locus, infinite population, same allele frequencies in both sexes). It is the
    two-sex case with the same gamete pool in both sexes. -/
theorem randomMatingNext_eq_hardyWeinberg (P : GenotypeFreq l) :
    randomMatingNext P = hardyWeinberg (alleleFreqOfDist P) :=
  twoSexRandomMatingNext_eq P P

/-- Random mating preserves allele frequencies from one generation to the next. -/
theorem alleleFreqOfDist_randomMatingNext (P : GenotypeFreq l) :
    alleleFreqOfDist (randomMatingNext P) = alleleFreqOfDist P := by
  rw [randomMatingNext_eq_hardyWeinberg, alleleFreqOfDist_hardyWeinberg]

/-- Once reached in generation 1, Hardy–Weinberg proportions remain invariant under subsequent
    generations of random mating. -/
theorem randomMatingNext_idem (P : GenotypeFreq l) :
    randomMatingNext (randomMatingNext P) = randomMatingNext P := by
  rw [randomMatingNext_eq_hardyWeinberg (randomMatingNext P), alleleFreqOfDist_randomMatingNext,
    ← randomMatingNext_eq_hardyWeinberg]

/-! ### Two-sex autosomal random mating: heterozygote excess in `F₁`, Hardy–Weinberg in `F₂` -/

/-- `F₁` homozygote deficit when male and female allele frequencies differ (Robertson 1965):
    `p_m(a) p_f(a) = ((p_m(a) + p_f(a))/2)² - ((p_m(a) - p_f(a))/2)²`. -/
theorem twoSexZygotes_homozygous (pm pf : AlleleFreq l) (a : Allele l) :
    twoSexZygotes pm pf (DiploidGenotype.mk a a) =
      (FreqDist.midpoint pm pf) a ^ 2 - ((pm.freq a - pf.freq a) / 2) ^ 2 := by
  rw [twoSexZygotes_mk, ite_eq_left rfl, FreqDist.midpoint_prob]
  ring

/-- With unequal initial allele frequencies between sexes, random mating at an autosomal locus
    reaches Hardy–Weinberg proportions in generation 2 at the midpoint frequencies
    `(p_m + p_f) / 2`, because sons and daughters share the genotype distribution
    `twoSexZygotes pm pf` in `F₁`. At an X-linked locus, `twoSexZygotes pm pf` still gives the
    daughters, but sons are hemizygous and inherit from their mothers only, so that the sexes do
    not equalize in one generation and approach equilibrium in damped oscillations. -/
theorem twoSex_generation2_eq_hardyWeinberg (pm pf : AlleleFreq l) :
    randomMatingNext (twoSexZygotes pm pf) = hardyWeinberg (FreqDist.midpoint pm pf) := by
  rw [randomMatingNext_eq_hardyWeinberg, alleleFreqOfDist_twoSexZygotes]

/-! ### Heterozygotes after random mating -/

/-- **Random mating makes the intermediates again.** In Hardy–Weinberg proportions, the
    heterozygotes of two alleles are at least twice as frequent as the rarer of the two
    homozygotes. -/
theorem min_homozygous_le_half_heterozygous (p : AlleleFreq l) {a b : Allele l} (h : a ≠ b) :
    min (hardyWeinberg p (DiploidGenotype.mk a a)) (hardyWeinberg p (DiploidGenotype.mk b b)) ≤
      hardyWeinberg p (DiploidGenotype.mk a b) / 2 := by
  rw [hardyWeinberg_homozygous, hardyWeinberg_homozygous, hardyWeinberg_heterozygous p h]
  have ha := p.nonneg a
  have hb := p.nonneg b
  rcases le_total (p.freq a) (p.freq b) with hab | hab
  · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hab ha])
  · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hab hb])

/-- Whatever the genotypes of the parents, and so whatever selection did to them, one generation
    of random mating leaves the heterozygotes of two alleles at least twice as frequent as the
    rarer of the two homozygotes: two clusters of homozygotes cannot stay apart. -/
theorem randomMatingNext_min_le (P : GenotypeFreq l) {a b : Allele l} (h : a ≠ b) :
    min (randomMatingNext P (DiploidGenotype.mk a a))
        (randomMatingNext P (DiploidGenotype.mk b b)) ≤
      randomMatingNext P (DiploidGenotype.mk a b) / 2 := by
  rw [randomMatingNext_eq_hardyWeinberg]
  exact min_homozygous_le_half_heterozygous _ h

/-! ## Gene diversity, observed heterozygosity, and Wright's `F_IS` -/

/-- Nei's expected heterozygosity (gene diversity): the chance that two gametes drawn from
    the pool carry different alleles. -/
noncomputable def expectedHeterozygosity (p : AlleleFreq l) : ℝ := 1 - ∑ a, p.freq a ^ 2

/-- Observed heterozygosity of a genotype distribution `P`: total frequency of heterozygotes. -/
def observedHeterozygosityDist (P : GenotypeFreq l) : ℝ :=
  ∑ g with DiploidGenotype.IsHeterozygous g, P g

/-- Observed heterozygosity is the average of the indicator of heterozygotes. -/
theorem observedHeterozygosityDist_eq_expect (P : GenotypeFreq l) :
    observedHeterozygosityDist P =
      P.expect fun g => if DiploidGenotype.IsHeterozygous g then 1 else 0 :=
  (P.expect_ite _).symm

/-- What is not heterozygous is homozygous. -/
theorem observedHeterozygosityDist_eq_one_sub (P : GenotypeFreq l) :
    observedHeterozygosityDist P = 1 - ∑ g with DiploidGenotype.IsHomozygous g, P g := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun g : DiploidGenotype l => DiploidGenotype.IsHomozygous g) P
  rw [P.total] at h
  exact eq_sub_of_add_eq' h

/-- Under two-sex autosomal random mating, `F₁` homozygotes account for `∑ p_m(a) p_f(a)`. -/
theorem sum_homozygous_twoSexZygotes (pm pf : AlleleFreq l) :
    ∑ g with DiploidGenotype.IsHomozygous g, twoSexZygotes pm pf g =
      ∑ a, pm.freq a * pf.freq a := by
  rw [← FreqDist.expect_ite, expect_twoSexZygotes]
  simp only [DiploidGenotype.isHomozygous_iff, FreqDist.expect_ite_eq']
  rfl

/-- Under Hardy–Weinberg the homozygotes account for `∑ p a ^ 2`. -/
theorem hardyWeinberg_sum_homozygous (p : AlleleFreq l) :
    ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg p g = ∑ a, p.freq a ^ 2 := by
  simp only [hardyWeinberg, sum_homozygous_twoSexZygotes, sq]

/-- Under Hardy–Weinberg the heterozygotes account for exactly the gene diversity. -/
theorem observedHeterozygosityDist_hardyWeinberg (p : AlleleFreq l) :
    observedHeterozygosityDist (hardyWeinberg p) = expectedHeterozygosity p := by
  rw [observedHeterozygosityDist_eq_one_sub, hardyWeinberg_sum_homozygous, expectedHeterozygosity]

/-- Robertson's (1965) `F₁` heterozygote excess under unequal male and female allele frequencies:
    observed `F₁` heterozygosity exceeds Hardy–Weinberg `H_E` at the midpoint `(p_m + p_f) / 2` by
    `(1/4) ∑ (p_m(a) - p_f(a))²` (exact dual of the Wahlund heterozygote deficit). -/
theorem twoSexZygotes_heterozygote_excess (pm pf : AlleleFreq l) :
    observedHeterozygosityDist (twoSexZygotes pm pf) =
      expectedHeterozygosity (FreqDist.midpoint pm pf) +
        (1 / 4) * ∑ a, (pm.freq a - pf.freq a) ^ 2 := by
  have hdiff : ∑ a, ((FreqDist.midpoint pm pf).prob a ^ 2 - pm.freq a * pf.freq a) =
      (1 / 4) * ∑ a, (pm.freq a - pf.freq a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [FreqDist.midpoint_prob]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  rw [observedHeterozygosityDist_eq_one_sub, sum_homozygous_twoSexZygotes, expectedHeterozygosity]
  linarith

/-- Two-sex autosomal `F₁` observed heterozygosity is never below midpoint Hardy–Weinberg `H_E`. -/
theorem expectedHeterozygosity_le_twoSexZygotes (pm pf : AlleleFreq l) :
    expectedHeterozygosity (FreqDist.midpoint pm pf) ≤
      observedHeterozygosityDist (twoSexZygotes pm pf) := by
  rw [twoSexZygotes_heterozygote_excess]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Wright's inbreeding coefficient `F_IS = 1 - H_O / H_E` at a single polymorphic locus
    (`0 < H_E`). Note: at a monomorphic locus (`H_E = 0`), Lean's `0 / 0 = 0` convention yields
    the junk value `1 - 0 = 1`; across multiple loci, use `multiLocusFIS`. -/
noncomputable def inbreedingCoeffDist (P : GenotypeFreq l) : ℝ :=
  1 - observedHeterozygosityDist P / expectedHeterozygosity (alleleFreqOfDist P)

/-- Multi-locus `F_IS` as a ratio of sums `1 - (∑ H_O) / (∑ H_E)` (Nei 1977; cf. Weir &
    Cockerham 1984 for the ratio-of-sums principle in variance-component sample estimators),
    meaningful when at least one locus is polymorphic (`0 < ∑ H_E`, since monomorphic loci
    contribute `0` to both sums; if all loci are monomorphic, `1 - 0 / 0 = 1`). -/
noncomputable def multiLocusFIS {κ : Type*} [Fintype κ] {L : κ → Locus}
    (P : (k : κ) → GenotypeFreq (L k)) : ℝ :=
  1 - (∑ k, observedHeterozygosityDist (P k)) /
        (∑ k, expectedHeterozygosity (alleleFreqOfDist (P k)))

/-! ## Inbreeding -/

/-- The genotype distribution with allele frequencies `p` and inbreeding coefficient `F`: a
    share `1 - F` of the genotypes are formed by random union of gametes, and a share `F` are
    homozygous by descent, each allele `a` giving the homozygote `aa` with its frequency. At a
    biallelic locus this is `p² + pqF`, `2pq(1 - F)`, `q² + pqF` (Wright 1951). -/
noncomputable def inbredDist (p : AlleleFreq l) (F : unitInterval) : GenotypeFreq l :=
  FreqDist.mix F (hardyWeinberg p) (p.map fun a => DiploidGenotype.mk a a)

/-- Averaging over the inbred distribution: a share `1 - F` of Hardy–Weinberg proportions and a
    share `F` of homozygotes. -/
theorem expect_inbredDist (p : AlleleFreq l) (F : unitInterval) (x : DiploidGenotype l → ℝ) :
    (inbredDist p F).expect x =
      (1 - F) * (hardyWeinberg p).expect x + F * p.expect fun a => x (DiploidGenotype.mk a a) := by
  rw [inbredDist, FreqDist.expect_mix, FreqDist.expect_map]

/-- Inbreeding does not change allele frequencies. -/
@[simp] theorem alleleFreqOfDist_inbredDist (p : AlleleFreq l) (F : unitInterval) :
    alleleFreqOfDist (inbredDist p F) = p := by
  refine FreqDist.ext_expect fun v => ?_
  rw [expect_alleleFreqOfDist, expect_inbredDist, ← expect_alleleFreqOfDist,
    alleleFreqOfDist_hardyWeinberg]
  simp only [DiploidGenotype.expect_gametes_mk, add_self_div_two]
  ring

/-- Inbreeding removes a share `F` of the heterozygotes: `H_O = (1 - F) H_E`. -/
theorem observedHeterozygosityDist_inbredDist (p : AlleleFreq l) (F : unitInterval) :
    observedHeterozygosityDist (inbredDist p F) = (1 - F) * expectedHeterozygosity p := by
  rw [observedHeterozygosityDist_eq_expect, expect_inbredDist,
    ← observedHeterozygosityDist_eq_expect, observedHeterozygosityDist_hardyWeinberg]
  simp [DiploidGenotype.isHeterozygous_iff]

/-- **The inbreeding coefficient of the inbred distribution is `F`.** Wright's `F_IS`, computed
    from observed and expected heterozygosity, recovers the share of genotypes that are
    homozygous by descent, at any polymorphic locus. -/
theorem inbreedingCoeffDist_inbredDist {p : AlleleFreq l} (hH : 0 < expectedHeterozygosity p)
    (F : unitInterval) : inbreedingCoeffDist (inbredDist p F) = F := by
  rw [inbreedingCoeffDist, observedHeterozygosityDist_inbredDist, alleleFreqOfDist_inbredDist,
    mul_div_assoc, div_self hH.ne']
  ring

/-- **Loci with the same history of inbreeding share their inbreeding coefficient.** When every
    locus has the inbreeding coefficient `F`, so does the genome (`multiLocusFIS`), whatever the
    allele frequencies at each locus, as soon as one is polymorphic. -/
theorem multiLocusFIS_inbredDist {κ : Type*} [Fintype κ] {L : κ → Locus}
    {p : (k : κ) → AlleleFreq (L k)} (hH : 0 < ∑ k, expectedHeterozygosity (p k))
    (F : unitInterval) : multiLocusFIS (fun k => inbredDist (p k) F) = F := by
  simp only [multiLocusFIS, observedHeterozygosityDist_inbredDist, alleleFreqOfDist_inbredDist,
    ← Finset.mul_sum]
  rw [mul_div_assoc, div_self hH.ne']
  ring

/-! ## Finite diploid populations -/

section FinitePopulation

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The genotype distribution of a finite diploid population: the share of its individuals that
    carry each genotype. -/
noncomputable def genotypeFreqOfPop (g : ι → DiploidGenotype l) : GenotypeFreq l :=
  (FreqDist.uniform ι).map g

/-- Averaging over the genotype distribution of a population is averaging over its
    individuals. -/
theorem expect_genotypeFreqOfPop (g : ι → DiploidGenotype l) (x : DiploidGenotype l → ℝ) :
    (genotypeFreqOfPop g).expect x = 𝔼[fun i => x (g i)] := by
  rw [genotypeFreqOfPop, FreqDist.expect_map, FreqDist.expect_uniform]

/-- The allele frequencies of a finite diploid population: those of its genotype
    distribution. -/
noncomputable def alleleFreqOfPop (g : ι → DiploidGenotype l) : AlleleFreq l :=
  alleleFreqOfDist (genotypeFreqOfPop g)

/-- The frequency of an allele in a population is half its mean dose among the individuals. -/
theorem alleleFreqOfPop_freq (g : ι → DiploidGenotype l) (a : Allele l) :
    (alleleFreqOfPop g).freq a = 𝔼[fun i => (DiploidGenotype.dose a (g i) : ℝ) / 2] := by
  rw [alleleFreqOfPop, alleleFreqOfDist_freq, expect_genotypeFreqOfPop]

/-- The observed heterozygosity of a population is the share of its individuals that are
    heterozygotes. -/
theorem observedHeterozygosityDist_genotypeFreqOfPop (g : ι → DiploidGenotype l) :
    observedHeterozygosityDist (genotypeFreqOfPop g) =
      𝔼[fun i => if DiploidGenotype.IsHeterozygous (g i) then 1 else 0] := by
  rw [observedHeterozygosityDist_eq_expect, expect_genotypeFreqOfPop]

/-- Population `g` realizes the genotype distribution `P` when averages over its individuals are
    averages over `P`. -/
def RealizesDist (g : ι → DiploidGenotype l) (P : GenotypeFreq l) : Prop :=
  ∀ x : DiploidGenotype l → ℝ, 𝔼[fun i => x (g i)] = P.expect x

/-- A population realizes a genotype distribution exactly when it is its own. -/
theorem realizesDist_iff (g : ι → DiploidGenotype l) (P : GenotypeFreq l) :
    RealizesDist g P ↔ genotypeFreqOfPop g = P :=
  ⟨fun h => FreqDist.ext_expect fun x => (expect_genotypeFreqOfPop g x).trans (h x),
    fun h x => h ▸ (expect_genotypeFreqOfPop g x).symm⟩

end FinitePopulation

/-! ## The proposition -/

/-- The genotype distribution `P` is in Hardy–Weinberg proportions for allele frequencies
    `p`. This is the form the principle usually takes in a derivation: an assumption. -/
def IsHardyWeinberg (P : GenotypeFreq l) (p : AlleleFreq l) : Prop :=
  P = hardyWeinberg p

/-- The genotype distribution `P` is in Hardy–Weinberg proportions for some allele frequencies. -/
def InHardyWeinbergProportions (P : GenotypeFreq l) : Prop :=
  ∃ p : AlleleFreq l, IsHardyWeinberg P p

/-- The allele frequencies of a distribution in Hardy–Weinberg proportions are those of the
    proportions. -/
theorem IsHardyWeinberg.alleleFreqOfDist_eq {P : GenotypeFreq l} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) : alleleFreqOfDist P = p := by
  rw [show P = hardyWeinberg p from h, alleleFreqOfDist_hardyWeinberg]

/-- **Hardy–Weinberg proportions are the equilibria of random mating**: a genotype distribution is
    in Hardy–Weinberg proportions exactly when a generation of random mating leaves it as it
    is. -/
theorem inHardyWeinbergProportions_iff (P : GenotypeFreq l) :
    InHardyWeinbergProportions P ↔ randomMatingNext P = P := by
  rw [randomMatingNext_eq_hardyWeinberg]
  refine ⟨?_, fun h => ⟨_, h.symm⟩⟩
  rintro ⟨p, hp⟩
  rw [hp.alleleFreqOfDist_eq]
  exact hp.symm

/-- One generation of random mating puts any genotype distribution in Hardy–Weinberg
    proportions. -/
theorem inHardyWeinbergProportions_randomMatingNext (P : GenotypeFreq l) :
    InHardyWeinbergProportions (randomMatingNext P) :=
  ⟨alleleFreqOfDist P, randomMatingNext_eq_hardyWeinberg P⟩

/-- Wright's inbreeding coefficient `F_IS` vanishes in any polymorphic Hardy–Weinberg
    population. -/
theorem IsHardyWeinberg.inbreedingCoeffDist_eq_zero {P : GenotypeFreq l} {p : AlleleFreq l}
    (h : IsHardyWeinberg P p) (hH : 0 < expectedHeterozygosity p) :
    inbreedingCoeffDist P = 0 := by
  rw [inbreedingCoeffDist, h.alleleFreqOfDist_eq, show P = hardyWeinberg p from h,
    observedHeterozygosityDist_hardyWeinberg, div_self hH.ne', sub_self]
