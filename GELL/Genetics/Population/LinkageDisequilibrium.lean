module

public import Mathlib.Analysis.SpecificLimits.Basic
public import GELL.Genetics.Gametes

@[expose] public section

/-!
# Mendel's second law and linkage disequilibrium

Haplotype frequencies at two loci (`TwoLocusFreq`), gametic linkage disequilibrium
`D(a, b) = P(a, b) - p₁(a) p₂(b)`, which is the covariance between carrying one allele and
carrying the other (`TwoLocusFreq.linkageDiseq_eq_cov`), its decay under random mating (Robbins
1918; Geiringer 1944; Gillespie 2004), and the diploid dosage covariance
`Cov[dose a, dose b] = 2 D(a, b)` linking linkage disequilibrium to multi-locus additive variance
(Bulmer 1971).

**Two loci.** One generation of random mating leaves a share `1 - r` of the haplotypes as they were
and gives a share `r` the alleles of independent draws (`TwoLocusFreq.recombinationNext`). Unlike
single-locus Hardy–Weinberg proportions, which are reached in one generation, `D` decays
geometrically, `D_t = (1 - r)^t D_0`: it halves each generation even for unlinked loci obeying
Mendel's second law (`r = 1/2`), and vanishes in the limit whenever `r > 0`
(`TwoLocusFreq.tendsto_linkageDiseq_recombinationIter`).

**Any number of loci.** The haplotypes of whole genomes unite at random, and each genome makes
gametes that recombine by a distribution over patterns (`Recombination`, in
`GELL.Genetics.Gametes`): this is one generation of `haplotypeNext`. At every pair of loci, it is
the two-locus recombination above, at the rate at which the gametes separate the two loci
(`twoLocus_haplotypeNext`), so that the linkage disequilibrium between any two loci of the genome
decays at their own rate (`linkageDiseq_haplotypeIter`).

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
def marginal₁ (P : TwoLocusFreq l₁ l₂) : AlleleFreq l₁ := P.map Prod.fst

/-- Marginal allele-frequency distribution at locus `l₂`. -/
def marginal₂ (P : TwoLocusFreq l₁ l₂) : AlleleFreq l₂ := P.map Prod.snd

/-- Averaging over the alleles at the first locus is averaging over the haplotypes. -/
theorem expect_marginal₁ (P : TwoLocusFreq l₁ l₂) (v : Allele l₁ → ℝ) :
    P.marginal₁.expect v = P.expect fun h => v h.1 := FreqDist.expect_map _ _ _

/-- Averaging over the alleles at the second locus is averaging over the haplotypes. -/
theorem expect_marginal₂ (P : TwoLocusFreq l₁ l₂) (v : Allele l₂ → ℝ) :
    P.marginal₂.expect v = P.expect fun h => v h.2 := FreqDist.expect_map _ _ _

/-- The frequency of an allele at the first locus: the haplotypes that carry it. -/
theorem marginal₁_freq (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) :
    P.marginal₁.freq a = ∑ b : Allele l₂, P.prob (a, b) := by
  simp only [AlleleFreq.freq, marginal₁, FreqDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- The frequency of an allele at the second locus: the haplotypes that carry it. -/
theorem marginal₂_freq (P : TwoLocusFreq l₁ l₂) (b : Allele l₂) :
    P.marginal₂.freq b = ∑ a : Allele l₁, P.prob (a, b) := by
  simp only [AlleleFreq.freq, marginal₂, FreqDist.map, Fintype.sum_prod_type]
  simp

/-- Gametic linkage disequilibrium between allele `a` at `l₁` and allele `b` at `l₂`:
    `D(a, b) = P(a, b) - p₁(a) p₂(b)`. -/
def linkageDiseq (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) : ℝ :=
  P.prob (a, b) - P.marginal₁.freq a * P.marginal₂.freq b

/-- **Linkage disequilibrium is a covariance**: that, among haplotypes, between carrying allele `a`
    at the first locus and carrying allele `b` at the second. -/
theorem linkageDiseq_eq_cov (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    P.linkageDiseq a b =
      P.cov (fun h => if h.1 = a then 1 else 0) fun h => if h.2 = b then 1 else 0 := by
  have hab : (fun h : Allele l₁ × Allele l₂ =>
      (if h.1 = a then (1 : ℝ) else 0) * if h.2 = b then 1 else 0) =
        fun h => if h = (a, b) then 1 else 0 := by
    funext h
    by_cases ha : h.1 = a <;> by_cases hb : h.2 = b <;> simp [Prod.ext_iff, ha, hb]
  rw [FreqDist.cov, hab, FreqDist.expect_ite_eq,
    ← P.expect_marginal₁ fun x => if x = a then 1 else 0,
    ← P.expect_marginal₂ fun x => if x = b then 1 else 0, FreqDist.expect_ite_eq,
    FreqDist.expect_ite_eq]
  rfl

/-- Two-locus linkage equilibrium: every linkage disequilibrium vanishes. -/
def InLinkageEquilibrium (P : TwoLocusFreq l₁ l₂) : Prop :=
  ∀ a b, P.linkageDiseq a b = 0

/-- Linkage equilibrium: every haplotype frequency is the product of its allele frequencies. -/
theorem inLinkageEquilibrium_iff (P : TwoLocusFreq l₁ l₂) :
    P.InLinkageEquilibrium ↔
      ∀ a b, P.prob (a, b) = (P.marginal₁).freq a * (P.marginal₂).freq b :=
  forall₂_congr fun _ _ => sub_eq_zero

/-- Summing `D(a, b)` over all alleles `b` at locus `l₂` gives `0`. -/
theorem sum_linkageDiseq_right (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) :
    ∑ b : Allele l₂, P.linkageDiseq a b = 0 := by
  unfold linkageDiseq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (P.marginal₂).total, mul_one, ← marginal₁_freq,
    sub_self]

/-- Summing `D(a, b)` over all alleles `a` at locus `l₁` gives `0`. -/
theorem sum_linkageDiseq_left (P : TwoLocusFreq l₁ l₂) (b : Allele l₂) :
    ∑ a : Allele l₁, P.linkageDiseq a b = 0 := by
  unfold linkageDiseq
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (P.marginal₁).total, one_mul, ← marginal₂_freq,
    sub_self]

/-- For two biallelic loci, `D(A, B) = P(A, B) P(a, b) - P(A, b) P(a, B)`. -/
theorem linkageDiseq_eq_det (b₁ b₂ : BiallelicLocus) (P : TwoLocusFreq b₁.locus b₂.locus) :
    P.linkageDiseq b₁.allele₁ b₂.allele₁ =
      P.prob (b₁.allele₁, b₂.allele₁) * P.prob (b₁.allele₂, b₂.allele₂) -
        P.prob (b₁.allele₁, b₂.allele₂) * P.prob (b₁.allele₂, b₂.allele₁) := by
  have htot : P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₁, b₂.allele₂) +
      P.prob (b₁.allele₂, b₂.allele₁) + P.prob (b₁.allele₂, b₂.allele₂) = 1 := by
    have h := P.total
    rw [Fintype.sum_prod_type, b₁.sum_alleles] at h
    simp_rw [b₂.sum_alleles] at h
    linarith
  rw [linkageDiseq, marginal₁_freq, marginal₂_freq, b₂.sum_alleles, b₁.sum_alleles]
  calc P.prob (b₁.allele₁, b₂.allele₁) -
        (P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₁, b₂.allele₂)) *
          (P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₂, b₂.allele₁))
      = P.prob (b₁.allele₁, b₂.allele₁) *
          (P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₁, b₂.allele₂) +
            P.prob (b₁.allele₂, b₂.allele₁) + P.prob (b₁.allele₂, b₂.allele₂)) -
        (P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₁, b₂.allele₂)) *
          (P.prob (b₁.allele₁, b₂.allele₁) + P.prob (b₁.allele₂, b₂.allele₁)) := by
        rw [htot, mul_one]
    _ = P.prob (b₁.allele₁, b₂.allele₁) * P.prob (b₁.allele₂, b₂.allele₂) -
          P.prob (b₁.allele₁, b₂.allele₂) * P.prob (b₁.allele₂, b₂.allele₁) := by ring

/-! ## Random mating and recombination between two loci -/

/-- Next-generation two-locus haplotype distribution after one round of random mating and
    recombination at rate `r ∈ [0, 1]` (biologically `r ∈ [0, 1/2]`, with `r = 1/2` for the
    independent assortment of Mendel's second law): a haplotype is passed on intact with
    probability `1 - r`, and otherwise its two alleles come from independent draws (Robbins 1918;
    Geiringer 1944). `twoLocus_haplotypeNext` derives this from the gametes of genomes. -/
noncomputable def recombinationNext (r : unitInterval) (P : TwoLocusFreq l₁ l₂) :
    TwoLocusFreq l₁ l₂ :=
  FreqDist.mix r P (P.marginal₁.prod P.marginal₂)

/-- The frequency of a haplotype after recombination: `(1 - r) P(a, b) + r p₁(a) p₂(b)`. -/
theorem recombinationNext_prob (r : unitInterval) (P : TwoLocusFreq l₁ l₂)
    (g : Allele l₁ × Allele l₂) :
    (P.recombinationNext r).prob g =
      (1 - r) * P.prob g + r * (P.marginal₁.freq g.1 * P.marginal₂.freq g.2) := rfl

/-- Recombination under random mating preserves marginal allele frequencies at locus `l₁`. -/
@[simp] theorem recombinationNext_marginal₁ (r : unitInterval) (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r).marginal₁ = P.marginal₁ := by
  refine FreqDist.ext_expect fun v => ?_
  rw [expect_marginal₁, recombinationNext, FreqDist.expect_mix, FreqDist.expect_prod_fst,
    ← expect_marginal₁]
  ring

/-- Recombination under random mating preserves marginal allele frequencies at locus `l₂`. -/
@[simp] theorem recombinationNext_marginal₂ (r : unitInterval) (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r).marginal₂ = P.marginal₂ := by
  refine FreqDist.ext_expect fun v => ?_
  rw [expect_marginal₂, recombinationNext, FreqDist.expect_mix, FreqDist.expect_prod_snd,
    ← expect_marginal₂]
  ring

/-- Robbins (1918) and Geiringer (1944): one generation of random mating with recombination rate
    `r` multiplies linkage disequilibrium by `1 - r`, i.e., `D' = (1 - r) D`. -/
theorem linkageDiseq_recombinationNext (r : unitInterval) (P : TwoLocusFreq l₁ l₂)
    (a : Allele l₁) (b : Allele l₂) :
    (P.recombinationNext r).linkageDiseq a b = (1 - r) * P.linkageDiseq a b := by
  rw [linkageDiseq, recombinationNext_marginal₁, recombinationNext_marginal₂,
    recombinationNext_prob, linkageDiseq]
  ring

/-- After `t` generations of random mating with recombination rate `r`, linkage disequilibrium
    decays geometrically: `D_t = (1 - r)^t D_0`. -/
theorem linkageDiseq_recombinationIter (r : unitInterval) (P : TwoLocusFreq l₁ l₂)
    (a : Allele l₁) (b : Allele l₂) :
    ∀ t : ℕ, ((recombinationNext r)^[t] P).linkageDiseq a b =
      (1 - r) ^ t * P.linkageDiseq a b
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', linkageDiseq_recombinationNext,
      linkageDiseq_recombinationIter r P a b t, pow_succ']
    ring

/-- **Linkage disequilibrium vanishes in the limit.** With a positive recombination rate, every
    linkage disequilibrium tends to `0` under random mating, whatever its initial value. -/
theorem tendsto_linkageDiseq_recombinationIter {r : unitInterval} (hr : 0 < (r : ℝ))
    (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    Filter.Tendsto (fun t : ℕ => ((recombinationNext r)^[t] P).linkageDiseq a b) Filter.atTop
      (nhds 0) := by
  simp_rw [linkageDiseq_recombinationIter]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [unitInterval.le_one r] : (0 : ℝ) ≤ 1 - r) (by linarith)).mul_const
    (P.linkageDiseq a b)
  simpa using h

/-- Recombination keeps linkage equilibrium. -/
theorem InLinkageEquilibrium.recombinationNext {P : TwoLocusFreq l₁ l₂}
    (h : P.InLinkageEquilibrium) (r : unitInterval) :
    (P.recombinationNext r).InLinkageEquilibrium := fun a b => by
  rw [linkageDiseq_recombinationNext, h a b, mul_zero]

/-- Independent assortment: the recombination rate `1/2` of unlinked loci. -/
noncomputable def independentAssortment : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Mendel's second law (independent assortment, `r = 1/2`): linkage disequilibrium halves each
    generation (`D' = D / 2`) rather than vanishing in one generation. -/
theorem linkageDiseq_independentAssortment (P : TwoLocusFreq l₁ l₂) (a : Allele l₁)
    (b : Allele l₂) :
    (P.recombinationNext independentAssortment).linkageDiseq a b = P.linkageDiseq a b / 2 := by
  rw [linkageDiseq_recombinationNext]
  simp only [independentAssortment]
  ring

/-- Unlike single-locus Hardy–Weinberg, two-locus linkage disequilibrium does not vanish in one
    generation whenever `D ≠ 0` and `r < 1` (including Mendel's second law `r = 1/2`). -/
theorem linkageDiseq_not_one_gen {r : unitInterval} (hr1 : (r : ℝ) < 1)
    {P : TwoLocusFreq l₁ l₂} {a : Allele l₁} {b : Allele l₂}
    (hD : P.linkageDiseq a b ≠ 0) :
    (P.recombinationNext r).linkageDiseq a b ≠ 0 := by
  rw [linkageDiseq_recombinationNext]
  exact mul_ne_zero (sub_ne_zero.mpr hr1.ne') hD

/-! ## Bridge to quantitative genetics: diploid dosage covariance equals `2 D` -/

/-- The dose of allele `a`, at the first locus, in the zygote made of two haplotypes. -/
def doseFst (a : Allele l₁) (hh : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂)) : ℝ :=
  (DiploidGenotype.dose a (DiploidGenotype.mk hh.1.1 hh.2.1) : ℝ)

/-- The dose of allele `b`, at the second locus, in the zygote made of two haplotypes. -/
def doseSnd (b : Allele l₂) (hh : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂)) : ℝ :=
  (DiploidGenotype.dose b (DiploidGenotype.mk hh.1.2 hh.2.2) : ℝ)

/-- **Dosages covary by twice the linkage disequilibrium.** Among zygotes formed by random union
    of the two-locus haplotypes `P` (two independent draws, `P.prod P`), the covariance of the
    diploid dosages of allele `a` at the first locus and allele `b` at the second is
    `2 D(a, b)`: gametic linkage disequilibrium is the cross-locus term of the additive variance
    (`Var_linearFit`; Bulmer 1971). -/
theorem cov_dosages_twoLocusRandomUnion (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    (P.prod P).cov (doseFst a) (doseSnd b) = 2 * P.linkageDiseq a b := by
  have hf : doseFst (l₂ := l₂) a =
      fun x => (if x.1.1 = a then (1 : ℝ) else 0) + if x.2.1 = a then 1 else 0 := by
    funext x; simp [doseFst, DiploidGenotype.dose_mk]
  have hg : doseSnd (l₁ := l₁) b =
      fun x => (if x.1.2 = b then (1 : ℝ) else 0) + if x.2.2 = b then 1 else 0 := by
    funext x; simp [doseSnd, DiploidGenotype.dose_mk]
  rw [hf, hg, P.cov_prod_add P (fun h => if h.1 = a then 1 else 0)
    (fun h => if h.2 = b then 1 else 0) (fun h => if h.1 = a then 1 else 0)
    fun h => if h.2 = b then 1 else 0, ← linkageDiseq_eq_cov]
  ring

end TwoLocusFreq

/-! ## Genomes with any number of loci -/

section Genomes

variable {L : Loci}

/-- One generation of random mating: two haplotypes drawn from the pool `P` make a genome, whose
    gametes recombine by `R`. -/
noncomputable def haplotypeNext (R : Recombination L) (P : FreqDist (Haplotype L)) :
    FreqDist (Haplotype L) :=
  (P.prod P).pool fun h => (DiploidGenotype.MultiLocus.ofHaplotypes h.1 h.2).gametes R

/-- The haplotype frequencies at two of the loci of the genome. -/
def twoLocus (P : FreqDist (Haplotype L)) (l₁ l₂ : {x // x ∈ L}) :
    TwoLocusFreq l₁.val l₂.val :=
  P.map fun h => (h l₁, h l₂)

/-- **Recombination at two loci, from the gametes of whole genomes.** After a generation of random
    mating, the haplotype frequencies at two loci are those of recombination at the rate at which
    the gametes separate the two loci, whatever the other loci and their linkage. -/
theorem twoLocus_haplotypeNext (R : Recombination L) (P : FreqDist (Haplotype L))
    (l₁ l₂ : {x // x ∈ L}) :
    twoLocus (haplotypeNext R P) l₁ l₂ =
      (twoLocus P l₁ l₂).recombinationNext (R.rateI l₁ l₂) := by
  refine FreqDist.ext_expect fun x => ?_
  have hpat : ∀ h₁ h₂ : Haplotype L, (R.pattern.expect fun r =>
      x (Haplotype.recombine r h₁ h₂ l₁, Haplotype.recombine r h₁ h₂ l₂)) =
        (1 - R.rate l₁ l₂) * ((x (h₁ l₁, h₁ l₂) + x (h₂ l₁, h₂ l₂)) / 2) +
          R.rate l₁ l₂ * ((x (h₁ l₁, h₂ l₂) + x (h₂ l₁, h₁ l₂)) / 2) := fun h₁ h₂ => by
    have h := R.expect_pair l₁ l₂ fun b₁ b₂ =>
      x (if b₁ then h₁ l₁ else h₂ l₁, if b₂ then h₁ l₂ else h₂ l₂)
    simpa [Haplotype.recombine] using h
  have hswap : (P.expect fun h₁ => P.expect fun h₂ => x (h₂ l₁, h₁ l₂)) =
      P.expect fun h₁ => P.expect fun h₂ => x (h₁ l₁, h₂ l₂) := P.expect_comm P _
  simp only [twoLocus, haplotypeNext, FreqDist.expect_map, FreqDist.expect_pool,
    FreqDist.expect_prod, DiploidGenotype.MultiLocus.expect_gametes, hpat,
    TwoLocusFreq.recombinationNext, FreqDist.expect_mix, TwoLocusFreq.expect_marginal₁,
    TwoLocusFreq.expect_marginal₂, FreqDist.expect_add, FreqDist.expect_const_mul,
    FreqDist.expect_div_const, FreqDist.expect_const, hswap, Recombination.rateI]
  ring

/-- **Every linkage disequilibrium of the genome decays at its own rate.** After `t` generations of
    random mating, the linkage disequilibrium between two loci is `(1 - r)^t D_0`, where `r` is
    the recombination rate between them. -/
theorem linkageDiseq_haplotypeIter (R : Recombination L) (P : FreqDist (Haplotype L))
    (l₁ l₂ : {x // x ∈ L}) (a : Allele l₁.val) (b : Allele l₂.val) (t : ℕ) :
    (twoLocus ((haplotypeNext R)^[t] P) l₁ l₂).linkageDiseq a b =
      (1 - R.rate l₁ l₂) ^ t * (twoLocus P l₁ l₂).linkageDiseq a b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', twoLocus_haplotypeNext,
      TwoLocusFreq.linkageDiseq_recombinationNext, ih, pow_succ']
    simp only [Recombination.rateI]
    ring

/-- Under independent assortment, the linkage disequilibrium between two different loci halves at
    every generation. -/
theorem linkageDiseq_haplotypeNext_free (P : FreqDist (Haplotype L)) {l₁ l₂ : {x // x ∈ L}}
    (h : l₁ ≠ l₂) (a : Allele l₁.val) (b : Allele l₂.val) :
    (twoLocus (haplotypeNext (Recombination.free L) P) l₁ l₂).linkageDiseq a b =
      (twoLocus P l₁ l₂).linkageDiseq a b / 2 := by
  have := linkageDiseq_haplotypeIter (Recombination.free L) P l₁ l₂ a b 1
  rw [Function.iterate_one, Recombination.rate_free h] at this
  rw [this]
  ring

end Genomes
