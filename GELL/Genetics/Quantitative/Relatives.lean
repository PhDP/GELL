module

public import GELL.Genetics.Quantitative.GeneticArchitecture
public import GELL.Genetics.Quantitative.Heritability
public import GELL.Genetics.Quantitative.MendelianTransmission

@[expose] public section

/-!
# Resemblance between relatives

What heritability means for families (Fisher 1918; Falconer & Mackay 1996, ch. 9–10).

**Offspring and parents.** When parents pair at random, the regression of offspring on the mean of
their two parents is the heritability of the trait (`regressionSlope_offspring_midparent`), and
the regression on one parent is half of it (`regressionSlope_offspring_parent`). The offspring
enter through the mean of their family, which is the mean of the breeding values of the parents
by Mendel's laws, for a trait that any number of linked loci affect
(`expect_cross_predictedValue`). What families share beside the genes of their parents, such as a
common environment, adds its own regression on the parents, and nothing when it does not depend on
them (`regressionSlope_offspring_midparent_add`).

**Covariances between relatives.** At a locus in Hardy–Weinberg proportions, with any number of
alleles and any dominance, relatives covary by the parts of the genetic variance that they share:
`V_A / 2` between parent and offspring (`cov_parentOffspring`), `V_A / 4` between half sibs
(`cov_halfSibs`), and `V_A / 2 + V_D / 4` between full sibs (`cov_fullSibs`), to which a common
environment adds `V_Ec` (`cov_phenotypes_of_relatives`). The covariance between the members of a
family is the variance among the means of the families (`cov_family`).

## References

* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
-/

/-! ## Offspring and parents -/

section Midparent

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The midparent value of every possible pair of parents, with the values `y` in one sex and `z`
    in the other. In a population of hermaphrodites, `y = z`. -/
noncomputable def midparent (y : ι → ℝ) (z : κ → ℝ) : ι × κ → ℝ :=
  fun p => (y p.1 + z p.2) / 2

variable [Nonempty ι] [Nonempty κ]

/-- Midparent values covary by a quarter of the covariance among fathers plus a quarter of that
    among mothers. -/
theorem Cov_midparent (x y : ι → ℝ) (u v : κ → ℝ) :
    Cov[midparent x u, midparent y v] = (Cov[x, y] + Cov[u, v]) / 4 := by
  have hform : ∀ (a : ι → ℝ) (b : κ → ℝ),
      midparent a b = fun p => 1 / 2 * (a p.1 + b p.2) := fun a b => by
    funext p
    rw [midparent]
    ring
  rw [hform x u, hform y v, Cov_const_mul_left, Cov_const_mul_right, Cov_add_left',
    Cov_add_right', Cov_add_right', Cov_fst_fst, Cov_snd_snd, Cov_fst_snd,
    Cov_comm (fun p : ι × κ => u p.2), Cov_fst_snd]
  ring

/-- **Random mating halves the variance.** The variance of the midparent value is half that of the
    trait, when it has the same variance in both sexes. -/
theorem Var_midparent (y : ι → ℝ) (z : κ → ℝ) :
    Var[midparent y z] = (Var[y] + Var[z]) / 4 := by
  rw [← Cov_self, Cov_midparent, Cov_self, Cov_self]

/-- **The regression of offspring on midparent.** Let `A` be a part of the trait `z` that parents
    transmit and that satisfies Fisher's identity `Cov[z, A] = Var[A]`, as breeding values do.
    Parents pair at random, and the mean of a family is the mean of the transmitted parts of its
    parents: it regresses on the mean trait of the parents with the slope `Var[A] / Var[z]`, both
    variances being summed over the two sexes. -/
theorem regressionSlope_midparent {y A : ι → ℝ} {z B : κ → ℝ} (hA : Cov[y, A] = Var[A])
    (hB : Cov[z, B] = Var[B]) :
    regressionSlope (midparent y z) (midparent A B) = (Var[A] + Var[B]) / (Var[y] + Var[z]) := by
  rw [regressionSlope, Cov_midparent, Var_midparent, hA, hB,
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **Heritability is the regression of offspring on midparent** (Fisher 1918; Falconer & Mackay
    1996, ch. 10), for the breeding value on any set of predictors, such as the dosages of every
    allele at every locus (`genomeDosages`). By Mendel's laws, the mean of a family is then the
    mean of the breeding values of its parents (`expect_cross_predictedValue`). -/
theorem regressionSlope_offspring_midparent {K : Type*} [Fintype K] (x : K → ι → ℝ) (z : ι → ℝ) :
    regressionSlope (midparent z z) (midparent (jointBreedingValue x z) (jointBreedingValue x z)) =
      generalHeritability x z := by
  rw [regressionSlope_midparent (Cov_self_jointBreedingValue x z)
    (Cov_self_jointBreedingValue x z), generalHeritability, ← two_mul, ← two_mul,
    mul_div_mul_left _ _ two_ne_zero]

/-- The regression of offspring on one parent is half the heritability: the other parent, which
    pairs at random, gives the other half of the genes. -/
theorem regressionSlope_offspring_parent {K : Type*} [Fintype K] (x : K → ι → ℝ) (z : ι → ℝ) :
    regressionSlope (fun p : ι × ι => z p.1)
        (midparent (jointBreedingValue x z) (jointBreedingValue x z)) =
      generalHeritability x z / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = jointBreedingValue x z := ⟨_, rfl⟩
  have hform : midparent A A = fun p : ι × ι => 1 / 2 * (A p.1 + A p.2) := by
    funext p
    rw [midparent]
    ring
  rw [regressionSlope, ← hA, hform, Cov_const_mul_right, Cov_add_right', Cov_fst_fst, Cov_fst_snd,
    ← Cov_self, Cov_fst_fst, Cov_self, hA, Cov_self_jointBreedingValue, generalHeritability]
  ring

/-- **What families share beside genes.** Let families also differ by `c`, such as a common
    environment or the dominance deviation of the family. The regression of offspring on midparent
    is the heritability plus the regression of `c` on the parents, which vanishes when the shared
    part does not depend on them. Parents that shape the environment of their offspring by their
    own phenotype raise the resemblance without any gene. -/
theorem regressionSlope_offspring_midparent_add {K : Type*} [Fintype K] (x : K → ι → ℝ)
    (z : ι → ℝ) (c : ι × ι → ℝ) :
    regressionSlope (midparent z z)
        (midparent (jointBreedingValue x z) (jointBreedingValue x z) + c) =
      generalHeritability x z + regressionSlope (midparent z z) c := by
  rw [regressionSlope_add, regressionSlope_offspring_midparent]

end Midparent

/-! ## Covariances between relatives at a locus -/

section Locus

open DiploidGenotype

variable {l : Locus}

/-- **The covariance between the members of a family is the variance among the means of the
    families.** Draw a family by `w`, then two of its members independently. -/
theorem cov_family {κ R : Type*} [Fintype κ] [Fintype R] (w : FreqDist κ) (P : κ → FreqDist R)
    (x : R → ℝ) :
    ((w.pool fun k => (P k).prod (P k)).cov (fun r => x r.1) fun r => x r.2) =
      w.var fun k => (P k).expect x := by
  rw [FreqDist.cov, FreqDist.expect_pool, FreqDist.expect_pool, FreqDist.expect_pool,
    FreqDist.var_eq]
  simp only [FreqDist.expect_prod_mul, FreqDist.expect_prod_fst, FreqDist.expect_prod_snd, sq]

/-- The mean value of the genotypes that carry an allele: the other allele is drawn from the
    pool. -/
def alleleMean (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) (a : Allele l) : ℝ :=
  p.expect fun b => v (mk a b)

/-- The additive genetic variance at a locus in Hardy–Weinberg proportions: that of the two mean
    effects that a genotype adds (`V_A = 2 Var(α)`). -/
def locusAdditiveVariance (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) : ℝ :=
  2 * p.var (alleleMean p v)

/-- The dominance variance at a locus in Hardy–Weinberg proportions: what the additive variance
    leaves of the genotypic variance. -/
def locusDominanceVariance (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) : ℝ :=
  (hardyWeinberg p).var v - locusAdditiveVariance p v

/-- At a biallelic locus, the additive variance is `2pqα²`. -/
theorem locusAdditiveVariance_biallelic (b : BiallelicLocus) (p : AlleleFreq b.locus)
    (m a d : ℝ) :
    locusAdditiveVariance p (b.genotypicVal m a d) =
      2 * p.freq b.allele₁ * p.freq b.allele₂ * b.averageEffect p a d ^ 2 := by
  have hq : p.prob b.allele₂ = 1 - p.prob b.allele₁ := by
    have := b.freq_add_eq_one p
    simp only [AlleleFreq.freq] at this
    linarith
  simp only [locusAdditiveVariance, FreqDist.var_eq, FreqDist.expect, alleleMean, b.sum_alleles,
    mk_comm b.allele₂ b.allele₁, b.genotypicVal_AA, b.genotypicVal_Aa, b.genotypicVal_aa,
    BiallelicLocus.averageEffect, AlleleFreq.freq, hq]
  ring

/-- At a biallelic locus, the dominance variance is `(2pqd)²`. -/
theorem locusDominanceVariance_biallelic (b : BiallelicLocus) (p : AlleleFreq b.locus)
    (m a d : ℝ) :
    locusDominanceVariance p (b.genotypicVal m a d) =
      (2 * p.freq b.allele₁ * p.freq b.allele₂ * d) ^ 2 := by
  rw [locusDominanceVariance, locusAdditiveVariance_biallelic, b.varGenotypic_hardyWeinberg]
  ring

/-- The mean over the alleles of the pool of the mean values that go with them is the mean of the
    population. -/
theorem expect_alleleMean (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) :
    p.expect (alleleMean p v) = (hardyWeinberg p).expect v :=
  (expect_hardyWeinberg p v).symm

/-- The offspring of a genotype by a mate drawn from the population have the mean of the two
    values that go with its alleles. -/
theorem expect_offspring_of_random_mate (p : AlleleFreq l) (v : DiploidGenotype l → ℝ)
    (g : DiploidGenotype l) :
    (twoSexZygotes g.gametes p).expect v = g.gametes.expect (alleleMean p v) :=
  expect_twoSexZygotes _ _ v

/-- A parent, and its offspring by a mate drawn from the population. -/
noncomputable def parentOffspring (p : AlleleFreq l) :
    FreqDist (DiploidGenotype l × DiploidGenotype l) :=
  (hardyWeinberg p).pool fun g => (FreqDist.pure g).prod (twoSexZygotes g.gametes p)

/-- Two offspring of the same parent by different mates. -/
noncomputable def halfSibs (p : AlleleFreq l) :
    FreqDist (DiploidGenotype l × DiploidGenotype l) :=
  (hardyWeinberg p).pool fun g => (twoSexZygotes g.gametes p).prod (twoSexZygotes g.gametes p)

/-- Two offspring of the same two parents. -/
noncomputable def fullSibs (p : AlleleFreq l) :
    FreqDist (DiploidGenotype l × DiploidGenotype l) :=
  ((hardyWeinberg p).prod (hardyWeinberg p)).pool fun g =>
    (mendelianSegregation g.1 g.2).prod (mendelianSegregation g.1 g.2)

/-- **Parent and offspring** covary by `V_A / 2`, whatever the dominance: an offspring receives one
    allele of its parent, and no genotype. -/
theorem cov_parentOffspring (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) :
    ((parentOffspring p).cov (fun g => v g.1) fun g => v g.2) = locusAdditiveVariance p v / 2 := by
  -- The two alleles of the parent play the same role.
  have hswap : (p.expect fun a => p.expect fun b => v (mk a b) * alleleMean p v b) =
      p.expect fun a => p.expect fun b => v (mk a b) * alleleMean p v a := by
    rw [FreqDist.expect_comm]
    simp only [mk_comm]
  have hone : (p.expect fun a => p.expect fun b => v (mk a b) * alleleMean p v a) =
      p.expect fun a => alleleMean p v a ^ 2 := by
    refine congrArg p.expect (funext fun a => ?_)
    rw [show (fun b => v (mk a b) * alleleMean p v a) = fun b => alleleMean p v a * v (mk a b) from
      funext fun b => mul_comm _ _, FreqDist.expect_const_mul, sq]
    rfl
  have h : (p.expect fun a => p.expect fun b =>
      v (mk a b) * ((alleleMean p v a + alleleMean p v b) / 2)) =
        p.expect fun a => alleleMean p v a ^ 2 := by
    have e : ∀ a b, v (mk a b) * ((alleleMean p v a + alleleMean p v b) / 2) =
        (v (mk a b) * alleleMean p v a + v (mk a b) * alleleMean p v b) / 2 := by intros; ring
    simp only [e, FreqDist.expect_div_const, FreqDist.expect_add, hswap, hone]
    ring
  rw [FreqDist.cov, parentOffspring]
  simp only [FreqDist.expect_pool, FreqDist.expect_prod_mul, FreqDist.expect_prod_fst,
    FreqDist.expect_prod_snd, FreqDist.expect_pure, expect_offspring_of_random_mate]
  rw [expect_hardyWeinberg, expect_hardyWeinberg p fun g => g.gametes.expect (alleleMean p v),
    ← expect_alleleMean]
  simp only [expect_gametes_mk, h, FreqDist.expect_div_const, FreqDist.expect_add,
    FreqDist.expect_const]
  rw [locusAdditiveVariance, FreqDist.var_eq]
  ring

/-- **Half sibs** covary by `V_A / 4`. -/
theorem cov_halfSibs (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) :
    ((halfSibs p).cov (fun g => v g.1) fun g => v g.2) = locusAdditiveVariance p v / 4 := by
  rw [halfSibs, cov_family]
  simp only [expect_offspring_of_random_mate]
  rw [hardyWeinberg, twoSexZygotes, FreqDist.var_map]
  simp only [expect_gametes_mk]
  rw [FreqDist.var_prod_midpoint, locusAdditiveVariance]
  ring

/-- The mean square of the mean of two independent draws. -/
private theorem expect_sq_midpoint {R : Type*} [Fintype R] (p : FreqDist R) (f : R → ℝ) :
    (p.expect fun a => p.expect fun b => ((f a + f b) / 2) ^ 2) =
      ((p.expect fun a => f a ^ 2) + p.expect f ^ 2) / 2 := by
  have h := p.var_prod_midpoint f
  rw [FreqDist.var_eq, FreqDist.var_eq, FreqDist.expect_prod, FreqDist.expect_prod] at h
  simp only [FreqDist.expect_div_const, FreqDist.expect_add, FreqDist.expect_const] at h
  linarith

/-- **Full sibs** covary by `V_A / 2 + V_D / 4`: they share the mean effects of the alleles of both
    parents, and the whole genotype one time in four. -/
theorem cov_fullSibs (p : AlleleFreq l) (v : DiploidGenotype l → ℝ) :
    ((fullSibs p).cov (fun g => v g.1) fun g => v g.2) =
      locusAdditiveVariance p v / 2 + locusDominanceVariance p v / 4 := by
  -- The mean of a family, over the four genotypes that its parents can make.
  have hmean : ∀ a b c d : Allele l, (mendelianSegregation (mk a b) (mk c d)).expect v =
      ((v (mk a c) + v (mk a d)) / 2 + (v (mk b c) + v (mk b d)) / 2) / 2 := fun a b c d => by
    rw [mendelianSegregation, expect_twoSexZygotes, expect_gametes_mk, expect_gametes_mk,
      expect_gametes_mk]
  have hsq : (((hardyWeinberg p).prod (hardyWeinberg p)).expect fun g =>
      (mendelianSegregation g.1 g.2).expect v ^ 2) =
        ((hardyWeinberg p).expect (fun g => v g ^ 2) +
          2 * (p.expect fun a => alleleMean p v a ^ 2) + (hardyWeinberg p).expect v ^ 2) / 4 := by
    rw [FreqDist.expect_prod, FreqDist.expect_comm, expect_hardyWeinberg]
    simp only [expect_hardyWeinberg p, hmean]
    -- Over the alleles of the first parent, then over those of the second.
    simp only [expect_sq_midpoint p, FreqDist.expect_div_const, FreqDist.expect_add]
    have h1 : (p.expect fun c => p.expect fun d => p.expect fun a =>
        ((v (mk a c) + v (mk a d)) / 2) ^ 2) =
          (((p.expect fun a => p.expect fun b => v (mk a b) ^ 2)) +
            p.expect fun a => alleleMean p v a ^ 2) / 2 := by
      rw [show (p.expect fun c => p.expect fun d => p.expect fun a =>
          ((v (mk a c) + v (mk a d)) / 2) ^ 2) = p.expect fun a => p.expect fun c =>
            p.expect fun d => ((v (mk a c) + v (mk a d)) / 2) ^ 2 by
        rw [FreqDist.expect_comm]
        rw [FreqDist.expect_comm p p fun d c => p.expect fun a =>
          ((v (mk a c) + v (mk a d)) / 2) ^ 2]
        rw [FreqDist.expect_comm p p fun a c => p.expect fun d =>
          ((v (mk a c) + v (mk a d)) / 2) ^ 2]
        exact congrArg p.expect (funext fun c => FreqDist.expect_comm _ _ _)]
      simp only [expect_sq_midpoint p, FreqDist.expect_div_const, FreqDist.expect_add]
      rfl
    have hm : ∀ c, (p.expect fun a => v (mk a c)) = alleleMean p v c := fun c => by
      simp only [alleleMean, mk_comm c]
    have h2 : p.expect (alleleMean p v) = p.expect fun a => p.expect fun b => v (mk a b) := rfl
    rw [h1]
    simp only [hm]
    rw [show (p.expect fun a => alleleMean p v a) = p.expect (alleleMean p v) from rfl, h2]
    ring
  have hfst : (((hardyWeinberg p).prod (hardyWeinberg p)).expect fun g =>
      (mendelianSegregation g.1 g.2).expect v) = (hardyWeinberg p).expect v := by
    rw [FreqDist.expect_prod, expect_hardyWeinberg]
    simp only [expect_hardyWeinberg p, hmean, FreqDist.expect_div_const, FreqDist.expect_add,
      FreqDist.expect_const]
    ring
  rw [fullSibs, cov_family, FreqDist.var_eq, hsq, hfst, locusDominanceVariance,
    locusAdditiveVariance, FreqDist.var_eq, FreqDist.var_eq, expect_alleleMean]
  ring

/-- **The common environment.** When the environments of two relatives are drawn by `q` whatever
    their genotypes, their phenotypes covary by what their genotypes share plus what their
    environments share, the variance `V_Ec` of the common environment: for full sibs reared
    together, `V_A / 2 + V_D / 4 + V_Ec`. -/
theorem cov_phenotypes_of_relatives {Ω : Type*} [Fintype Ω]
    (relatives : FreqDist (DiploidGenotype l × DiploidGenotype l)) (q : FreqDist Ω)
    (v : DiploidGenotype l → ℝ) (e₁ e₂ : Ω → ℝ) :
    ((relatives.prod q).cov (fun x => v x.1.1 + e₁ x.2) fun x => v x.1.2 + e₂ x.2) =
      relatives.cov (fun g => v g.1) (fun g => v g.2) + q.cov e₁ e₂ :=
  FreqDist.cov_prod_add relatives q (fun g => v g.1) (fun g => v g.2) e₁ e₂

end Locus
