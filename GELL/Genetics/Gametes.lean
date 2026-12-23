module

public import GELL.Genetics.Genotype
public import GELL.Genetics.Population.AlleleFreq

@[expose] public section

/-!
# Gametes: Mendel's laws

What a diploid genome transmits, as a distribution over the gametes it makes. Every result of the
library that needs segregation or recombination takes it from here.

**The first law.** At a locus, each of the two allele copies of a diploid goes to half of its
gametes (`DiploidGenotype.gametes`; Mendel 1866), so that an allele is carried by half as many
gametes as its dose (`DiploidGenotype.gametes_freq`).

**Several loci.** Across loci, a gamete takes at each locus the allele of one of the two haplotypes
of the genome. Which haplotype, at every locus at once, is a pattern of recombination, and a
genome makes gametes by a distribution over patterns in which the two haplotypes play the same
role (`Recombination`). The first law then holds at every locus, however the loci are linked
(`MultiLocus.map_gametes_at`). Two loci are separated in a share `Recombination.rate` of the
gametes: half of them under independent assortment, the second law (`Recombination.free`,
`Recombination.rate_free`), and none of them when loci are completely linked
(`Recombination.complete`, `Recombination.rate_complete`).

**Families.** An offspring is the union of one gamete from each parent (`MultiLocus.cross`). The
mean dosage of every allele in a family is the mean of its dosages in the two parents, so that
the mean of a family is the mean of its parents for any trait to which alleles add their effects,
whatever the number of loci and their linkage (`MultiLocus.expect_cross_additive`).

**Possible gametes.** A haplotype is a gamete of a genome when it carries, at every locus, one of
the two alleles of the genome (`IsGameteOf`). These are exactly the gametes that the genome makes
with positive probability under independent assortment (`isGameteOf_iff_gametes_free`), and every
gamete that it makes under any linkage is one of them (`isGameteOf_of_gametes_pos`).

## References

* Mendel, G. (1866). Versuche über Pflanzen-Hybriden. *Verh. Naturforsch. Ver. Brünn* 4, 3–47.
-/

/-! ## One locus -/

namespace DiploidGenotype

variable {l : Locus}

/-- **Mendel's first law.** The gametes of a diploid at a locus: each of its two allele copies goes
    to half of them. -/
noncomputable def gametes : DiploidGenotype l → AlleleFreq l :=
  Sym2.lift ⟨fun x y => FreqDist.midpoint (FreqDist.pure x) (FreqDist.pure y),
    fun _ _ => FreqDist.midpoint_comm _ _⟩

/-- The gametes of the genotype made of alleles `x` and `y`. -/
theorem gametes_mk (x y : Allele l) :
    (mk x y).gametes = FreqDist.midpoint (FreqDist.pure x) (FreqDist.pure y) := rfl

/-- The average of a variable over the gametes of a genotype is its average over the two alleles
    of the genotype. -/
@[simp] theorem expect_gametes_mk (v : Allele l → ℝ) (x y : Allele l) :
    (mk x y).gametes.expect v = (v x + v y) / 2 := by
  rw [gametes_mk, FreqDist.expect_midpoint, FreqDist.expect_pure, FreqDist.expect_pure]

/-- Under fair segregation, the share of the gametes that carry an allele is half its dose. -/
theorem gametes_freq (g : DiploidGenotype l) (a : Allele l) :
    g.gametes.freq a = (dose a g : ℝ) / 2 := by
  induction g using DiploidGenotype.ind with
  | h x y =>
    rw [AlleleFreq.freq, ← FreqDist.expect_ite_eq, expect_gametes_mk, dose_mk]
    push_cast
    rfl

/-- The average of a variable over the gametes of a genotype, allele by allele. -/
theorem expect_gametes (g : DiploidGenotype l) (v : Allele l → ℝ) :
    g.gametes.expect v = ∑ a, (dose a g : ℝ) / 2 * v a := by
  simp only [FreqDist.expect, ← gametes_freq]

end DiploidGenotype

/-! ## Several loci -/

/-- How a genome recombines: the probability of each pattern `r`, where `r l` says whether the
    gamete takes at locus `l` the allele of the first haplotype (`true`) or of the second
    (`false`). The two haplotypes play the same role, so that a pattern and its opposite are
    equally likely. -/
structure Recombination (L : Loci) where
  /-- The probability of each pattern. -/
  pattern : FreqDist ({x // x ∈ L} → Bool)
  /-- A pattern is as likely as its opposite. -/
  symm : ∀ r, (pattern.prob fun l => !r l) = pattern.prob r

namespace Recombination

variable {L : Loci}

/-- Averaging over the patterns is averaging over their opposites. -/
theorem expect_not (R : Recombination L) (x : ({x // x ∈ L} → Bool) → ℝ) :
    (R.pattern.expect fun r => x fun l => !r l) = R.pattern.expect x := by
  have hinv : Function.Involutive fun (r : {x // x ∈ L} → Bool) l => !r l :=
    fun r => funext fun l => Bool.not_not (r l)
  exact Fintype.sum_bijective _ hinv.bijective _ _ fun r => by rw [R.symm]

/-- **Fair segregation.** At each locus, a gamete takes the allele of either haplotype with
    probability `1/2`. -/
theorem expect_ite (R : Recombination L) (l : {x // x ∈ L}) (u v : ℝ) :
    (R.pattern.expect fun r => if r l then u else v) = (u + v) / 2 := by
  have h := R.expect_not fun r => if r l then u else v
  have hsum := R.pattern.expect_add (fun r => if r l then u else v)
    fun r => if !r l then u else v
  have hc : (fun r : {x // x ∈ L} → Bool => (if r l then u else v) + if !r l then u else v) =
      fun _ => u + v := by
    funext r
    cases r l <;> simp [add_comm]
  rw [hc, FreqDist.expect_const, h] at hsum
  linarith

/-- The recombination rate between two loci: the share of the gametes that take their alleles
    from different haplotypes. -/
noncomputable def rate (R : Recombination L) (l₁ l₂ : {x // x ∈ L}) : ℝ :=
  R.pattern.expect fun r => if r l₁ = r l₂ then 0 else 1

/-- A recombination rate is not negative. -/
theorem rate_nonneg (R : Recombination L) (l₁ l₂ : {x // x ∈ L}) : 0 ≤ R.rate l₁ l₂ :=
  FreqDist.expect_nonneg fun r => by split_ifs <;> norm_num

/-- A recombination rate is at most `1`. -/
theorem rate_le_one (R : Recombination L) (l₁ l₂ : {x // x ∈ L}) : R.rate l₁ l₂ ≤ 1 := by
  have h := FreqDist.expect_nonneg (p := R.pattern)
    (x := fun r => 1 - if r l₁ = r l₂ then (0 : ℝ) else 1) fun r => by split_ifs <;> norm_num
  rw [FreqDist.expect_sub, FreqDist.expect_const] at h
  exact sub_nonneg.mp h

/-- The recombination rate between two loci, as a number between `0` and `1`. -/
noncomputable def rateI (R : Recombination L) (l₁ l₂ : {x // x ∈ L}) : unitInterval :=
  ⟨R.rate l₁ l₂, R.rate_nonneg l₁ l₂, R.rate_le_one l₁ l₂⟩

/-- What a gamete takes at two loci depends on the pattern through the recombination rate only:
    the two loci come from the same haplotype, either one, or from different haplotypes, in either
    order. -/
theorem expect_pair (R : Recombination L) (l₁ l₂ : {x // x ∈ L}) (f : Bool → Bool → ℝ) :
    (R.pattern.expect fun r => f (r l₁) (r l₂)) =
      (1 - R.rate l₁ l₂) * ((f true true + f false false) / 2) +
        R.rate l₁ l₂ * ((f true false + f false true) / 2) := by
  have hsym := R.expect_not fun r => f (r l₁) (r l₂)
  have hsum := R.pattern.expect_add (fun r => f (r l₁) (r l₂)) fun r => f (!r l₁) (!r l₂)
  have hc : (fun r : {x // x ∈ L} → Bool => f (r l₁) (r l₂) + f (!r l₁) (!r l₂)) =
      fun r => (f true true + f false false) +
        ((f true false + f false true) - (f true true + f false false)) *
          (if r l₁ = r l₂ then 0 else 1) := by
    funext r
    cases r l₁ <;> cases r l₂ <;> simp <;> ring
  rw [hc, FreqDist.expect_add, FreqDist.expect_const, FreqDist.expect_const_mul, hsym] at hsum
  simp only [rate] at hsum ⊢
  linarith

/-- **Mendel's second law.** Independent assortment: every pattern is equally likely. -/
noncomputable def free (L : Loci) : Recombination L where
  pattern := FreqDist.uniform _
  symm _ := rfl

/-- Under independent assortment, two different loci are separated in half of the gametes. -/
theorem rate_free {l₁ l₂ : {x // x ∈ L}} (h : l₁ ≠ l₂) : (free L).rate l₁ l₂ = 1 / 2 := by
  -- Changing the choice at the second locus turns a parental pattern into a recombinant one.
  have hswap : (free L).rate l₁ l₂ =
      (free L).pattern.expect fun r => if r l₁ = r l₂ then 1 else 0 := by
    have hinv : Function.Involutive
        fun r : {x // x ∈ L} → Bool => Function.update r l₂ (!r l₂) := fun r => by
      funext l
      by_cases hl : l = l₂
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    refine Fintype.sum_bijective _ hinv.bijective _ _ fun r => ?_
    simp only [Function.update_self, Function.update_of_ne h]
    cases h₁ : r l₁ <;> cases h₂ : r l₂ <;> simp [free, FreqDist.uniform]
  have hsum := (free L).pattern.expect_add (fun r => if r l₁ = r l₂ then (0 : ℝ) else 1)
    fun r => if r l₁ = r l₂ then 1 else 0
  have hc : (fun r : {x // x ∈ L} → Bool =>
      (if r l₁ = r l₂ then (0 : ℝ) else 1) + if r l₁ = r l₂ then 1 else 0) = fun _ => 1 := by
    funext r
    split_ifs <;> norm_num
  rw [hc, FreqDist.expect_const, ← hswap] at hsum
  simp only [rate] at hsum ⊢
  linarith

/-- Complete linkage: a gamete is one of the two haplotypes of the genome. -/
noncomputable def complete (L : Loci) : Recombination L where
  pattern := FreqDist.midpoint (FreqDist.pure fun _ => true) (FreqDist.pure fun _ => false)
  symm r := by
    have h : ∀ b : Bool, (∀ l, (!r l) = b) ↔ ∀ l, r l = !b := fun b =>
      forall_congr' fun l => by cases r l <;> cases b <;> simp
    simp only [FreqDist.midpoint_prob, FreqDist.pure, funext_iff, h, Bool.not_true,
      Bool.not_false]
    ring

/-- Completely linked loci are never separated. -/
theorem rate_complete (l₁ l₂ : {x // x ∈ L}) : (complete L).rate l₁ l₂ = 0 := by
  rw [rate, complete, FreqDist.expect_midpoint, FreqDist.expect_pure, FreqDist.expect_pure]
  simp

end Recombination

/-- The gamete made of two haplotypes by the pattern `r`: at locus `l`, the allele of the first
    when `r l`, that of the second otherwise. -/
def Haplotype.recombine {L : Loci} (r : {x // x ∈ L} → Bool) (h₁ h₂ : Haplotype L) : Haplotype L :=
  fun l => if r l then h₁ l else h₂ l

namespace DiploidGenotype.MultiLocus

variable {L : Loci}

/-- The gametes of a diploid genome that recombines by `R`. -/
noncomputable def gametes (R : Recombination L) : MultiLocus L → FreqDist (Haplotype L) :=
  Sym2.lift ⟨fun h₁ h₂ => R.pattern.map fun r => Haplotype.recombine r h₁ h₂, fun h₁ h₂ =>
    FreqDist.ext_expect fun x => by
      rw [FreqDist.expect_map, FreqDist.expect_map, ← R.expect_not]
      congr 1
      funext r
      congr 1
      funext l
      cases h : r l <;> simp [Haplotype.recombine, h]⟩

/-- Averaging over the gametes of a genome is averaging over the patterns of recombination. -/
theorem expect_gametes (R : Recombination L) (h₁ h₂ : Haplotype L) (x : Haplotype L → ℝ) :
    ((ofHaplotypes h₁ h₂).gametes R).expect x =
      R.pattern.expect fun r => x (Haplotype.recombine r h₁ h₂) :=
  FreqDist.expect_map _ _ _

/-- **The first law at every locus.** However the loci are linked, the alleles that the gametes of
    a genome carry at a locus are the gametes of its genotype there. -/
theorem map_gametes_at (R : Recombination L) (g : MultiLocus L) (l : {x // x ∈ L}) :
    ((g.gametes R).map fun h => h l) = (g.at l).gametes := by
  induction g using MultiLocus.ind with
  | h h₁ h₂ =>
    refine FreqDist.ext_expect fun v => ?_
    rw [FreqDist.expect_map, expect_gametes, ofHaplotypes_at, expect_gametes_mk,
      ← R.expect_ite l (v (h₁ l)) (v (h₂ l))]
    congr 1
    funext r
    cases h : r l <;> simp [Haplotype.recombine, h]

/-- The share of the gametes of a genome that carry an allele at a locus is half its dose there,
    however the loci are linked. -/
theorem expect_gametes_at (R : Recombination L) (g : MultiLocus L) (l : {x // x ∈ L})
    (a : Allele l.val) :
    ((g.gametes R).expect fun h => if h l = a then 1 else 0) = (dose a (g.at l) : ℝ) / 2 := by
  rw [← gametes_freq, ← map_gametes_at R g l, AlleleFreq.freq, ← FreqDist.expect_ite_eq,
    FreqDist.expect_map]

/-! ### Dosages and families -/

/-- The dosage of the allele `s.2` at the locus `s.1` of a genome, as a real number. -/
def dosage (s : (l : {x // x ∈ L}) × Allele l.val) (g : MultiLocus L) : ℝ :=
  (dose s.2 (g.at s.1) : ℝ)

/-- A genome has the alleles of its two haplotypes. -/
theorem dosage_ofHaplotypes (s : (l : {x // x ∈ L}) × Allele l.val) (h₁ h₂ : Haplotype L) :
    (ofHaplotypes h₁ h₂).dosage s =
      (if h₁ s.1 = s.2 then 1 else 0) + if h₂ s.1 = s.2 then 1 else 0 := by
  rw [dosage, ofHaplotypes_at, dose_mk]
  push_cast
  rfl

/-- The offspring of two parents: the union of a gamete of each. -/
noncomputable def cross (R : Recombination L) (g₁ g₂ : MultiLocus L) : FreqDist (MultiLocus L) :=
  ((g₁.gametes R).prod (g₂.gametes R)).map fun h => ofHaplotypes h.1 h.2

/-- Averaging over a family is averaging over a gamete of each parent. -/
theorem expect_cross (R : Recombination L) (g₁ g₂ : MultiLocus L) (x : MultiLocus L → ℝ) :
    (cross R g₁ g₂).expect x =
      (g₁.gametes R).expect fun h₁ => (g₂.gametes R).expect fun h₂ => x (ofHaplotypes h₁ h₂) := by
  rw [cross, FreqDist.expect_map, FreqDist.expect_prod]

/-- The mean dosage of an allele in a family is the mean of its dosages in the parents, however
    the loci are linked. -/
theorem expect_cross_dosage (R : Recombination L) (g₁ g₂ : MultiLocus L)
    (s : (l : {x // x ∈ L}) × Allele l.val) :
    (cross R g₁ g₂).expect (dosage s) = (g₁.dosage s + g₂.dosage s) / 2 := by
  rw [expect_cross]
  simp only [dosage_ofHaplotypes, FreqDist.expect_add, FreqDist.expect_const, expect_gametes_at]
  rw [dosage, dosage, add_div]

/-- **The mean of a family is the mean of its parents**, for any trait to which the alleles add
    their effects `β`, whatever the number of loci and of alleles, and however the loci are
    linked. -/
theorem expect_cross_additive (R : Recombination L) (g₁ g₂ : MultiLocus L) (z₀ : ℝ)
    (β : (s : (l : {x // x ∈ L}) × Allele l.val) → ℝ) :
    ((cross R g₁ g₂).expect fun g => z₀ + ∑ s, β s * g.dosage s) =
      ((z₀ + ∑ s, β s * g₁.dosage s) + (z₀ + ∑ s, β s * g₂.dosage s)) / 2 := by
  rw [FreqDist.expect_add, FreqDist.expect_const, FreqDist.expect_finsetSum]
  simp only [FreqDist.expect_const_mul]
  rw [show ∀ a b : ℝ, (z₀ + a + (z₀ + b)) / 2 = z₀ + (a + b) / 2 by intros; ring,
    ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [expect_cross_dosage]
  ring

end DiploidGenotype.MultiLocus

/-- The dosage of every allele at every locus, across a population with genomes `G`: the
    predictors of the breeding values of whole genomes. -/
def genomeDosages {L : Loci} {ι : Type*} (G : ι → DiploidGenotype.MultiLocus L) :
    (l : {x // x ∈ L}) × Allele l.val → ι → ℝ :=
  fun s i => (G i).dosage s

/-! ## Possible gametes -/

variable {L : Loci}

/-- A haplotype `h` is a gamete of genome `g` when it carries, at every locus, one of the two
    alleles `g` carries there, whatever the recombination. -/
def IsGameteOf (h : Haplotype L) (g : DiploidGenotype.MultiLocus L) : Prop :=
  ∀ l, ∃ b, g.at l = DiploidGenotype.mk (h l) b

/-- A haplotype is a gamete of the genome made of `h₁` and `h₂` when it carries, at every locus,
    the allele of one of them. -/
theorem isGameteOf_ofHaplotypes_iff (h h₁ h₂ : Haplotype L) :
    IsGameteOf h (DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂) ↔
      ∀ l, h l = h₁ l ∨ h l = h₂ l := by
  refine forall_congr' fun l => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    rw [DiploidGenotype.MultiLocus.ofHaplotypes_at, DiploidGenotype.mk_eq_mk_iff] at hb
    rcases hb with hb | hb
    · exact Or.inl hb.1.symm
    · exact Or.inr hb.2.symm
  · rintro (hl | hl)
    · exact ⟨h₂ l, by rw [hl, DiploidGenotype.MultiLocus.ofHaplotypes_at]⟩
    · exact ⟨h₁ l, by rw [hl, DiploidGenotype.MultiLocus.ofHaplotypes_at, DiploidGenotype.mk_comm]⟩

/-- Every gamete that a genome makes with positive probability is one of its possible gametes,
    however the loci are linked. -/
theorem isGameteOf_of_gametes_pos {R : Recombination L} {h : Haplotype L}
    {g : DiploidGenotype.MultiLocus L} (hpos : 0 < (g.gametes R).prob h) : IsGameteOf h g := by
  induction g using DiploidGenotype.MultiLocus.ind with
  | h h₁ h₂ =>
    obtain ⟨r, rfl, -⟩ := (FreqDist.map_prob_pos_iff _ _ _).mp hpos
    rw [isGameteOf_ofHaplotypes_iff]
    intro l
    cases hr : r l <;> simp [Haplotype.recombine, hr]

/-- The possible gametes of a genome are those it makes with positive probability under
    independent assortment. -/
theorem isGameteOf_iff_gametes_free {h : Haplotype L} {g : DiploidGenotype.MultiLocus L} :
    IsGameteOf h g ↔ 0 < (g.gametes (Recombination.free L)).prob h := by
  refine ⟨fun hg => ?_, isGameteOf_of_gametes_pos⟩
  induction g using DiploidGenotype.MultiLocus.ind with
  | h h₁ h₂ =>
    rw [isGameteOf_ofHaplotypes_iff] at hg
    refine (FreqDist.map_prob_pos_iff _ _ _).mpr ⟨fun l => decide (h l = h₁ l), funext fun l => ?_,
      by simp only [Recombination.free, FreqDist.uniform]; positivity⟩
    by_cases hl : h l = h₁ l
    · simp [Haplotype.recombine, hl]
    · simp [Haplotype.recombine, hl, ((hg l).resolve_left hl).symm]
