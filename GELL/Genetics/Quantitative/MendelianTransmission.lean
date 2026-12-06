module

public import GELL.Genetics.Genotype
public import GELL.Genetics.Population.GeneSelection
public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Genetics.Quantitative.Robertson

@[expose] public section

/-!
# Mendelian transmission

Derives the transmission rule behind Robertson's theorem (`δ = -e`) and diploid gene selection
(`δ = 0`; Queller 2017) from Mendel's first law (Mendel 1866) at an autosomal diploid locus, both
for a focal allele `a` (exact at a biallelic locus, or a single focal allele's additive projection
at a multi-allelic locus) and, with one predictor per allele, for every allele at a single locus
(`robertsonTheorem_multi_of_mendelian`). Other loci are treated as non-transmitted, so the trait's
heritable variation must lie at the locus. Descendants are counted as gametes (Price 1970). A
diploid transmits each of its two allele copies to half of its gametes in expectation
(`mendelianMean`), and a gamete carrying allele `b` transmits `𝔼[z]` plus twice the additive effect
of `b` on the parents' regression of the trait on allelic dosage (`gameteValue`), so that a
zygote's additive value is the mean of its two gametes.

The definitions make six assumptions explicit:
1. autosomal segregation is fair (dropped in `priceTheorem_gameteShare` and
   `realized_gametes_price_robertson`, where `2 s - x` captures both meiotic drive and
   finite-sample Mendelian sampling drift);
2. gametes carry alleles only, so dominance, epistasis, and environmental effects are not
   transmitted;
3. the parents' regression (mean and slope) also applies to their gametes, so average effects do
   not shift between generations (at a locus with dominance `d ≠ 0`, even under random mating,
   finite allele-frequency change `Δp` shifts average effects by `-2 d Δp` and leaves a quadratic
   discrepancy `-2 d (Δp)²`);
4. offspring phenotypes have zero mean deviation from the parents' additive regression across
   generations (e.g., constant inbreeding `F_IS` when dominance `d ≠ 0`, avoiding the inbreeding-
   depression shift `-2pq ΔF d`; each generation's mean deviation from its *own* least-squares
   breeding value is always `0` by `𝔼_breedingResidual`);
5. the genetic predictor does not covary with the environment (`Cov[x, E] = 0`); otherwise gametes
   carry their parents' genotype–environment association;
6. the mean environment does not change between generations (otherwise add `ΔE`, as in
   `robertsonTheorem_with_envChange`).

## References

* Mendel, G. (1866). Versuche über Pflanzen-Hybriden. *Verh. Naturforsch. Ver. Brünn* 4, 3–47.
* Price, G. R. (1970). Selection and covariance. *Nature* 227, 520–521.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {l : Locus}

/-- Mendel's first law: a diploid transmits each of its two allele copies to half of
    its gametes. `mendelianMean v g` is the mean of `v` over the gametes of `g`. -/
noncomputable def mendelianMean (v : Allele l → ℝ) : DiploidGenotype l → ℝ :=
  Sym2.lift ⟨fun x y => (v x + v y) / 2, fun _ _ => by ring⟩

@[simp] theorem mendelianMean_mk (v : Allele l → ℝ) (x y : Allele l) :
    mendelianMean v (DiploidGenotype.mk x y) = (v x + v y) / 2 := rfl

/-- Under fair segregation, the share of a parent's gametes carrying `a` is half its
    dosage. -/
theorem mendelianMean_indicator (a : Allele l) (G : DiploidGenotype l) :
    mendelianMean (fun b => if b = a then (1 : ℝ) else 0) G =
      (DiploidGenotype.dose a G : ℝ) / 2 := by
  induction G using DiploidGenotype.ind with
  | h x y =>
    simp only [mendelianMean_mk, DiploidGenotype.dose_mk]
    split_ifs <;> norm_num

/-- `mendelianMean` as a dosage-weighted sum: each allele `a` makes up `dose a G / 2` of the
    gametes of `G`. -/
theorem mendelianMean_eq_sum_dose (v : Allele l → ℝ) (G : DiploidGenotype l) :
    mendelianMean v G = ∑ a, (DiploidGenotype.dose a G : ℝ) / 2 * v a := by
  induction G using DiploidGenotype.ind with
  | h x y =>
    simp only [mendelianMean_mk, DiploidGenotype.dose_mk]
    push_cast
    simp only [add_div, add_mul, Finset.sum_add_distrib, ite_div, ite_mul, zero_div, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- `mendelianSegregation` (`HardyWeinberg.lean`) is `mendelianMean` applied once per parent:
    averaging any `F` over the offspring of `g₁ × g₂` averages it over a gamete of `g₁` and an
    independent gamete of `g₂`, so both modules rest on the same law. -/
theorem sum_mul_mendelianSegregation (g₁ g₂ : DiploidGenotype l) (F : DiploidGenotype l → ℝ) :
    ∑ g, F g * mendelianSegregation g₁ g₂ g =
      mendelianMean (fun a => mendelianMean (fun b => F (DiploidGenotype.mk a b)) g₂) g₁ := by
  have hfib : ∑ g, F g * mendelianSegregation g₁ g₂ g =
      ∑ ab : Allele l × Allele l, F (DiploidGenotype.mk ab.1 ab.2) *
        ((DiploidGenotype.dose ab.1 g₁ : ℝ) / 2 * ((DiploidGenotype.dose ab.2 g₂ : ℝ) / 2)) := by
    unfold mendelianSegregation
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ (fun ab : Allele l × Allele l =>
      DiploidGenotype.mk ab.1 ab.2)]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun ab hab => ?_
    rw [(Finset.mem_filter.mp hab).2]
  rw [hfib, mendelianMean_eq_sum_dose, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mendelianMean_eq_sum_dose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Allelic dosage of `a` across the population: `dosage a g i = dose a (g i)`. -/
noncomputable def dosage (a : Allele l) (g : ι → DiploidGenotype l) : ι → ℝ :=
  fun i => (DiploidGenotype.dose a (g i) : ℝ)

/-- The value transmitted by a gamete carrying allele `b`: `𝔼[z]` plus twice the average effect
    of `b` on the parents' regression of `z` on dosage of `a`, so that a zygote's additive value
    is the mean of the values of its two gametes. -/
noncomputable def gameteValue (a : Allele l) (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (b : Allele l) : ℝ :=
  𝔼[z] + regressionSlope (dosage a g) z *
    (2 * (if b = a then 1 else 0) - 𝔼[dosage a g])

/-- Mean change from parent `i` to its gametes under Mendelian segregation. -/
noncomputable def mendelianTransmission (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) : ι → ℝ :=
  fun i => mendelianMean (gameteValue a g z) (g i) - z i

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- Mendel's first law gives Robertson's transmission rule: the mean change from a
    parent to its gametes is minus its residual, `δ = -e`. -/
theorem mendelianTransmission_eq (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) :
    mendelianTransmission a g z = -breedingResidual (dosage a g) z := by
  funext i
  have h : ∀ G : DiploidGenotype l, mendelianMean (gameteValue a g z) G =
      𝔼[z] + regressionSlope (dosage a g) z *
        ((DiploidGenotype.dose a G : ℝ) - 𝔼[dosage a g]) := by
    intro G
    induction G using DiploidGenotype.ind with
    | h x y =>
      simp only [mendelianMean_mk, gameteValue, DiploidGenotype.dose_mk]
      split_ifs <;> push_cast <;> ring
  simp only [mendelianTransmission, h, Pi.neg_apply, breedingResidual, breedingValue,
    Pi.sub_apply, dosage]
  ring

/-- Robertson's theorem from Mendel's first law: counting gametes as descendants, the
    Price theorem gives Robertson's theorem without assuming the transmission rule. The
    trait's heritable variation must lie in the dosage of `a`: other alleles and other loci
    are treated as non-transmitted (`robertsonTheorem_multi_of_mendelian` covers every
    allele at the locus). -/
theorem robertsonTheorem_of_mendelian (w z : ι → ℝ) (a : Allele l)
    (g : ι → DiploidGenotype l) :
    priceTheorem w z (mendelianTransmission a g z) =
      robertsonTheorem w (dosage a g) z :=
  robertsonTheorem_derivation w (dosage a g) z _ (mendelianTransmission_eq a g z)

/-! ## Every allele at the locus -/

/-- The dosage of every allele at the locus: `alleleDosages g b i = dose b (g i)`. -/
noncomputable def alleleDosages (g : ι → DiploidGenotype l) : Allele l → ι → ℝ :=
  fun b => dosage b g

/-- The value transmitted by a gamete carrying allele `c`, with one predictor per allele:
    `𝔼[z] + ∑ b, β b * (2 * 1_{c = b} - 𝔼[dosage b g])`, equivalently
    `𝔼[z] + 2 (β c - ∑ b, p_b β b)` (twice Fisher's average effect `α_c`, invariant to shifting
    `β` by a constant). A zygote's additive value is the mean of the values of its two gametes. -/
noncomputable def multiGameteValue (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (β : Allele l → ℝ) (c : Allele l) : ℝ :=
  𝔼[z] + ∑ b, β b * (2 * (if c = b then 1 else 0) - 𝔼[dosage b g])

/-- Mean change from parent `i` to its gametes under Mendelian segregation, with one
    predictor per allele. -/
noncomputable def multiMendelianTransmission (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (β : Allele l → ℝ) : ι → ℝ :=
  fun i => mendelianMean (multiGameteValue g z β) (g i) - z i

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- Mendel's first law gives Robertson's transmission rule at a multi-allelic locus: the
    mean change from a parent to its gametes is minus its multiple-regression residual. -/
theorem multiMendelianTransmission_eq (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (β : Allele l → ℝ) :
    multiMendelianTransmission g z β =
      -generalMultiBreedingResidual (alleleDosages g) z β := by
  funext i
  have h : ∀ G : DiploidGenotype l, mendelianMean (multiGameteValue g z β) G =
      𝔼[z] + ∑ b, β b * ((DiploidGenotype.dose b G : ℝ) - 𝔼[dosage b g]) := by
    intro G
    induction G using DiploidGenotype.ind with
    | h x y =>
      simp only [mendelianMean_mk, multiGameteValue, DiploidGenotype.dose_mk]
      rw [show ∀ A S T : ℝ, (A + S + (A + T)) / 2 = A + (S + T) / 2 by intros; ring,
        ← Finset.sum_add_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
  simp only [multiMendelianTransmission, h, Pi.neg_apply, generalMultiBreedingResidual,
    generalMultiBreedingValue, Pi.sub_apply, alleleDosages, dosage]
  ring

/-- Robertson's theorem at a multi-allelic locus from Mendel's first law: counting gametes
    as descendants, the Price theorem gives `robertsonTheorem_multi` with one predictor per
    allele. The identity holds for any coefficients `β`; with `β` solving the normal
    equations (`IsNormalEquations (alleleDosages g) z β`), `generalMultiBreedingValue` is
    the breeding value at the locus, so the transmission-rule derivation covers every allele
    at a single locus (under the six Mendelian assumptions). Other loci are still treated as
    non-transmitted. -/
theorem robertsonTheorem_multi_of_mendelian (w z : ι → ℝ) (g : ι → DiploidGenotype l)
    (β : Allele l → ℝ) :
    priceTheorem w z (multiMendelianTransmission g z β) =
      robertsonTheorem_multi w (alleleDosages g) z β :=
  robertsonTheorem_multi_derivation w (alleleDosages g) z _ β
    (multiMendelianTransmission_eq g z β)

/-! ## Meiotic drive -/

/-- Mean change from parent `i` to its gametes when a share `s i` of them carries `a`.
    Fair segregation is `s i = dosage a g i / 2`; meiotic drive is any other share. -/
noncomputable def shareTransmission (a : Allele l) (g : ι → DiploidGenotype l)
    (z s : ι → ℝ) : ι → ℝ :=
  fun i => 𝔼[z] + regressionSlope (dosage a g) z * (2 * s i - 𝔼[dosage a g]) - z i

/-- With meiotic drive, the Price theorem equals Robertson's theorem plus a drive term,
    which vanishes when the excess transmission `2 s - x` of the focal allele averages
    to zero once weighted by fitness (`𝔼[w (2 s - x)] = 0`). -/
theorem priceTheorem_gameteShare (w z s : ι → ℝ) (a : Allele l)
    (g : ι → DiploidGenotype l) :
    priceTheorem w z (shareTransmission a g z s) =
      robertsonTheorem w (dosage a g) z + (1 / 𝔼[w]) *
        (regressionSlope (dosage a g) z *
          𝔼[fun i => w i * (2 * s i - dosage a g i)]) := by
  set x := dosage a g
  set β := regressionSlope x z
  have hCov : Cov[w, z] =
      Cov[w, breedingValue x z] + Cov[w, breedingResidual x z] := by
    conv_lhs => rw [← breedingValue_add_breedingResidual x z]
    exact Cov_add_right w _ _
  have hsplit : (fun i => w i * shareTransmission a g z s i) =
      fun i => -(w i * breedingResidual x z i) + β * (w i * (2 * s i - x i)) := by
    funext i
    simp only [shareTransmission, breedingResidual, breedingValue, Pi.sub_apply]
    ring
  have hwδ : 𝔼[fun i => w i * shareTransmission a g z s i] =
      -Cov[w, breedingResidual x z] + β * 𝔼[fun i => w i * (2 * s i - x i)] := by
    rw [hsplit, 𝔼_add', 𝔼_neg', 𝔼_const_mul, Cov_eq_sub, 𝔼_breedingResidual,
      mul_zero, sub_zero]
  unfold priceTheorem robertsonTheorem
  rw [hCov, hwδ]
  ring

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
/-- Fair segregation removes the drive term: with the Mendelian share, which is half
    the dosage (`mendelianMean_indicator`), `shareTransmission` is
    `mendelianTransmission`. -/
theorem shareTransmission_mendelian (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) :
    shareTransmission a g z
        (fun i => mendelianMean (fun b => if b = a then (1 : ℝ) else 0) (g i)) =
      mendelianTransmission a g z := by
  funext i
  have h : ∀ G : DiploidGenotype l, mendelianMean (gameteValue a g z) G =
      𝔼[z] + regressionSlope (dosage a g) z *
        (2 * mendelianMean (fun b => if b = a then (1 : ℝ) else 0) G -
          𝔼[dosage a g]) := by
    intro G
    induction G using DiploidGenotype.ind with
    | h x y =>
      simp only [mendelianMean_mk, gameteValue]
      ring
  simp only [shareTransmission, mendelianTransmission, h]

/-! ## Realized gamete counts: bridging `priceTheorem_derivation` to Robertson's theorem -/

omit [Nonempty ι] in
/-- First-principles bridge from realized integer gamete counts (`priceTheorem_derivation`)
    to Robertson's theorem plus the realized segregation deviation `2 s - x` (capturing both
    meiotic drive and finite-sample Mendelian sampling drift). -/
theorem realized_gametes_price_robertson (W : ι → ℕ) (hW : ∃ i, W i ≠ 0)
    (g : ι → DiploidGenotype l) (z : ι → ℝ) (a : Allele l)
    (gametes : (i : ι) → Fin (W i) → Allele l) :
    let s : ι → ℝ := fun i => 𝔼[fun j : Fin (W i) => if gametes i j = a then (1 : ℝ) else 0]
    (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
        (∑ i, ∑ j : Fin (W i), gameteValue a g z (gametes i j)) - 𝔼[z]
      = robertsonTheorem (fun i => (W i : ℝ)) (dosage a g) z +
          (1 / 𝔼[fun i => (W i : ℝ)]) *
            (regressionSlope (dosage a g) z *
              𝔼[fun i => (W i : ℝ) * (2 * s i - dosage a g i)]) := by
  intro s
  have : Nonempty ι := ⟨hW.choose⟩
  have hprice :=
    priceTheorem_derivation W hW z (fun i j => gameteValue a g z (gametes i j) - z i)
  have hterm : (fun i => (W i : ℝ) * 𝔼[fun j : Fin (W i) => gameteValue a g z (gametes i j) - z i]) =
      fun i => (W i : ℝ) * shareTransmission a g z s i := by
    funext i
    rcases eq_or_ne (W i) 0 with h0 | hne
    · simp [h0]
    · have : Nonempty (Fin (W i)) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      congr 1
      unfold gameteValue shareTransmission s
      rw [𝔼_sub', 𝔼_const, 𝔼_add', 𝔼_const, 𝔼_const_mul, 𝔼_sub_const, 𝔼_const_mul]
  calc (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
          (∑ i, ∑ j : Fin (W i), gameteValue a g z (gametes i j)) - 𝔼[z]
      = (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
          (∑ i, ∑ j : Fin (W i), (z i + (gameteValue a g z (gametes i j) - z i))) - 𝔼[z] := by
        simp_rw [add_sub_cancel]
    _ = priceTheorem (fun i => (W i : ℝ)) z
          (fun i => 𝔼[fun j : Fin (W i) => gameteValue a g z (gametes i j) - z i]) := hprice
    _ = priceTheorem (fun i => (W i : ℝ)) z (shareTransmission a g z s) := by
        unfold priceTheorem; rw [hterm]
    _ = _ := priceTheorem_gameteShare (fun i => (W i : ℝ)) z s a g

/-! ## Diploid gene selection from Mendel's first law -/

/-- The allele frequency of a diploid population is the same in `GeneSelection.lean`
    (`diploidAlleleFrequency`) and in `HardyWeinberg.lean` (`alleleFreqOfPop`). -/
theorem diploidAlleleFrequency_eq_alleleFreqOfPop (a : Allele l) (g : ι → DiploidGenotype l) :
    diploidAlleleFrequency a g = (alleleFreqOfPop g).freq a := rfl

/-- Under fair Mendelian segregation, the mean parent-to-gamete change in focal allele share is
    identically zero (`δ = 0`), deriving `diploidGeneSelection` from the Price theorem without
    assuming `noTransmissionBias`. -/
theorem diploidGeneSelection_of_mendelian (a : Allele l) (g : ι → DiploidGenotype l)
    (w : ι → ℝ) :
    let δ : ι → ℝ := fun i =>
      mendelianMean (fun b => if b = a then (1 : ℝ) else 0) (g i) - diploidAlleleShare a (g i)
    priceTheorem w (fun i => diploidAlleleShare a (g i)) δ = diploidGeneSelection a g w := by
  intro δ
  refine diploidGeneSelection_derivation a g w δ ?_
  funext i
  simp only [δ, Pi.zero_apply, mendelianMean_indicator, diploidAlleleShare, sub_self]

/-- With arbitrary gamete allele share `s` (meiotic drive or Mendelian sampling), diploid
    allele-frequency change equals `diploidGeneSelection` plus the fitness-weighted excess
    transmission `(1 / E[w]) * E[w (s - share)]`. -/
theorem diploidGeneSelection_gameteShare (a : Allele l) (g : ι → DiploidGenotype l)
    (w s : ι → ℝ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i))
        (fun i => s i - diploidAlleleShare a (g i)) =
      diploidGeneSelection a g w +
        (1 / 𝔼[w]) * 𝔼[fun i => w i * (s i - diploidAlleleShare a (g i))] := by
  unfold priceTheorem diploidGeneSelection
  rw [diploid_cov_eq_freq_mul_averageExcess a g w]
  ring
