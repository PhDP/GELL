module

public import GELL.Genetics.Gametes
public import GELL.Genetics.Quantitative.Robertson

@[expose] public section

/-!
# Mendelian transmission

Derives the transmission rule behind Robertson's theorem, `δ = -e` (Queller 2017), from Mendel's
laws (Mendel 1866), twice:

* for one focal allele `a` at a locus, which is exact at a biallelic locus and is the additive
  projection on that allele at others (`robertsonTheorem_of_mendelian`). Other alleles and other
  loci are then treated as non-transmitted;
* for every allele at every locus of the genome, however the loci are linked
  (`robertsonTheoremMulti_of_mendelian`).

Descendants are counted as gametes (Price 1970). A diploid makes its gametes by Mendel's laws
(`DiploidGenotype.gametes`, `MultiLocus.gametes`), and a gamete transmits `𝔼[z]` plus twice the
additive effects of its alleles on the parents' regression of the trait on allelic dosage
(`gameteValue`, `multiGameteValue`), so that a zygote's additive value is the mean of its two
gametes (`predictedValue_ofHaplotypes`). What is derived is that a parent's gametes transmit its
breeding value on average.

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

variable {ι : Type*} [Fintype ι]
variable {l : Locus}

/-! ## A focal allele -/

/-- Allelic dosage of `a` across the population: `alleleDosage a g i = dose a (g i)`. -/
noncomputable def alleleDosage (a : Allele l) (g : ι → DiploidGenotype l) : ι → ℝ :=
  fun i => (DiploidGenotype.dose a (g i) : ℝ)

/-- The value transmitted by a gamete carrying allele `b`: `𝔼[z]` plus twice the average effect
    of `b` on the parents' regression of `z` on dosage of `a`, so that a zygote's additive value
    is the mean of the values of its two gametes. -/
noncomputable def gameteValue (a : Allele l) (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (b : Allele l) : ℝ :=
  𝔼[z] + regressionSlope (alleleDosage a g) z *
    (2 * (if b = a then 1 else 0) - 𝔼[alleleDosage a g])

/-- The mean value of the gametes of a genotype of which a share `dose a G / 2` carry `a`. -/
private theorem expect_gameteValue (a : Allele l) (g : ι → DiploidGenotype l) (z : ι → ℝ)
    (G : DiploidGenotype l) :
    G.gametes.expect (gameteValue a g z) =
      𝔼[z] + regressionSlope (alleleDosage a g) z *
        (2 * G.gametes.freq a - 𝔼[alleleDosage a g]) := by
  unfold gameteValue
  rw [FreqDist.expect_add, FreqDist.expect_const, FreqDist.expect_const_mul, FreqDist.expect_sub,
    FreqDist.expect_const, FreqDist.expect_const_mul, FreqDist.expect_ite_eq]

/-- Mean change from parent `i` to its gametes under Mendelian segregation. -/
noncomputable def mendelianTransmission (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) : ι → ℝ :=
  fun i => (g i).gametes.expect (gameteValue a g z) - z i

/-- Mendel's first law gives Robertson's transmission rule: the mean change from a
    parent to its gametes is minus its residual, `δ = -e`. -/
theorem mendelianTransmission_eq (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) :
    mendelianTransmission a g z = -breedingResidual (alleleDosage a g) z := by
  funext i
  simp only [mendelianTransmission, expect_gameteValue, DiploidGenotype.gametes_freq,
    Pi.neg_apply, breedingResidual, regressionResidual, regressionFit, Pi.sub_apply, alleleDosage]
  ring

/-- Robertson's theorem from Mendel's first law: counting gametes as descendants, the
    Price theorem gives Robertson's theorem without assuming the transmission rule. The
    trait's heritable variation must lie in the dosage of `a`: other alleles and other loci
    are treated as non-transmitted (`robertsonTheoremMulti_of_mendelian` covers every
    allele at every locus). -/
theorem robertsonTheorem_of_mendelian (w z : ι → ℝ) (a : Allele l)
    (g : ι → DiploidGenotype l) :
    priceTheorem w z (mendelianTransmission a g z) =
      robertsonTheorem w (alleleDosage a g) z :=
  robertsonTheorem_derivation w (alleleDosage a g) z _ (mendelianTransmission_eq a g z)

/-! ## Every allele at every locus -/

section Genomes

open DiploidGenotype

variable {L : Loci}

/-- The value that the parents' regression on the dosages of every allele at every locus predicts
    for a genome. It is the breeding value for the genome of a parent
    (`predictedValue_eq_jointBreedingValue`). -/
noncomputable def predictedValue (G : ι → MultiLocus L) (z : ι → ℝ) (g : MultiLocus L) : ℝ :=
  𝔼[z] + ∑ s, regressionCoefficients (genomeDosages G) z s *
    (g.dosage s - 𝔼[genomeDosages G s])

/-- The value predicted for the genome of a parent is its breeding value. -/
theorem predictedValue_eq_jointBreedingValue (G : ι → MultiLocus L) (z : ι → ℝ) (i : ι) :
    predictedValue G z (G i) = jointBreedingValue (genomeDosages G) z i := rfl

/-- The value transmitted by a gamete: `𝔼[z]` plus twice the effects of its alleles, as deviations
    from their mean. -/
noncomputable def multiGameteValue (G : ι → MultiLocus L) (z : ι → ℝ) (h : Haplotype L) : ℝ :=
  𝔼[z] + ∑ s, regressionCoefficients (genomeDosages G) z s *
    (2 * (if h s.1 = s.2 then 1 else 0) - 𝔼[genomeDosages G s])

/-- The value predicted for a zygote is the mean of the values of its two gametes. -/
theorem predictedValue_ofHaplotypes (G : ι → MultiLocus L) (z : ι → ℝ) (h₁ h₂ : Haplotype L) :
    predictedValue G z (MultiLocus.ofHaplotypes h₁ h₂) =
      (multiGameteValue G z h₁ + multiGameteValue G z h₂) / 2 := by
  unfold predictedValue multiGameteValue
  rw [show ∀ m a b : ℝ, (m + a + (m + b)) / 2 = m + (a + b) / 2 by intros; ring,
    ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MultiLocus.dosage_ofHaplotypes]
  ring

/-- Mean change from parent `i` to its gametes, when genomes recombine by `R`. -/
noncomputable def multiMendelianTransmission (R : Recombination L) (G : ι → MultiLocus L)
    (z : ι → ℝ) : ι → ℝ :=
  fun i => ((G i).gametes R).expect (multiGameteValue G z) - z i

/-- **Mendel's laws give Robertson's transmission rule for whole genomes**: the mean change from a
    parent to its gametes is minus what its breeding value on every allele at every locus leaves
    out, however the loci are linked. -/
theorem multiMendelianTransmission_eq (R : Recombination L) (G : ι → MultiLocus L) (z : ι → ℝ) :
    multiMendelianTransmission R G z = -jointBreedingResidual (genomeDosages G) z := by
  funext i
  have h : ((G i).gametes R).expect (multiGameteValue G z) = predictedValue G z (G i) := by
    unfold multiGameteValue predictedValue
    rw [FreqDist.expect_add, FreqDist.expect_const, FreqDist.expect_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [FreqDist.expect_const_mul, FreqDist.expect_sub, FreqDist.expect_const,
      FreqDist.expect_const_mul, MultiLocus.expect_gametes_at, MultiLocus.dosage]
    ring
  rw [multiMendelianTransmission, h, predictedValue_eq_jointBreedingValue]
  simp only [Pi.neg_apply, jointBreedingResidual, multipleRegressionResidual, Pi.sub_apply,
    neg_sub]

/-- **Robertson's theorem from Mendel's laws, for whole genomes.** Counting gametes as descendants,
    the Price theorem gives `robertsonTheoremMulti` with the breeding value on every allele at
    every locus, however the loci are linked (under the six assumptions of the module). -/
theorem robertsonTheoremMulti_of_mendelian (R : Recombination L) (w z : ι → ℝ)
    (G : ι → MultiLocus L) :
    priceTheorem w z (multiMendelianTransmission R G z) =
      robertsonTheoremMulti w (genomeDosages G) z :=
  robertsonTheoremMulti_derivation w (genomeDosages G) z _ (multiMendelianTransmission_eq R G z)

/-- **The mean of a family is the mean of the breeding values of its parents.** The values
    predicted for the offspring of two members of the population average to the mean of their two
    breeding values, however the loci are linked. -/
theorem expect_cross_predictedValue (R : Recombination L) (G : ι → MultiLocus L) (z : ι → ℝ)
    (i j : ι) :
    ((G i).cross R (G j)).expect (predictedValue G z) =
      (jointBreedingValue (genomeDosages G) z i + jointBreedingValue (genomeDosages G) z j) /
        2 := by
  rw [← predictedValue_eq_jointBreedingValue, ← predictedValue_eq_jointBreedingValue]
  have h : ∀ g : MultiLocus L, predictedValue G z g =
      (𝔼[z] - ∑ s, regressionCoefficients (genomeDosages G) z s * 𝔼[genomeDosages G s]) +
        ∑ s, regressionCoefficients (genomeDosages G) z s * g.dosage s := fun g => by
    simp only [predictedValue, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [show predictedValue G z = fun g => _ from funext h, MultiLocus.expect_cross_additive]

end Genomes

/-! ## Meiotic drive -/

/-- Mean change from parent `i` to its gametes when a share `s i` of them carries `a`.
    Fair segregation is `s i = alleleDosage a g i / 2`; meiotic drive is any other share. -/
noncomputable def shareTransmission (a : Allele l) (g : ι → DiploidGenotype l)
    (z s : ι → ℝ) : ι → ℝ :=
  fun i => 𝔼[z] + regressionSlope (alleleDosage a g) z * (2 * s i - 𝔼[alleleDosage a g]) - z i

/-- With meiotic drive, the Price theorem equals Robertson's theorem plus a drive term,
    which vanishes when the excess transmission `2 s - x` of the focal allele averages
    to zero once weighted by fitness (`𝔼[w (2 s - x)] = 0`). -/
theorem priceTheorem_gameteShare (w z s : ι → ℝ) (a : Allele l)
    (g : ι → DiploidGenotype l) :
    priceTheorem w z (shareTransmission a g z s) =
      robertsonTheorem w (alleleDosage a g) z + (1 / 𝔼[w]) *
        (regressionSlope (alleleDosage a g) z *
          𝔼[fun i => w i * (2 * s i - alleleDosage a g i)]) := by
  set x := alleleDosage a g
  set β := regressionSlope x z
  have hCov : Cov[w, z] =
      Cov[w, breedingValue x z] + Cov[w, breedingResidual x z] := by
    conv_lhs => rw [← breedingValue_add_breedingResidual x z]
    exact Cov_add_right w _ _
  have hsplit : (fun i => w i * shareTransmission a g z s i) =
      fun i => -(w i * breedingResidual x z i) + β * (w i * (2 * s i - x i)) := by
    funext i
    simp only [shareTransmission, breedingResidual, regressionResidual, regressionFit,
      Pi.sub_apply]
    ring
  have hwδ : 𝔼[fun i => w i * shareTransmission a g z s i] =
      -Cov[w, breedingResidual x z] + β * 𝔼[fun i => w i * (2 * s i - x i)] := by
    rw [hsplit, 𝔼_add', 𝔼_neg', 𝔼_const_mul, Cov_eq_sub, 𝔼_breedingResidual,
      mul_zero, sub_zero]
  unfold priceTheorem robertsonTheorem
  rw [hCov, hwδ]
  ring

/-- Fair segregation removes the drive term: with the share that the gametes of each parent have
    by Mendel's first law, half the dosage (`DiploidGenotype.gametes_freq`), `shareTransmission`
    is `mendelianTransmission`. -/
theorem shareTransmission_mendelian (a : Allele l) (g : ι → DiploidGenotype l)
    (z : ι → ℝ) :
    shareTransmission a g z (fun i => (g i).gametes.freq a) = mendelianTransmission a g z :=
  funext fun i => by rw [shareTransmission, mendelianTransmission, expect_gameteValue]

/-! ## Realized gamete counts: bridging `priceTheorem_derivation` to Robertson's theorem -/

/-- The share of the gametes of each parent that carry allele `a`, when parent `i` transmits the
    `W i` gametes `gametes i` (`0` for a parent that transmits none). -/
noncomputable def realizedShare (W : ι → ℕ) (a : Allele l)
    (gametes : (i : ι) → Fin (W i) → Allele l) : ι → ℝ :=
  fun i => 𝔼[fun j : Fin (W i) => if gametes i j = a then (1 : ℝ) else 0]

/-- First-principles bridge from realized integer gamete counts (`priceTheorem_derivation`)
    to Robertson's theorem plus the realized segregation deviation `2 s - x` (capturing both
    meiotic drive and finite-sample Mendelian sampling drift), where `s` is the share of each
    parent's gametes that carry the allele (`realizedShare`). -/
theorem realized_gametes_price_robertson (W : ι → ℕ) (hW : ∃ i, W i ≠ 0)
    (g : ι → DiploidGenotype l) (z : ι → ℝ) (a : Allele l)
    (gametes : (i : ι) → Fin (W i) → Allele l) :
    (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
        (∑ i, ∑ j : Fin (W i), gameteValue a g z (gametes i j)) - 𝔼[z]
      = robertsonTheorem (fun i => (W i : ℝ)) (alleleDosage a g) z +
          (1 / 𝔼[fun i => (W i : ℝ)]) *
            (regressionSlope (alleleDosage a g) z *
              𝔼[fun i => (W i : ℝ) *
                (2 * realizedShare W a gametes i - alleleDosage a g i)]) := by
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, s = realizedShare W a gametes := ⟨_, rfl⟩
  rw [← hs]
  have : Nonempty ι := ⟨hW.choose⟩
  have hprice :=
    priceTheorem_derivation W hW z (fun i j => gameteValue a g z (gametes i j) - z i)
  have hterm :
      (fun i => (W i : ℝ) * 𝔼[fun j : Fin (W i) => gameteValue a g z (gametes i j) - z i]) =
        fun i => (W i : ℝ) * shareTransmission a g z s i := by
    funext i
    rcases eq_or_ne (W i) 0 with h0 | hne
    · simp [h0]
    · have : Nonempty (Fin (W i)) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      congr 1
      rw [hs]
      unfold gameteValue shareTransmission realizedShare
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
