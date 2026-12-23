module

public import GELL.Ecology.Generations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Growth when rare

Hatton et al. (2024) model each species as a biomass `B` whose production scales sublinearly,
as `B ^ k` with `k < 1`, and conclude that diversity begets stability. Their species are continuous
quantities that obey the law down to zero. This module compares the law with a community of
individuals.

**The law of species.** Per unit of biomass, sublinear production is `r (B₀ / B) ^ (1 - k)`
(`sublinearPerCapita`), which exceeds every bound as the species becomes rare
(`exists_lt_sublinearPerCapita`): whatever its losses to mortality and competition, a rare enough
species grows, so that none goes extinct (Aguadé-Gorgorió et al. 2025). Extinction is not even
absorbing: the law has a solution that leaves zero biomass by itself (`sublinear_leaves_zero`),
whatever the rate of its losses (`sublinear_leaves_zero_of_loss`), next to the one that stays there
(`sublinear_zero_solution`). Capping growth per unit of biomass, as individuals do, lets a species
decline at every biomass (`min_sublinearPerCapita_sub_neg`).

**Individuals.** In a community, the births of a species are those of its members, and they are
bounded at every abundance. The offspring that a member bears on average over an interval, if it
lives through it, is its fecundity (`Reproduction.fecundity`). When no member has a fecundity above
`F`, the births of the species are at most `F` times the number of its members expected to live in
the interval (`Community.expectedBirths_le_mul_living`): one clutch for organisms that breed once
(`Reproduction.fecundity_semelparous_le`), the clutches of the season for those that breed in
seasons (`Reproduction.fecundity_atAges`). For organisms that breed at a rate of at most `β`, births
are at most `β` times the expected abundance, integrated over the interval
(`Community.expectedBirths_le`). A breeding event at a given age has no such rate.

A species without members has no births (`Community.expectedBirths_eq_zero`). When births are
produced by the individuals and offspring carry the species of their mother, extinction is
absorbing: once no member is alive, those born later descend from founders that came later
(`Community.IsProducedBy.exists_founder_of_extinct`). It holds in every ecosystem that generates its
births (`Genesis.isProducedBy`), in which a clone whose members leave less than one offspring each
goes extinct with probability one, however abundant (`Genesis.IsClone.ae_finite_born`).

**Where sublinear scaling can hold.** When each individual produces as the power `k` of its own
size, a trait that may change with age, the species produces at most in proportion to its biomass
(`Sublinear.sum_rpow_le`, `Community.expectedBirths_le_biomass`): sublinear individuals make a
linear species. The law of species divides the production of a lone individual by `N ^ (1 - k)`
among `N` identical individuals (`Sublinear.rpow_mul_eq`): it is density dependence within the
species. With at least one individual it never exceeds the production of the individuals taken
alone (`Sublinear.rpow_mul_le_of_one_le`), and it does only for a species of less than one
individual (`Sublinear.lt_rpow_mul_of_lt_one`), where the unbounded growth of the law lies.

## References

* Aguadé-Gorgorió, G., Lajaaiti, I., Arnoldi, J.-F. & Kéfi, S. (2025). Unpacking sublinear growth:
  diversity, stability and coexistence. *Oikos* 2025, e10980.
* Hatton, I. A., Mazzarisi, O., Altieri, A. & Smerlak, M. (2024). Diversity begets stability:
  sublinear growth and competitive coexistence across ecosystems. *Science* 383, eadg8488.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## The sublinear growth law of species -/

/-- Growth per unit of biomass of a species of biomass `B` whose production scales as `B ^ k`
    (Hatton et al. 2024): `r (B₀ / B) ^ (1 - k)`, equal to `r` at the biomass `B₀`. -/
noncomputable def sublinearPerCapita (r B₀ k B : ℝ) : ℝ :=
  r * (B₀ / B) ^ (1 - k)

/-- The production of the species is `r B ^ k B₀ ^ (1 - k)`. -/
theorem mul_sublinearPerCapita {r B₀ k B : ℝ} (hB₀ : 0 < B₀) (hB : 0 < B) :
    B * sublinearPerCapita r B₀ k B = r * B ^ k * B₀ ^ (1 - k) := by
  have hBk : 0 < B ^ k := Real.rpow_pos_of_pos hB k
  rw [sublinearPerCapita, Real.div_rpow hB₀.le hB.le, Real.rpow_sub hB, Real.rpow_one]
  field_simp

/-- **Unbounded growth when rare.** Under the sublinear law, growth per unit of biomass exceeds
    any bound `M` in a rare enough species: whatever its losses, a species below some biomass
    grows. -/
theorem exists_lt_sublinearPerCapita {r B₀ k : ℝ} (hr : 0 < r) (hB₀ : 0 < B₀) (hk : k < 1)
    (M : ℝ) : ∃ ε > 0, ∀ B, 0 < B → B < ε → M < sublinearPerCapita r B₀ k B := by
  have hp : 0 < 1 - k := by linarith
  have hT0 : 0 < max (M / r) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hTp : 0 < max (M / r) 1 ^ (1 / (1 - k)) := Real.rpow_pos_of_pos hT0 _
  refine ⟨B₀ / max (M / r) 1 ^ (1 / (1 - k)), div_pos hB₀ hTp, fun B hB hlt => ?_⟩
  have h1 : max (M / r) 1 ^ (1 / (1 - k)) < B₀ / B := by
    rw [lt_div_iff₀ hB]
    rw [lt_div_iff₀ hTp] at hlt
    linarith
  have h2 : max (M / r) 1 < (B₀ / B) ^ (1 - k) := by
    have := Real.rpow_lt_rpow hTp.le h1 hp
    rwa [← Real.rpow_mul hT0.le, one_div_mul_cancel hp.ne', Real.rpow_one] at this
  have h3 : M / r < (B₀ / B) ^ (1 - k) := (le_max_left _ _).trans_lt h2
  rw [div_lt_iff₀ hr] at h3
  rw [sublinearPerCapita]
  linarith

/-- **Extinction is not absorbing under the sublinear law.** The growth law `dB/dt = c B ^ k` with
    `0 < k < 1` has a solution that starts from zero biomass and is positive at all later
    times. -/
theorem sublinear_leaves_zero {c k : ℝ} (hc : 0 < c) (hk₀ : 0 < k) (hk : k < 1) :
    ∃ B : ℝ → ℝ, B 0 = 0 ∧ (∀ t, 0 < t → 0 < B t) ∧
      ∀ t, 0 ≤ t → HasDerivAt B (c * B t ^ k) t := by
  have hp : 0 < 1 - k := by linarith
  have hp1 : 1 ≤ 1 / (1 - k) := by
    rw [le_div_iff₀ hp]
    linarith
  have hpk : 1 / (1 - k) * k = 1 / (1 - k) - 1 := by
    field_simp
    ring
  have hcp : (1 - k) * c * (1 / (1 - k)) = c := by
    field_simp
  refine ⟨fun t => ((1 - k) * c * t) ^ (1 / (1 - k)), ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hne : (1 - k)⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    simp [Real.zero_rpow hne]
  · exact Real.rpow_pos_of_pos (by positivity) _
  · have hbase : HasDerivAt (fun t : ℝ => (1 - k) * c * t) ((1 - k) * c) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 - k) * c)
    have h := hbase.rpow_const (p := 1 / (1 - k)) (Or.inr hp1)
    have hnn : 0 ≤ (1 - k) * c * t := by positivity
    convert h using 1
    rw [← Real.rpow_mul hnn, hpk, hcp]

/-- Zero biomass is also a solution of the sublinear growth law, with any loss rate `ℓ`: from
    zero, the law does not say whether the species stays extinct. -/
theorem sublinear_zero_solution (c ℓ : ℝ) {k : ℝ} (hk₀ : 0 < k) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (c * (0 : ℝ) ^ k - ℓ * 0) t := by
  rw [Real.zero_rpow hk₀.ne', mul_zero, mul_zero, sub_zero]
  exact hasDerivAt_const t 0

/-- The sublinear growth term and a linear loss, in terms of `u = B ^ (1 - k)`. -/
private theorem sublinear_sub_loss {c ℓ k u : ℝ} (hk₀ : 0 < k) (hk : k < 1) (hu : 0 ≤ u) :
    c * (u ^ (1 / (1 - k))) ^ k - ℓ * u ^ (1 / (1 - k)) =
      u ^ (1 / (1 - k) - 1) * (c - ℓ * u) := by
  have hp : 0 < 1 - k := by linarith
  have hpk : 1 / (1 - k) * k = 1 / (1 - k) - 1 := by
    field_simp
    ring
  have hp0 : 1 / (1 - k) - 1 ≠ 0 := by
    rw [← hpk]
    positivity
  have hup : u ^ (1 / (1 - k)) = u ^ (1 / (1 - k) - 1) * u := by
    rcases hu.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity : 1 / (1 - k) ≠ 0), mul_zero]
    · rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  rw [← Real.rpow_mul hu, hpk, hup]
  ring

/-- **Arising from nothing, against any loss.** With a loss at any constant rate `ℓ`, from
    mortality and from the competition of residents, the sublinear law `dB/dt = c B ^ k - ℓ B`
    still has a solution that starts from zero biomass and is positive at all later times: a
    species that is absent invades, whatever it faces. -/
theorem sublinear_leaves_zero_of_loss {c k ℓ : ℝ} (hc : 0 < c) (hk₀ : 0 < k) (hk : k < 1)
    (hℓ : 0 < ℓ) :
    ∃ B : ℝ → ℝ, B 0 = 0 ∧ (∀ t, 0 < t → 0 < B t) ∧
      ∀ t, 0 ≤ t → HasDerivAt B (c * B t ^ k - ℓ * B t) t := by
  have hp : 0 < 1 - k := by linarith
  have hp1 : 1 ≤ 1 / (1 - k) := by
    rw [le_div_iff₀ hp]
    linarith
  have hrate : 0 < (1 - k) * ℓ := mul_pos hp hℓ
  -- `u = B ^ (1 - k)` follows a linear law.
  have hu : ∀ t, HasDerivAt (fun t : ℝ => c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t)))
      ((1 - k) * c * Real.exp (-((1 - k) * ℓ) * t)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -((1 - k) * ℓ) * t) (-((1 - k) * ℓ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-((1 - k) * ℓ))
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul (c / ℓ)
    convert h2 using 1
    field_simp
    ring
  have hunn : ∀ t, 0 ≤ t → 0 ≤ c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t)) := fun t ht => by
    have h1 : Real.exp (-((1 - k) * ℓ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg hp.le hℓ.le) ht])
    exact mul_nonneg (by positivity) (by linarith)
  have hupos : ∀ t, 0 < t → 0 < c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t)) := fun t ht => by
    have h1 : Real.exp (-((1 - k) * ℓ) * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos (mul_pos hp hℓ) ht])
    exact mul_pos (by positivity) (by linarith)
  refine ⟨fun t => (c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t))) ^ (1 / (1 - k)), ?_,
    fun t ht => Real.rpow_pos_of_pos (hupos t ht) _, fun t ht => ?_⟩
  · have hne : (1 - k)⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    simp [Real.zero_rpow hne]
  · have h := (hu t).rpow_const (p := 1 / (1 - k)) (Or.inr hp1)
    convert h using 1
    rw [sublinear_sub_loss hk₀ hk (hunn t ht)]
    have hloss : c - ℓ * (c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t))) =
        c * Real.exp (-((1 - k) * ℓ) * t) := by
      field_simp
      ring
    have hcp : (1 - k) * (1 / (1 - k)) = 1 := by
      field_simp
    rw [hloss]
    linear_combination (-(c * Real.exp (-((1 - k) * ℓ) * t) *
      (c / ℓ * (1 - Real.exp (-((1 - k) * ℓ) * t))) ^ (1 / (1 - k) - 1))) * hcp

/-- **A cap on births per capita allows decline at every biomass.** When growth per unit of
    biomass is capped at `β`, as it is among individuals (`Community.expectedBirths_le`), a
    species whose losses per unit of biomass exceed `β` has negative net growth at every biomass.
    The cap does all the work: the statement holds for any growth law in place of the sublinear
    one, which alone gives growth when rare whatever the losses
    (`exists_lt_sublinearPerCapita`). -/
theorem min_sublinearPerCapita_sub_neg {β ℓ : ℝ} (h : β < ℓ) (r B₀ k B : ℝ) :
    min β (sublinearPerCapita r B₀ k B) - ℓ < 0 := by
  have := min_le_left β (sublinearPerCapita r B₀ k B)
  linarith

/-! ## Sublinear individuals -/

namespace Sublinear

/-- An individual at least as large as `smin` that produces as the power `k ≤ 1` of its size
    produces at most in proportion to its size. -/
theorem rpow_le_rpow_sub_one_mul {s smin k : ℝ} (hmin : 0 < smin) (hs : smin ≤ s) (hk : k ≤ 1) :
    s ^ k ≤ smin ^ (k - 1) * s := by
  have hs0 : 0 < s := hmin.trans_le hs
  have h1 : s ^ k = s ^ (k - 1) * s := by
    rw [Real.rpow_sub_one hs0.ne', div_mul_cancel₀ _ hs0.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) (mem_Ioi.mpr hmin)
      (mem_Ioi.mpr hs0) hs) hs0.le

/-- **Sublinear individuals make a linear species.** When each individual produces as the power
    `k ≤ 1` of its size, and no individual is smaller than `smin`, total production is at most
    `smin ^ (k - 1)` times total biomass. -/
theorem sum_rpow_le {ι : Type*} (A : Finset ι) {s : ι → ℝ} {smin k : ℝ} (hmin : 0 < smin)
    (hs : ∀ i ∈ A, smin ≤ s i) (hk : k ≤ 1) :
    ∑ i ∈ A, s i ^ k ≤ smin ^ (k - 1) * ∑ i ∈ A, s i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => rpow_le_rpow_sub_one_mul hmin (hs i hi) hk

/-- The law of species as density dependence: among `N` identical individuals of size `s`, it
    gives each individual the production of a lone individual divided by `N ^ (1 - k)`. -/
theorem rpow_mul_eq {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (k : ℝ) :
    (N * s) ^ k = N ^ (k - 1) * (N * s ^ k) := by
  rw [Real.mul_rpow hN.le hs, Real.rpow_sub_one hN.ne']
  field_simp

/-- With at least one individual, the law of species gives at most the production of the
    individuals taken alone. -/
theorem rpow_mul_le_of_one_le {N s k : ℝ} (hN : 1 ≤ N) (hs : 0 ≤ s) (hk : k ≤ 1) :
    (N * s) ^ k ≤ N * s ^ k := by
  rw [rpow_mul_eq (by linarith) hs]
  exact mul_le_of_le_one_left (mul_nonneg (by linarith) (Real.rpow_nonneg hs k))
    (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))

/-- Only for a species of less than one individual does the law of species give more than the
    production of the individuals taken alone: this is where its unbounded growth lies. -/
theorem lt_rpow_mul_of_lt_one {N s k : ℝ} (hN₀ : 0 < N) (hN : N < 1) (hs : 0 < s) (hk : k < 1) :
    N * s ^ k < (N * s) ^ k := by
  rw [rpow_mul_eq hN₀ hs.le]
  exact lt_mul_of_one_lt_left (mul_pos hN₀ (Real.rpow_pos_of_pos hs k))
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hN₀ hN (by linarith))

end Sublinear

/-! ## Births in a community of individuals -/

namespace Reproduction

variable (R : Reproduction)

/-- The fecundity between ages `a` and `b`: the offspring that an individual bears on average at
    the ages in `(a, b]`, if it lives through them. -/
noncomputable def fecundity (a b : Age) : ℝ≥0∞ :=
  ∑ m ∈ Mode.bearing, ∫⁻ x in Ioc a b, ENNReal.ofReal (R.meanClutch m x) ∂(R.events m)

/-- The fecundity of an individual that breeds at given ages, once or in seasons, sums the mean
    clutches of the events of the interval. -/
theorem fecundity_atAges (ages : Mode → Finset Age) (hpos : ∀ m, ∀ a ∈ ages m, 0 < a)
    (κ : Mode → Age → PMF ℕ)
    (hκ : ∀ m a, Summable fun n : ℕ => (n : ℝ) * (κ m a n).toReal) (a b : Age) :
    (atAges ages hpos κ hκ).fecundity a b =
      ∑ m ∈ Mode.bearing, ∑ x ∈ ages m with x ∈ Ioc a b, ENNReal.ofReal (clutchMean (κ m x)) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  change ∫⁻ x in Ioc a b, ENNReal.ofReal
    (clutchMean (if x ∈ ages m then κ m x else PMF.pure 0)) ∂(∑ y ∈ ages m, Measure.dirac y) = _
  rw [← lintegral_indicator measurableSet_Ioc, lintegral_finsetSum_measure, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [lintegral_dirac, Set.indicator_apply]
  simp only [hy, ↓reduceIte]

/-- An individual that breeds once bears at most one clutch, over any interval of ages. -/
theorem fecundity_semelparous_le (m : Mode) {a : Age} (ha : 0 < a) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (b c : Age) :
    (semelparous m a ha κ hκ).fecundity b c ≤ ENNReal.ofReal (clutchMean κ) := by
  rw [semelparous, fecundity_atAges]
  calc _ ≤ ∑ m', ∑ _x ∈ (if m' = m then {a} else ∅ : Finset Age), ENNReal.ofReal (clutchMean κ) :=
        (Finset.sum_le_sum fun m' _ =>
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = ENNReal.ofReal (clutchMean κ) := by
        rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [hm'])
          (fun hm => absurd (Finset.mem_univ m) hm)]
        simp

end Reproduction

namespace LifeHistory

variable {D : Type*} (h : LifeHistory D)

/-- **Births are bounded by fecundity.** The expected births between ages `a` and `b` are at most
    the fecundity between these ages, for the individuals that survive to the first. -/
theorem birthsBetween_le_fecundity {a b : Age} (hF : h.reproduction.fecundity a b ≠ ∞) :
    h.birthsBetween a b ≤ (h.reproduction.fecundity a b).toReal * h.survival a := by
  have hle : ∀ m, h.offspring m (Ioc a b) ≤ (∫⁻ x in Ioc a b,
      ENNReal.ofReal (h.reproduction.meanClutch m x) ∂(h.reproduction.events m)) *
        ENNReal.ofReal (h.survival a) := fun m => by
    rw [offspring, withDensity_apply _ measurableSet_Ioc,
      ← lintegral_mul_const _ (h.reproduction.measurable_meanClutch m).ennreal_ofReal]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    rw [mul_comm, ENNReal.ofReal_mul (h.reproduction.meanClutch_nonneg m x)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (h.survival.antitone hx.1.le))
  have hsum : ∑ m ∈ Mode.bearing, h.offspring m (Ioc a b) ≤
      h.reproduction.fecundity a b * ENNReal.ofReal (h.survival a) := by
    rw [Reproduction.fecundity, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ => hle m
  have htop : h.reproduction.fecundity a b * ENNReal.ofReal (h.survival a) ≠ ∞ :=
    ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top
  calc h.birthsBetween a b = (∑ m ∈ Mode.bearing, h.offspring m (Ioc a b)).toReal :=
        (ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top htop hsum))).symm
    _ ≤ (h.reproduction.fecundity a b * ENNReal.ofReal (h.survival a)).toReal :=
        ENNReal.toReal_mono htop hsum
    _ = (h.reproduction.fecundity a b).toReal * h.survival a := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.survival.nonneg a)]

/-- The individual gives birth at a rate of at most `β x` at age `x` while alive: its expected
    births over any interval of ages are at most the rate accumulated over the time it is expected
    to be alive in the interval. -/
def BirthRateBoundedBy (β : Age → ℝ) : Prop :=
  ∀ a b, a ≤ b → h.birthsBetween a b ≤ ∫ x in a..b, β x * h.survival.alive x

/-- The individual gives birth at a rate of at most `β` while alive, at every age. -/
def BirthRateLE (β : ℝ) : Prop :=
  h.BirthRateBoundedBy fun _ => β

/-- **Bounded events and clutches bound the birth rate.** An individual that bears offspring in
    events of each mode `m` that occur, after birth, at a rate of at most `ρ m`, with a mean clutch
    of at most `k m`, gives birth at a rate of at most `∑ m, ρ m · k m` while alive. -/
theorem birthRateLE_of_le {ρ : Mode → ℝ≥0} {k : Mode → ℝ}
    (hev : ∀ m ∈ Mode.bearing,
      h.reproduction.events m ≤ (ρ m : ℝ≥0∞) • volume.restrict (Ioi 0))
    (hk : ∀ m ∈ Mode.bearing, ∀ x, h.reproduction.meanClutch m x ≤ k m) :
    h.BirthRateLE (∑ m ∈ Mode.bearing, ρ m * k m) := by
  intro a b hab
  rw [intervalIntegral.integral_const_mul, birthsBetween, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hk0 : 0 ≤ k m := (h.reproduction.meanClutch_nonneg m 0).trans (hk m hm 0)
  have h0 : 0 ≤ ∫ x in a..b, h.survival.alive x :=
    intervalIntegral.integral_nonneg hab fun x _ => h.survival.alive_nonneg x
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hint : IntegrableOn h.survival.alive (Ioc a b) :=
    Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
      h.survival.measurable_alive.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (h.survival.alive_nonneg x)]
        exact h.survival.alive_le_one x)
  calc h.offspring m (Ioc a b)
      = ∫⁻ x in Ioc a b, ENNReal.ofReal (h.survival x * h.reproduction.meanClutch m x)
          ∂(h.reproduction.events m) := withDensity_apply _ measurableSet_Ioc
    _ ≤ ∫⁻ x in Ioc a b, ENNReal.ofReal (k m) * ENNReal.ofReal (h.survival x)
          ∂((ρ m : ℝ≥0∞) • volume.restrict (Ioi 0)) := by
        refine lintegral_mono' (Measure.restrict_mono le_rfl (hev m hm)) fun x => ?_
        rw [← ENNReal.ofReal_mul hk0, mul_comm (k m)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hk m hm x) (h.survival.nonneg x))
    _ = ρ m * (ENNReal.ofReal (k m) * ∫⁻ x in Ioc a b ∩ Ioi 0, ENNReal.ofReal (h.survival x)) := by
        rw [Measure.restrict_smul, lintegral_smul_measure,
          Measure.restrict_restrict measurableSet_Ioc,
          lintegral_const_mul _ h.survival.antitone.measurable.ennreal_ofReal, smul_eq_mul]
    _ ≤ ρ m * (ENNReal.ofReal (k m) * ∫⁻ x in Ioc a b, ENNReal.ofReal (h.survival.alive x)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        refine le_trans (le_of_eq ?_)
          (lintegral_mono_set (inter_subset_left (s := Ioc a b) (t := Ioi 0)))
        exact setLIntegral_congr_fun (measurableSet_Ioc.inter measurableSet_Ioi) fun x hx => by
          rw [h.survival.alive_of_nonneg (le_of_lt hx.2)]
    _ = ENNReal.ofReal (ρ m * k m * ∫ x in a..b, h.survival.alive x) := by
        rw [intervalIntegral.integral_of_le hab, mul_assoc, ENNReal.ofReal_mul (ρ m).coe_nonneg,
          ENNReal.ofReal_mul hk0, ENNReal.ofReal_coe_nnreal,
          ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun x => h.survival.alive_nonneg x)]

end LifeHistory

namespace Individual

variable {S D : Type*} {G : S → Type*} (x : Individual S G D)

/-- The probability of being alive is integrable over any interval of time. -/
theorem intervalIntegrable_aliveProb (t₁ t₂ : Time) :
    IntervalIntegrable x.aliveProb volume t₁ t₂ := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    x.measurable_aliveProb.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  show ‖x.aliveProb t‖ ≤ 1
  rw [Real.norm_of_nonneg (x.aliveProb_nonneg t)]
  exact x.aliveProb_le_one t

end Individual

namespace Community

variable {S D ι : Type*} {G : S → Type*} (C : Community S G D ι)

/-- A species without members has no births. -/
theorem expectedBirths_eq_zero {s : S} {t₂ : Time} (h : C.members s t₂ = ∅) (t₁ : Time) :
    C.expectedBirths s t₁ t₂ = 0 := by
  simp [expectedBirths, h]

/-- The expected number of members of species `s` that live at some time between `t₁` and `t₂`: of
    the members born by `t₂`, those born since `t₁`, and those that survive until then. -/
noncomputable def expectedLiving (s : S) (t₁ t₂ : Time) : ℝ :=
  ∑ i ∈ C.members s t₂, (C i).lifeHistory.survival ((C i).age t₁)

/-- The members that live in an interval are those alive at its start and those born in it. -/
theorem expectedLiving_eq (s : S) {t₁ t₂ : Time} (h : t₁ ≤ t₂) :
    C.expectedLiving s t₁ t₂ = C.expectedAbundance s t₁ +
      ((C.members s t₂).filter fun i => t₁ < (C i).birth).card := by
  rw [expectedAbundance, C.expectedTotal_members s h, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (C i).birth t₁ with hi | hi
  · simp [Individual.aliveProb, Individual.age, Survival.alive_of_nonneg _ (sub_nonneg.mpr hi),
      not_lt.mpr hi]
  · simp [(C i).aliveProb_of_lt_birth hi, hi,
      Survival.eq_one_of_nonpos _ (show (C i).age t₁ ≤ 0 from (sub_neg.mpr hi).le)]

/-- **Births per capita are bounded at every abundance.** When no member of a species has a
    fecundity above `F` between times `t₁` and `t₂`, the births expected in the species are at most
    `F` times the number of its members expected to live in the interval. However rare the species,
    its members do not bear more than `F` offspring each. -/
theorem expectedBirths_le_mul_living (s : S) {F : ℝ≥0} {t₁ t₂ : Time}
    (hF : ∀ i ∈ C.members s t₂,
      (C i).lifeHistory.reproduction.fecundity ((C i).age t₁) ((C i).age t₂) ≤ F) :
    C.expectedBirths s t₁ t₂ ≤ F * C.expectedLiving s t₁ t₂ := by
  rw [expectedBirths, expectedLiving, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  refine ((C i).lifeHistory.birthsBetween_le_fecundity
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (hF i hi))).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_coe_of_le_coe (hF i hi))
    ((C i).lifeHistory.survival.nonneg _)

/-- The births of a species are bounded by those its members can produce: when member `i` gives
    birth at a rate of at most `β i x` at age `x` while alive, the expected births of the species
    between `t₁` and `t₂` are at most the rates of its members, each at its age, accumulated over
    the time they are expected to be alive. -/
theorem expectedBirths_le_sum_integral (s : S) {β : ι → Age → ℝ} {t₁ t₂ : Time} (h : t₁ ≤ t₂)
    (hβ : ∀ i ∈ C.members s t₂, (C i).lifeHistory.BirthRateBoundedBy (β i)) :
    C.expectedBirths s t₁ t₂ ≤
      ∑ i ∈ C.members s t₂, ∫ t in t₁..t₂, β i ((C i).age t) * (C i).aliveProb t := by
  refine Finset.sum_le_sum fun i hi => ?_
  refine (hβ i hi ((C i).age t₁) ((C i).age t₂) (by simp only [Individual.age]; linarith)).trans
    (le_of_eq ?_)
  exact (intervalIntegral.integral_comp_sub_right
    (fun x => β i x * (C i).lifeHistory.survival.alive x) (C i).birth).symm

/-- **Births at a bounded rate.** When no member of a species gives birth at a rate above `β` while
    alive, the expected births of the species between `t₁` and `t₂` are at most `β` times its
    expected abundance, integrated over the interval. -/
theorem expectedBirths_le (s : S) {β : ℝ} {t₁ t₂ : Time} (h : t₁ ≤ t₂)
    (hβ : ∀ i ∈ C.members s t₂, (C i).lifeHistory.BirthRateLE β) :
    C.expectedBirths s t₁ t₂ ≤ β * ∫ t in t₁..t₂, C.expectedAbundance s t := by
  have hsum : (∫ t in t₁..t₂, C.expectedAbundance s t) =
      ∑ i ∈ C.members s t₂, ∫ t in t₁..t₂, (C i).aliveProb t := by
    rw [← intervalIntegral.integral_finsetSum fun i _ => (C i).intervalIntegrable_aliveProb t₁ t₂]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h] at ht
    simp only [expectedAbundance, C.expectedTotal_members s ht.2, mul_one]
  refine (C.expectedBirths_le_sum_integral s h hβ).trans (le_of_eq ?_)
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _

open Classical in
/-- The expected biomass of species `s` at time `t`, when the trait `d₀` is the size of an
    individual: the total size of its members, each counted with the probability that it is
    alive. -/
noncomputable def expectedBiomass (d₀ : D) (s : S) (t : Time) : ℝ :=
  C.expectedTotal t fun i => if (C i).species = s then (C i).traitsAt t d₀ else 0

/-- **Sublinear individuals, linear species.** Let the trait `d₀` be the size of an individual,
    which may change with age. When each member of a species gives birth at a rate of at most `c`
    times the power `k ≤ 1` of its size, and no member is smaller than `smin` after its birth, the
    expected births of the species are at most `c smin ^ (k - 1)` times its expected biomass,
    integrated over the interval: at most linear in biomass, at every biomass. -/
theorem expectedBirths_le_biomass (s : S) (d₀ : D) {c k smin : ℝ} (hc : 0 ≤ c) (hk : k ≤ 1)
    (hmin : 0 < smin) {t₁ t₂ : Time} (h : t₁ ≤ t₂)
    (hw : ∀ i ∈ C.members s t₂, ∀ a, 0 ≤ a → smin ≤ (C i).lifeHistory.traits a d₀)
    (hβ : ∀ i ∈ C.members s t₂, (C i).lifeHistory.BirthRateBoundedBy
      fun a => c * (C i).lifeHistory.traits a d₀ ^ k)
    (hint : ∀ i ∈ C.members s t₂,
      IntervalIntegrable (fun t => (C i).aliveProb t * (C i).traitsAt t d₀) volume t₁ t₂) :
    C.expectedBirths s t₁ t₂ ≤
      c * smin ^ (k - 1) * ∫ t in t₁..t₂, C.expectedBiomass d₀ s t := by
  refine (C.expectedBirths_le_sum_integral s h hβ).trans ?_
  have hsum : (∫ t in t₁..t₂, C.expectedBiomass d₀ s t) =
      ∑ i ∈ C.members s t₂, ∫ t in t₁..t₂, (C i).aliveProb t * (C i).traitsAt t d₀ := by
    rw [← intervalIntegral.integral_finsetSum hint]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h] at ht
    exact C.expectedTotal_members s ht.2 _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le h]
  -- Before birth nothing is counted; after it, size is at least `smin`.
  have hzero : ∀ t, (C i).age t < 0 → (C i).aliveProb t = 0 := fun t ht =>
    (C i).aliveProb_of_lt_birth (sub_neg.mp ht)
  refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_)
    (((hint i hi).const_mul _).1) (ae_of_all _ fun t => ?_)
  · rcases lt_or_ge ((C i).age t) 0 with ha | ha
    · simp [hzero t ha]
    · exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (hmin.le.trans (hw i hi _ ha)) k))
        ((C i).aliveProb_nonneg t)
  · rcases lt_or_ge ((C i).age t) 0 with ha | ha
    · simp [hzero t ha]
    · have h1 := mul_le_mul_of_nonneg_left
        (Sublinear.rpow_le_rpow_sub_one_mul hmin (hw i hi _ ha) hk) hc
      have h2 := mul_le_mul_of_nonneg_right h1 ((C i).aliveProb_nonneg t)
      calc c * (C i).lifeHistory.traits ((C i).age t) d₀ ^ k * (C i).aliveProb t
          ≤ c * (smin ^ (k - 1) * (C i).lifeHistory.traits ((C i).age t) d₀) *
            (C i).aliveProb t := h2
        _ = c * smin ^ (k - 1) * ((C i).aliveProb t * (C i).traitsAt t d₀) := by
            rw [Individual.traitsAt]
            ring

/-! ## Extinction is absorbing -/

/-- **Extinction is absorbing.** Let the births of a community be produced by its individuals, and
    let offspring carry the species of the parent that bears them. If no member of a species is
    alive at time `t`, in the lives drawn, then every member born later descends from a founder of
    the species that came later: from outside, not from the species. -/
theorem IsProducedBy.exists_founder_of_extinct {Γ : Type*} [Fintype Γ]
    {C : Community S G D ι} {sys : GeneticSystem (Sigma G) Γ} {par : Parentage ι}
    {ω : ι → Chance → Draw} (h : C.IsProducedBy sys par ω)
    (hname : ∀ {m p q c}, sys.IsOffspring m p q c → c.1 = p.1) {s : S} {t : Time}
    (hext : (C.realize ω).expectedAbundance s t = 0) {c : ι} (hc : (C c).species = s)
    (hb : t < (C c).birth) :
    ∃ f, par f = .founder ∧ (C f).species = s ∧ t < (C f).birth ∧ par.Descends f c := by
  -- No member of the species born by `t` is alive at `t`.
  have hdead : ∀ i, (C i).species = s → (C i).birth ≤ t → ((C i).realize (ω i)).aliveProb t = 0 :=
    fun i hi hbi => by
      rw [expectedAbundance_eq_sum] at hext
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ((C.realize ω) j).aliveProb_nonneg t).mp
        hext i ((C.realize ω).mem_members.mpr ⟨hbi, hi⟩)
  induction hn : (C.bornBy (C c).birth).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    -- The parent that bears `c` is of its species, and was born after `t`.
    have step : ∀ p m k l, (par c).slot = some (p, m, k, l) → (C p).species = s →
        ∃ f, par f = .founder ∧ (C f).species = s ∧ t < (C f).birth ∧ par.Descends f c :=
      fun p m k l hslot hp => by
        have hpar : par.IsParent p c := Birth.isParent_of_slot hslot
        have hlt := h.birth_lt hpar
        have hpb : t < (C p).birth := by
          by_contra hle
          have halive := h.aliveProb_realize hslot
          have hanti := ((C p).realize (ω p)).aliveProb_antitoneOn (Set.mem_Ici.mpr (not_lt.mp hle))
            (Set.mem_Ici.mpr hlt.le) hb.le
          rw [halive, hdead p hp (not_lt.mp hle)] at hanti
          exact absurd hanti (not_le.mpr one_pos)
        have hsub : C.bornBy (C p).birth ⊂ C.bornBy (C c).birth := by
          rw [Finset.ssubset_iff_of_subset (C.bornBy_mono hlt.le)]
          exact ⟨c, by simp, by simpa using hlt⟩
        obtain ⟨f, hf, hfs, hfb, hfp⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) hp hpb rfl
        exact ⟨f, hf, hfs, hfb, hfp.tail hpar⟩
    rcases hpar : par c with _ | ⟨m, p, k, l⟩ | ⟨p, q, u, k, l⟩
    · exact ⟨c, hpar, hc, hb, Relation.ReflTransGen.refl⟩
    · exact step p m k l (by rw [hpar]; rfl)
        ((hname (h.genotype_alone hpar)).symm.trans hc)
    · exact step p .outcrossed k l (by rw [hpar]; rfl)
        ((hname (h.genotype_outcrossed hpar)).symm.trans hc)

end Community
