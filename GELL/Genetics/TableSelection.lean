module

public import GELL.TraitTable
public import GELL.Genetics.SelectionDifferential

@[expose] public section

/-!
# Selection on the traits of a table

The columns of a `TraitTable`, once read as numbers, are traits and fitnesses like any others. A
count of offspring is a fitness; a categorical trait enters coded at one of its levels, and what
selection changes is then the frequency of that level (`TraitTable.selectedMean_indicatorCol`); a
threshold trait enters as expressed or not.

**Threshold traits.** Following Wright (1934) and Falconer (1965), a threshold trait is expressed
when its underlying continuous liability reaches `θ`. The liability is latent: the theorems take
it as a vector `l`, connected to a table by the hypothesis that the observed column is its
expression at `θ`. Liability and expression covary positively as soon as the trait varies
(`Cov_liability_expressedAt_pos`), so that selecting on what is seen also selects on the
liability (`TraitTable.selection_on_expressed_selects_liability`).

## References

* Falconer, D. S. (1965). The inheritance of liability to certain diseases, estimated from the
  incidence among relatives. *Ann. Hum. Genet.* 29, 51–76.
* Wright, S. (1934). An analysis of variability in number of digits in an inbred strain of
  guinea pigs. *Genetics* 19, 506–536.
-/

namespace TraitTable

variable {names : Finset String}

/-- The mean of a categorical trait coded at a level is the frequency of that level. -/
theorem 𝔼_indicatorCol (tt : TraitTable names) (name : String) (h : name ∈ names)
    (hc : tt.IsCategoricalCol name h) (level : String) :
    𝔼[tt.indicatorCol name h hc level] =
      (Finset.univ.filter fun i => tt.levelCol name h hc i = level).card / tt.size := by
  rw [𝔼_eq_sum, Fintype.card_fin]
  simp [indicatorCol, TraitValue.dummy]

/-- **Selection on a categorical trait.** When fitness is a number of offspring, the mean of the
    trait coded at a level becomes, among selected parents, the share of the offspring whose
    parent has that level. -/
theorem selectedMean_indicatorCol (tt : TraitTable names) [Nonempty (Fin tt.size)]
    (offspring name : String) (ho : offspring ∈ names) (h : name ∈ names)
    (hco : tt.IsMeristicCol offspring ho) (hc : tt.IsCategoricalCol name h) (level : String) :
    selectedMean (tt.meristicCol offspring ho hco) (tt.indicatorCol name h hc level) =
      (∑ i with tt.levelCol name h hc i = level, tt.meristicCol offspring ho hco i) /
        ∑ i, tt.meristicCol offspring ho hco i := by
  rw [selectedMean_eq_sum, Finset.sum_filter]
  simp [indicatorCol, TraitValue.dummy]

end TraitTable

/-! ## Liability and expression of threshold traits -/

section Threshold

variable {ι : Type*} [Fintype ι]

/-- Underlying liability and binary expression never covary negatively. -/
theorem Cov_liability_expressedAt_nonneg (θ : ℝ) (l : ι → ℝ) :
    0 ≤ Cov[l, fun i => TraitValue.expressedAt θ (l i)] := by
  refine Cov_nonneg_of_monovary fun i j hij => ?_
  by_contra h
  exact absurd (TraitValue.expressedAt_mono θ (not_le.mp h).le) (not_le.mpr hij)

/-- Whenever some members sit below the threshold and some at or above it, underlying liability
    and expressed binary phenotype covary strictly positively. -/
theorem Cov_liability_expressedAt_pos {θ : ℝ} {l : ι → ℝ}
    (hbelow : ∃ i, l i < θ) (habove : ∃ i, θ ≤ l i) :
    0 < Cov[l, fun i => TraitValue.expressedAt θ (l i)] := by
  obtain ⟨i₀, hi₀⟩ := hbelow
  obtain ⟨i₁, hi₁⟩ := habove
  have : Nonempty ι := ⟨i₀⟩
  set y := fun i => TraitValue.expressedAt θ (l i)
  have hy_pos : 0 < 𝔼[y] :=
    𝔼_pos_of_nonneg (fun j => TraitValue.expressedAt_nonneg θ (l j))
      ⟨i₁, by rw [show y i₁ = 1 from TraitValue.expressedAt_eq_one_of_le hi₁]; norm_num⟩
  have hy1 : 𝔼[y] ≤ 1 := 𝔼_le_of_forall_le fun j => TraitValue.expressedAt_le_one θ (l j)
  have hcov : Cov[l, y] = 𝔼[fun i => (l i - θ) * (y i - 𝔼[y])] := by
    have := 𝔼_mul_sub_const l y θ 𝔼[y]
    linarith [show (𝔼[l] - θ) * (𝔼[y] - 𝔼[y]) = 0 by ring]
  rw [hcov]
  refine 𝔼_pos_of_nonneg (fun i => ?_) ⟨i₀, ?_⟩
  · by_cases hi : θ ≤ l i
    · rw [show y i = 1 from TraitValue.expressedAt_eq_one_of_le hi]
      exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hy1)
    · have hlt := not_le.mp hi
      rw [show y i = 0 from TraitValue.expressedAt_eq_zero_of_lt hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (by linarith)
  · rw [show y i₀ = 0 from TraitValue.expressedAt_eq_zero_of_lt hi₀]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hi₀) (by linarith)

end Threshold

namespace TraitTable

variable {names : Finset String}

/-- If a table's threshold column is the expression at `θ` of a latent liability `l`, and the
    column is polymorphic (some rows expressed, some not), then the liability and the observed
    column covary positively. -/
theorem Cov_liability_affectedCol_pos (tt : TraitTable names) (name : String) (h : name ∈ names)
    (hc : tt.IsThresholdCol name h) {θ : ℝ} {l : Fin tt.size → ℝ}
    (hl : ∀ i, tt.affectedCol name h hc i = TraitValue.expressedAt θ (l i))
    (h0 : ∃ i, tt.affectedCol name h hc i = 0) (h1 : ∃ i, tt.affectedCol name h hc i = 1) :
    0 < Cov[l, tt.affectedCol name h hc] := by
  rw [show tt.affectedCol name h hc = fun i => TraitValue.expressedAt θ (l i) from funext hl]
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  refine Cov_liability_expressedAt_pos ⟨i, not_le.mp fun hle => ?_⟩
    ⟨j, le_of_not_gt fun hlt => ?_⟩
  · rw [hl, TraitValue.expressedAt_eq_one_of_le hle] at hi
    norm_num at hi
  · rw [hl, TraitValue.expressedAt_eq_zero_of_lt hlt] at hj
    norm_num at hj

/-- Positive selection (`s > 0`) on an observed polymorphic threshold trait gives a positive
    selection differential on its latent liability `l`, when the observed column is the
    expression of `l` at `θ`. The change in the next generation also requires liability to be
    heritable; it equals this differential only with perfect transmission
    (`priceTheorem_of_noTransmissionBias`). -/
theorem selection_on_expressed_selects_liability (tt : TraitTable names) (name : String)
    (h : name ∈ names) (hc : tt.IsThresholdCol name h) {θ : ℝ} {l : Fin tt.size → ℝ} (w₀ s : ℝ)
    (hs : 0 < s) (hl : ∀ i, tt.affectedCol name h hc i = TraitValue.expressedAt θ (l i))
    (h0 : ∃ i, tt.affectedCol name h hc i = 0) (h1 : ∃ i, tt.affectedCol name h hc i = 1)
    (hw_pos : 0 < 𝔼[fun i => w₀ + s * tt.affectedCol name h hc i]) :
    0 < selectionDifferential (fun i => w₀ + s * tt.affectedCol name h hc i) l := by
  unfold selectionDifferential
  rw [Cov_affine_left, Cov_comm]
  exact mul_pos (one_div_pos.mpr hw_pos)
    (mul_pos hs (tt.Cov_liability_affectedCol_pos name h hc hl h0 h1))

end TraitTable
