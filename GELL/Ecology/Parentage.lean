module

public import GELL.Ecology.Community
public import GELL.Genetics.PriceTheorem

@[expose] public section

/-!
# Parentage

Who gave birth to whom. A parentage says, for each individual, whether it is a founder, the
offspring of one parent, or the outcrossed offspring of two (`Birth`, `Parentage`), and which
offspring it is: number `k` of event `n` of its bearing parent. The births of a community are
produced by its individuals (`Community.IsProducedBy`) when there is one life for each individual,
drawn from its life history, in which it bears every one of its offspring, at the time of their
births, and none of them twice; when every offspring has a genotype that its parents can produce by
the mode of its birth (`GeneticSystem.IsOffspring`); and when every sire was alive and breeding at
the time it mated. The mother bears the offspring after conception, from the sperm she received
then: a sire can die before the birth of its offspring, not before their conception.

An individual then has no more offspring than the births of its drawn life
(`Community.IsProducedBy.ncard_offspringOf_le`), whose mean is what its life history expects
(`LifeHistory.integral_birthsBetween_realize`), and every individual descends from founders through
births the genetic system allows (`Community.IsProducedBy.exists_founder`). Ecosystems produce such
births as they develop (`GELL.Ecology.Births`).

Each birth is credited once over its parents (`Parentage.birthCredit`): half to each parent of an
outcrossed offspring, all to the single parent of the others. The births credited to a parent are
its realized fitness (`BirthCredit.fitness`). With them, the Price (1970) equation holds for every
parentage (`Parentage.price`), and it is the Price theorem of quantitative genetics when the
parents are a whole population (`BirthCredit.price_eq_priceTheorem`): the change in the mean of any
trait, from a set of parents to their offspring, is the covariance between realized fitness and the
trait, plus the expected transmission, divided by mean fitness. The trait can be anything about
individuals: a trait at some age, a lifespan, or the impact of an individual on a pool, so that the
evolution of an ecosystem function obeys the same equation. Transmission is everything that happens
between parent and offspring: segregation and recombination, and development in an environment that
the parents may have changed.

## References

* Price, G. R. (1970). Selection and covariance. *Nature* 227, 520–521.
-/

/-! ## The Price equation for credited births -/

namespace BirthCredit

variable {ι : Type*}

/-- The realized fitness of `i`: the births among `B` credited to it by `κ`. -/
noncomputable def fitness (κ : ι → ι → ℝ) (B : Finset ι) (i : ι) : ℝ :=
  ∑ c ∈ B, κ c i

/-- The transmission from `i` to its offspring among `B`: the mean trait of its offspring, weighted
    by credit, less its own trait (`0` without offspring). -/
noncomputable def transmission (κ : ι → ι → ℝ) (B : Finset ι) (z : ι → ℝ) (i : ι) : ℝ :=
  if fitness κ B i = 0 then 0 else (∑ c ∈ B, κ c i * z c) / fitness κ B i - z i

/-- **The Price equation for credited births.** When every birth in `B` is credited once over the
    parents `A`, the change in the mean of a trait `z` from parents to offspring is the covariance
    of realized fitness and the trait, plus the mean of fitness times transmission, divided by mean
    fitness. -/
theorem price {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) {κ : ι → ι → ℝ}
    (hκ : ∀ c i, 0 ≤ κ c i) (hsum : ∀ c ∈ B, ∑ i ∈ A, κ c i = 1) (z : ι → ℝ) :
    meanOn B z - meanOn A z =
      (covOn A (fitness κ B) z + meanOn A (fun i => fitness κ B i * transmission κ B z i)) /
        meanOn A (fitness κ B) := by
  set W := fitness κ B with hWdef
  have hnA : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hnB : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  -- Every birth is credited once.
  have hW : ∑ i ∈ A, W i = B.card := by
    simp only [hWdef, fitness]
    rw [Finset.sum_comm, Finset.sum_congr rfl hsum]
    simp
  -- The offspring traits, credited to their parents, are the offspring traits.
  have hX : ∑ i ∈ A, ∑ c ∈ B, κ c i * z c = ∑ c ∈ B, z c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.sum_mul, hsum c hc, one_mul]
  have hWδ : ∀ i, W i * transmission κ B z i = (∑ c ∈ B, κ c i * z c) - W i * z i := fun i => by
    by_cases h0 : W i = 0
    · have hzero : ∀ c ∈ B, κ c i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hκ c i).mp h0
      have hX0 : ∑ c ∈ B, κ c i * z c = 0 :=
        Finset.sum_eq_zero fun c hc => by rw [hzero c hc, zero_mul]
      rw [h0, hX0]
      ring
    · simp only [transmission, ← hWdef, h0, ↓reduceIte]
      field_simp
  have hT : ∑ i ∈ A, W i * transmission κ B z i = ∑ c ∈ B, z c - ∑ i ∈ A, W i * z i := by
    rw [Finset.sum_congr rfl fun i _ => hWδ i, Finset.sum_sub_distrib, hX]
  simp only [covOn, meanOn, hW, hT]
  field_simp
  ring

/-- **The same Price equation as in quantitative genetics.** When the parents are a whole finite
    population, the change in the mean of a trait from parents to offspring is the Price theorem
    of `GELL.Genetics.PriceTheorem`, with the credited births as fitness and the
    transmission from parents to offspring as bias. -/
theorem price_eq_priceTheorem [Fintype ι]
    [Nonempty ι] {B : Finset ι} (hB : B.Nonempty) {κ : ι → ι → ℝ} (hκ : ∀ c i, 0 ≤ κ c i)
    (hsum : ∀ c ∈ B, ∑ i, κ c i = 1) (z : ι → ℝ) :
    meanOn B z - 𝔼[z] = priceTheorem (fitness κ B) z (transmission κ B z) := by
  have h := price Finset.univ_nonempty hB hκ hsum z
  rw [meanOn_univ, covOn_univ, meanOn_univ, meanOn_univ] at h
  rw [h, priceTheorem]
  ring

end BirthCredit

/-! ## Parentage -/

/-- How an individual came to be: a founder, the offspring of one parent, or the outcrossed
    offspring of two. An individual that is born is offspring `k` of event `n` of the parent that
    bears it. -/
inductive Birth (ι : Type*) where
  /-- A founder: it has no parent in the community. -/
  | founder
  /-- Offspring `k` of event `n` of mode `m` of the parent `p`, which reproduces alone. -/
  | alone (m : {m // m ∈ Mode.solitary}) (p : ι) (n k : ℕ)
  /-- Offspring `k` of outcrossing event `n` of the parent `p`, which bears it, conceived with the
      sire `q` at time `conception`. -/
  | outcrossed (p q : ι) (conception : Time) (n k : ℕ)

namespace Birth

variable {ι : Type*}

/-- `a` is a parent: the single one, or one of two. -/
def IsParent (a : ι) : Birth ι → Prop
  | .founder => False
  | .alone _ p _ _ => p = a
  | .outcrossed p q _ _ _ => p = a ∨ q = a

/-- Which offspring an individual is: `(p, m, n, k)` for offspring `k` of event `n` of mode `m` of
    `p`, and `none` for a founder. -/
def slot : Birth ι → Option (ι × Mode × ℕ × ℕ)
  | .founder => none
  | .alone m p n k => some (p, m, n, k)
  | .outcrossed p _ _ n k => some (p, .outcrossed, n, k)

/-- The parent that bears an offspring is one of its parents. -/
theorem isParent_of_slot {b : Birth ι} {p : ι} {m : Mode} {n k : ℕ}
    (h : b.slot = some (p, m, n, k)) : b.IsParent p := by
  rcases b with _ | ⟨m', p', n', k'⟩ | ⟨p', q, t, n', k'⟩
  · cases h
  · exact (Prod.mk.inj (Option.some.inj h)).1
  · exact Or.inl (Prod.mk.inj (Option.some.inj h)).1

/-- An offspring is borne: its mode is not siring. -/
theorem mem_bearing_of_slot {b : Birth ι} {p : ι} {m : Mode} {n k : ℕ}
    (h : b.slot = some (p, m, n, k)) : m ∈ Mode.bearing := by
  rcases b with _ | ⟨m', p', n', k'⟩ | ⟨p', q, t, n', k'⟩
  · cases h
  · obtain rfl := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1
    exact Mode.solitary_subset_bearing m'.2
  · obtain rfl := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1
    decide

variable {κ : Type*}

/-- The same birth with other names for the parents. -/
def rename : (b : Birth ι) → ((a : ι) → b.IsParent a → κ) → Birth κ
  | .founder, _ => .founder
  | .alone m p n k, f => .alone m (f p rfl) n k
  | .outcrossed p q t n k, f => .outcrossed (f p (.inl rfl)) (f q (.inr rfl)) t n k

/-- Renaming the parents keeps which of their offspring an individual is. -/
theorem slot_rename {b : Birth ι} {f : (a : ι) → b.IsParent a → κ} {s : κ × Mode × ℕ × ℕ}
    (h : (b.rename f).slot = some s) : ∃ p hp, f p hp = s.1 ∧ b.slot = some (p, s.2) := by
  rcases b with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
  · cases h
  · obtain rfl := Option.some.inj h
    exact ⟨p, rfl, rfl, rfl⟩
  · obtain rfl := Option.some.inj h
    exact ⟨p, .inl rfl, rfl, rfl⟩

/-- A founder stays one when the parents are renamed. -/
theorem rename_eq_founder_iff {b : Birth ι} {f : (a : ι) → b.IsParent a → κ} :
    b.rename f = .founder ↔ b = .founder := by
  rcases b with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩ <;> simp [rename]

/-- An offspring of one parent stays one when the parent is renamed. -/
theorem rename_eq_alone {b : Birth ι} {f : (a : ι) → b.IsParent a → κ}
    {m : {m // m ∈ Mode.solitary}} {p : κ} {n k : ℕ} (h : b.rename f = .alone m p n k) :
    ∃ p' hp, f p' hp = p ∧ b = .alone m p' n k := by
  rcases b with _ | ⟨m', p', n', k'⟩ | ⟨p', q', t', n', k'⟩
  · cases h
  · cases h
    exact ⟨p', rfl, rfl, rfl⟩
  · cases h

/-- An offspring of two parents stays one when the parents are renamed. -/
theorem rename_eq_outcrossed {b : Birth ι} {f : (a : ι) → b.IsParent a → κ} {p q : κ} {t : Time}
    {n k : ℕ} (h : b.rename f = .outcrossed p q t n k) :
    ∃ p' hp q' hq, f p' hp = p ∧ f q' hq = q ∧ b = .outcrossed p' q' t n k := by
  rcases b with _ | ⟨m', p', n', k'⟩ | ⟨p', q', t', n', k'⟩
  · cases h
  · cases h
  · cases h
    exact ⟨p', .inl rfl, q', .inr rfl, rfl, rfl, rfl⟩

end Birth

/-- The parentage of individuals indexed by `ι`: how each of them came to be. -/
abbrev Parentage (ι : Type*) := ι → Birth ι

namespace Parentage

variable {ι : Type*} (par : Parentage ι)

/-- `a` is a parent of `c`: its single parent, or one of the two parents of an outcrossed
    offspring. -/
def IsParent (a c : ι) : Prop :=
  (par c).IsParent a

/-- `a` is `c` or one of its ancestors: a chain of births leads from `a` to `c`. -/
def Descends (a c : ι) : Prop :=
  Relation.ReflTransGen par.IsParent a c

open Classical in
/-- The share of the birth of `c` credited to `i`: half to each parent of an outcrossed offspring,
    all to the single parent of the others, and nothing for founders. -/
noncomputable def birthCredit (c i : ι) : ℝ :=
  match par c with
  | .founder => 0
  | .alone _ p _ _ => if p = i then 1 else 0
  | .outcrossed p q _ _ _ => (if p = i then 1 / 2 else 0) + (if q = i then 1 / 2 else 0)

/-- A credit is never negative. -/
theorem birthCredit_nonneg (c i : ι) : 0 ≤ par.birthCredit c i := by
  unfold birthCredit
  rcases par c with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
  · exact le_rfl
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    split_ifs <;> norm_num

/-- The birth of an individual that is not a founder is credited once over any set that holds its
    parents. -/
theorem sum_birthCredit {A : Finset ι} {c : ι} (hc : par c ≠ .founder)
    (hA : ∀ a, par.IsParent a c → a ∈ A) : ∑ i ∈ A, par.birthCredit c i = 1 := by
  classical
  simp only [IsParent, birthCredit] at hA ⊢
  rcases hb : par c with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
  · exact absurd hb hc
  · rw [hb] at hA
    simp [hA p rfl]
  · rw [hb] at hA
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, hA p (Or.inl rfl), hA q (Or.inr rfl),
      ↓reduceIte]
    norm_num

/-- The offspring `B` are all born to parents in `A`. -/
def BornTo (A B : Finset ι) : Prop :=
  ∀ c ∈ B, par c ≠ .founder ∧ ∀ a, par.IsParent a c → a ∈ A

/-- **The Price equation in a community.** Take a set of parents `A` and of offspring `B`, each
    born to parents in `A`, and credit each birth once over its parents. The change in the mean of
    any trait `z` from parents to offspring is the covariance between realized fitness and the
    trait, plus the mean of fitness times transmission, divided by mean fitness. The trait can be
    any property of individuals, such as their impact on a pool. -/
theorem price {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) (hpar : par.BornTo A B)
    (z : ι → ℝ) :
    meanOn B z - meanOn A z =
      (covOn A (BirthCredit.fitness par.birthCredit B) z +
          meanOn A (fun i => BirthCredit.fitness par.birthCredit B i *
            BirthCredit.transmission par.birthCredit B z i)) /
        meanOn A (BirthCredit.fitness par.birthCredit B) :=
  BirthCredit.price hA hB par.birthCredit_nonneg
    (fun c hc => par.sum_birthCredit (hpar c hc).1 (hpar c hc).2) z

end Parentage

namespace Community

variable {S D ι Γ : Type*} {G : S → Type*} [Fintype Γ]

/-- The births of community `C` recorded by `par` are produced by its individuals under the genetic
    system `sys`, in the lives drawn by `ω`. -/
structure IsProducedBy (C : Community S G D ι) (sys : GeneticSystem (Sigma G) Γ)
    (par : Parentage ι) (ω : ι → Chance → Draw) : Prop where
  /-- Every offspring is borne by its parent at the time of its birth, in the life drawn for this
      parent. -/
  borne : ∀ {c p m n k}, (par c).slot = some (p, m, n, k) → (C p).Bears (ω p) m n k (C c).birth
  /-- No offspring is born twice. -/
  once : ∀ {c c' s}, (par c).slot = some s → (par c').slot = some s → c = c'
  /-- An offspring of one parent has a genotype that this parent can produce by its mode. -/
  genotype_alone : ∀ {c m p n k}, par c = .alone m p n k →
    sys.IsOffspring m (C p).genotype (C p).genotype (C c).genotype
  /-- An outcrossed offspring has a genotype that its two parents can produce. -/
  genotype_outcrossed : ∀ {c p q t n k}, par c = .outcrossed p q t n k →
    sys.IsOffspring .outcrossed (C p).genotype (C q).genotype (C c).genotype
  /-- An outcrossed offspring is conceived after the birth of its mother and by its own birth. -/
  conceived : ∀ {c p q t n k}, par c = .outcrossed p q t n k → (C p).birth < t ∧ t ≤ (C c).birth
  /-- The sire is alive at conception, in the life drawn for it, at an age at which it breeds. -/
  sire : ∀ {c p q t n k}, par c = .outcrossed p q t n k → 0 < ((C q).realize (ω q)).aliveProb t ∧
    (C q).lifeHistory.reproduction.BreedsAt .sired ((C q).age t)

namespace IsProducedBy

variable {C : Community S G D ι} {sys : GeneticSystem (Sigma G) Γ} {par : Parentage ι}
  {ω : ι → Chance → Draw} (h : C.IsProducedBy sys par ω)

include h

/-- A parent is born before its offspring. -/
theorem birth_lt {a c : ι} (hac : par.IsParent a c) : (C a).birth < (C c).birth := by
  rw [Parentage.IsParent] at hac
  rcases hc : par c with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩ <;> rw [hc] at hac
  · exact hac.elim
  · obtain rfl : p = a := hac
    exact (h.borne (by rw [hc]; rfl)).birth_lt
  · rcases hac with rfl | rfl
    · exact (h.borne (by rw [hc]; rfl)).birth_lt
    · have hpos := (h.sire hc).2.pos
      have : (C q).birth < t := by simpa [Individual.age] using hpos
      exact this.trans_le (h.conceived hc).2

/-- Everyone born by a time to parents in the community has them among those born by then, so that
    the Price equation holds between the two (`Parentage.price`). -/
theorem bornTo_bornBy {B : Finset ι} {t : Time}
    (hB : ∀ c ∈ B, par c ≠ .founder ∧ (C c).birth ≤ t) : par.BornTo (C.bornBy t) B :=
  fun c hc => ⟨(hB c hc).1, fun _ ha =>
    C.mem_bornBy.mpr ((h.birth_lt ha).le.trans (hB c hc).2)⟩

/-- The parent that bears an offspring is alive at its birth, in the life drawn for it. -/
theorem aliveProb_realize {c p : ι} {m : Mode} {n k : ℕ}
    (hc : (par c).slot = some (p, m, n, k)) :
    ((C p).realize (ω p)).aliveProb (C c).birth = 1 :=
  (h.borne hc).aliveProb_realize

/-- The parent that bears an offspring may be alive at its birth. -/
theorem aliveProb_pos {c p : ι} {m : Mode} {n k : ℕ} (hc : (par c).slot = some (p, m, n, k)) :
    0 < (C p).aliveProb (C c).birth :=
  (h.borne hc).aliveProb_pos

/-- The sire of an offspring may be alive at its conception. -/
theorem aliveProb_sire_pos {c p q : ι} {t : Time} {n k : ℕ}
    (hc : par c = .outcrossed p q t n k) : 0 < (C q).aliveProb t :=
  (C q).aliveProb_pos_of_realize (h.sire hc).1

/-- When the births of a community are produced by its individuals, every individual descends from
    a founder, through births that the genetic system allows. -/
theorem exists_founder (c : ι) : ∃ f, par f = .founder ∧ par.Descends f c := by
  -- Induction on the number of individuals born by the birth of `c`.
  induction hn : (C.bornBy (C c).birth).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    -- A parent of `c`, if it has one.
    have step : ∀ p, par.IsParent p c → ∃ f, par f = .founder ∧ par.Descends f c := fun p hp => by
      have hlt := h.birth_lt hp
      have hsub : C.bornBy (C p).birth ⊂ C.bornBy (C c).birth := by
        rw [Finset.ssubset_iff_of_subset (C.bornBy_mono hlt.le)]
        exact ⟨c, by simp, by simpa using hlt⟩
      obtain ⟨f, hf, hfp⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) p rfl
      exact ⟨f, hf, hfp.tail hp⟩
    rcases hc : par c with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
    · exact ⟨c, hc, Relation.ReflTransGen.refl⟩
    · exact step p (by rw [Parentage.IsParent, hc]; exact rfl)
    · exact step p (by rw [Parentage.IsParent, hc]; exact Or.inl rfl)

omit h in
/-- The offspring that `p` bears between times `t₁` and `t₂`, among those recorded. -/
def offspringOf (C : Community S G D ι) (par : Parentage ι) (p : ι) (t₁ t₂ : Time) : Set ι :=
  {c | (∃ m n k, (par c).slot = some (p, m, n, k)) ∧ t₁ < (C c).birth ∧ (C c).birth ≤ t₂}

/-- **Births and clutches agree.** The offspring that an individual bears between two times are
    among the births of the life drawn for it, so that they are not more numerous... -/
theorem ncard_offspringOf_le (p : ι) (t₁ t₂ : Time) :
    ((offspringOf C par p t₁ t₂).ncard : ℝ) ≤
      ((C p).lifeHistory.realize (ω p)).birthsBetween ((C p).age t₁) ((C p).age t₂) := by
  rw [LifeHistory.birthsBetween_realize, Nat.cast_le]
  have : Nonempty Mode := ⟨.clonal⟩
  choose! m n k hs using fun c (hc : c ∈ offspringOf C par p t₁ t₂) => hc.1
  refine Set.ncard_le_ncard_of_injOn (fun c => (m c, n c, k c)) (fun c hc => ?_)
    (fun c hc c' hc' heq => ?_) (LifeHistory.finite_births _ _ _ _)
  · exact (h.borne (hs c hc)).mem_births (Birth.mem_bearing_of_slot (hs c hc)) hc.2.1 hc.2.2
  · refine h.once (hs c hc) ?_
    simp only [Prod.mk.injEq] at heq
    rw [hs c' hc', heq.1, heq.2.1, heq.2.2]

/-- ...and they are as numerous when every offspring of this life is in the community, as when all
    find a mate. -/
theorem ncard_offspringOf_eq {p : ι} {t₁ t₂ : Time}
    (hall : ∀ s ∈ (C p).lifeHistory.births (ω p) ((C p).age t₁) ((C p).age t₂),
      ∃ c, (par c).slot = some (p, s)) :
    ((offspringOf C par p t₁ t₂).ncard : ℝ) =
      ((C p).lifeHistory.realize (ω p)).birthsBetween ((C p).age t₁) ((C p).age t₂) := by
  refine le_antisymm (h.ncard_offspringOf_le p t₁ t₂) ?_
  have hmem : ∀ s ∈ (C p).lifeHistory.births (ω p) ((C p).age t₁) ((C p).age t₂),
      ∀ c, (par c).slot = some (p, s) → c ∈ offspringOf C par p t₁ t₂ := by
    rintro ⟨m, n, k⟩ ⟨-, h₁, h₂, -⟩ c hc
    have hb := (h.borne hc).1
    dsimp only at h₁ h₂
    rw [hb] at h₁ h₂
    have h₁' := EReal.coe_lt_coe_iff.mp h₁
    have h₂' := EReal.coe_le_coe_iff.mp h₂
    simp only [Individual.age] at h₁' h₂'
    exact ⟨⟨m, n, k, hc⟩, by linarith, by linarith⟩
  have hfin : (offspringOf C par p t₁ t₂).Finite :=
    (C.finite_born t₂).subset fun c hc => hc.2.2
  rw [LifeHistory.birthsBetween_realize, Nat.cast_le]
  have : Nonempty ι := ⟨p⟩
  choose! c hc using hall
  refine Set.ncard_le_ncard_of_injOn c (fun s hs => hmem s hs _ (hc s hs))
    (fun s hs s' hs' heq => ?_) hfin
  have := (hc s hs).symm.trans (heq ▸ hc s' hs')
  exact (Prod.mk.inj (Option.some.inj this)).2

end IsProducedBy

end Community
