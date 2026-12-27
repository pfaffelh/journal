/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Journal.Notes.RandDoUnbundled

/-!
# Hypergeometric distributions from multisets

Material for step 6 of `DiscreteProbabilityRoadmap.md`: an urn is a multiset of colours. The
multivariate formula is `multiHyp_formula`, the formula for two colours is `hyp_formula`.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal
variable {ι : Type*} [DecidableEq ι]

namespace HypergeometricMultiset

/-- Draw `n` balls from the urn `s` (a multiset of colours), and count the balls of each colour. -/
noncomputable def multiHyp (s : Multiset ι) (n : ℕ) : Measure (ι → ℕ) :=
  ofMultiset ((s.powersetCard n).map fun t i ↦ t.count i)

/-- The hypergeometric distribution: the case of two colours, projected to the number of `true`. -/
noncomputable def hyp (a b n : ℕ) : Measure ℕ :=
  (multiHyp (.replicate a true + .replicate b false) n).map (· true)

/-- The number of draws with `m i` balls of colour `i`. -/
theorem card_filter_powersetCard [Fintype ι] (s : Multiset ι) :
    ∀ m : ι → ℕ, ((s.powersetCard (∑ i, m i)).filter fun t ↦ ∀ i, t.count i = m i).card =
      ∏ i, (s.count i).choose (m i) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m
    by_cases h : ∀ i, m i = 0
    · simp [h, Multiset.filter_singleton]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hs : ∑ i, m i ≠ 0 := fun h0 ↦ hi (by simpa using (Finset.sum_eq_zero_iff.1 h0) i)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
      rw [hk, Multiset.powersetCard_zero_right, Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · simpa using Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)
  | cons a s ih =>
    intro m
    have hr (m' : ι → ℕ) (h : ∀ i ≠ a, m' i = m i) :
        ∏ i ∈ Finset.univ.erase a, (s.count i).choose (m' i) =
          ∏ i ∈ Finset.univ.erase a, ((a ::ₘ s).count i).choose (m i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [h i (Finset.ne_of_mem_erase hi), Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
    rcases hn : m a with _ | j
    · rcases hk : ∑ i, m i with _ | k
      · have h0 (i : ι) : m i = 0 := by simpa using (Finset.sum_eq_zero_iff.1 hk) i
        simp [h0, Multiset.filter_singleton]
      · rw [Multiset.powersetCard_cons, Multiset.filter_add, Multiset.card_add, ← hk, ih m,
          Multiset.filter_eq_nil.2, Multiset.card_zero, add_zero,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i ↦ ((a ::ₘ s).count i).choose (m i)) (Finset.mem_univ a),
          hr m (fun _ _ ↦ rfl), hn]
        · simp
        · intro t ht h
          obtain ⟨t', -, rfl⟩ := Multiset.mem_map.1 ht
          have := h a
          rw [Multiset.count_cons_self, hn] at this
          omega
    · set m' := Function.update m a j with hm'
      have hsum : ∑ i, m i = ∑ i, m' i + 1 := by
        rw [← Finset.add_sum_erase _ m (Finset.mem_univ a),
          ← Finset.add_sum_erase _ m' (Finset.mem_univ a),
          Finset.sum_congr rfl fun i hi ↦
            show m' i = m i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        rw [hn, show m' a = j from Function.update_self _ _ _]; exact Nat.add_right_comm _ _ _
      have key : ((s.powersetCard (∑ i, m' i)).map (a ::ₘ ·)).filter (fun t ↦ ∀ i, t.count i = m i) =
          ((s.powersetCard (∑ i, m' i)).filter fun t ↦ ∀ i, t.count i = m' i).map (a ::ₘ ·) := by
        rw [Multiset.filter_map]
        congr 1
        refine Multiset.filter_congr fun t _ ↦ forall_congr' fun i ↦ ?_
        by_cases hi : i = a
        · subst hi; simp [hm', hn]
        · simp [hm', hi, Multiset.count_cons_of_ne hi]
      have h1 := ih m
      rw [hsum] at h1
      rw [hsum, Multiset.powersetCard_cons, Multiset.filter_add, Multiset.card_add, h1, key,
        Multiset.card_map, ih m',
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun i ↦ (s.count i).choose (m' i)) (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun i ↦ ((a ::ₘ s).count i).choose (m i)) (Finset.mem_univ a),
        hr m (fun _ _ ↦ rfl), hr m' (fun i hi ↦ Function.update_of_ne hi _ _), ← add_mul]
      congr 1
      simp [hm', hn, Nat.choose_succ_succ, add_comm]

theorem multiHyp_formula [Fintype ι] (s : Multiset ι) (m : ι → ℕ) :
    multiHyp s (∑ i, m i) {m} =
      (∏ i, (s.count i).choose (m i) : ℕ) / (s.card.choose (∑ i, m i) : ℝ≥0∞) := by
  classical
  rw [multiHyp, ofMultiset_apply_singleton, ← card_filter_powersetCard]
  simp only [Multiset.count_map, Multiset.card_map, Multiset.card_powersetCard]
  congr 2
  trans ((s.powersetCard (∑ i, m i)).filter fun t ↦ m = fun i ↦ t.count i).card
  · congr!
  · congr 1
    exact Multiset.filter_congr fun t _ ↦ by rw [eq_comm, funext_iff]

open scoped Classical in
theorem ofMultiset_eq {α : Type*} [MeasurableSpace α] (S : Multiset α) :
    ofMultiset S = (S.card : ℝ≥0∞)⁻¹ • (S.map dirac).sum := by
  rw [ofMultiset, Finset.sum_multiset_map_count, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, div_eq_mul_inv, mul_comm]

open scoped Classical in
theorem map_ofMultiset {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (S : Multiset α)
    {f : α → β} (hf : Measurable f) : (ofMultiset S).map f = ofMultiset (S.map f) := by
  rw [ofMultiset_eq, ofMultiset_eq, Measure.map_smul (hf := hf.aemeasurable), Multiset.card_map]
  congr 1
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => rw [Multiset.map_cons, Multiset.sum_cons, Measure.map_add _ _ hf, ih, map_dirac' hf]; simp

theorem hyp_formula (a b k m : ℕ) :
    hyp a b (k + m) {k} = (a.choose k * b.choose m : ℕ) / ((a + b).choose (k + m) : ℝ≥0∞) := by
  have h := card_filter_powersetCard (.replicate a true + .replicate b false)
    (fun c ↦ bif c then k else m)
  simp only [Fintype.sum_bool, Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Multiset.count_add,
    Multiset.count_replicate] at h
  rw [hyp, multiHyp, map_ofMultiset _ (measurable_pi_apply _), ofMultiset_apply_singleton]
  simp only [Multiset.map_map, Multiset.count_map, Multiset.card_map, Multiset.card_powersetCard,
    Function.comp_apply, Multiset.card_add, Multiset.card_replicate]
  congr 2
  simp only [ite_true, reduceCtorEq, ite_false, add_zero, zero_add] at h
  rw [← h]
  trans ((Multiset.powersetCard (k + m) (.replicate a true + .replicate b false)).filter
    fun t ↦ k = t.count true).card
  · congr!
  trans ((Multiset.powersetCard (k + m) (.replicate a true + .replicate b false)).filter
    fun t ↦ ∀ c, t.count c = bif c then k else m).card
  swap
  · congr!
  congr 1
  refine Multiset.filter_congr fun t ht ↦ ?_
  have hc := (Multiset.mem_powersetCard.1 ht).2
  have h2 : t.count true + t.count false = t.card := by
    simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := t) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
  clear h
  omega

/-- `multiHyp` in `do`-notation, with the σ-algebra `⊤` on multisets inside the definition. -/
noncomputable def multiHypDo (s : Multiset ι) (n : ℕ) : Measure (ι → ℕ) :=
  letI : MeasurableSpace (Multiset ι) := ⊤
  do_rand
    let t ← ofMultiset (s.powersetCard n)
    return fun i ↦ t.count i

theorem multiHypDo_eq (s : Multiset ι) (n : ℕ) : multiHypDo s n = multiHyp s n := by
  let _ : MeasurableSpace (Multiset ι) := ⊤
  have hf : Measurable fun (t : Multiset ι) (i : ι) ↦ t.count i := measurable_from_top
  exact (bind_dirac_eq_map _ hf).trans (map_ofMultiset _ hf)

end HypergeometricMultiset
