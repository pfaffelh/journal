/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# σ-algebras on lists and multisets

Material for step 5 of `DiscreteProbabilityRoadmap.md`. A set of lists is measurable if, for every
`n`, its lists of length `n` form a measurable set in the product `Fin n → α`. So `List α` is the
disjoint union of the products. A set of multisets is measurable if the set of lists representing
its elements is. For countable `α` with measurable points, both are `⊤`.
-/

namespace ListMeasurable

open MeasureTheory Set
variable {α : Type*} [MeasurableSpace α]

/-- `S` is measurable iff for every `n`, the lists of length `n` in `S` are measurable in `α ^ n` -/
instance listMS : MeasurableSpace (List α) := ⨅ n, MeasurableSpace.pi.map (List.ofFn (n := n))

lemma measurableSet_list {S : Set (List α)} :
    MeasurableSet S ↔ ∀ n, MeasurableSet ((List.ofFn (n := n)) ⁻¹' S) := by
  rw [listMS, MeasurableSpace.measurableSet_iInf]; rfl

lemma measurable_ofFn (n : ℕ) : Measurable (List.ofFn (n := n) (α := α)) :=
  fun _ h ↦ measurableSet_list.1 h n

lemma measurable_from_list {β : Type*} [MeasurableSpace β] {f : List α → β} :
    Measurable f ↔ ∀ n, Measurable fun v : Fin n → α ↦ f (List.ofFn v) :=
  ⟨fun h n ↦ h.comp (measurable_ofFn n), fun h _ hs ↦ measurableSet_list.2 fun n ↦ h n hs⟩

lemma measurable_length : Measurable (List.length (α := α)) :=
  measurable_from_list.2 fun n ↦ by simp

lemma measurable_singletonList : Measurable fun x : α ↦ [x] := by
  have : (fun x : α ↦ [x]) = List.ofFn ∘ fun x (_ : Fin 1) ↦ x := by ext1 x; simp
  rw [this]; exact (measurable_ofFn 1).comp (by fun_prop)

lemma measurable_map {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f) :
    Measurable (List.map f) := measurable_from_list.2 fun n ↦ by
  have : (fun v : Fin n → α ↦ List.map f (List.ofFn v)) = List.ofFn ∘ fun v i ↦ f (v i) := by
    ext1 v; simp [List.map_ofFn, Function.comp_def]
  rw [this]; exact (measurable_ofFn n).comp (by fun_prop)

lemma measurable_countP {p : α → Bool} (hp : Measurable p) : Measurable (List.countP p) :=
  measurable_from_list.2 fun n ↦ by
    have : (fun v : Fin n → α ↦ List.countP p (List.ofFn v)) =
        fun v ↦ ∑ i, (p (v i)).toNat := by
      ext1 v
      rw [← List.sum_ofFn]
      induction n with
      | zero => simp
      | succ n ih => simp [List.ofFn_succ, List.countP_cons, ih, add_comm, Bool.toNat, Bool.cond_eq_ite]
    rw [this]; fun_prop

lemma measurableEmbedding_ofFn (n : ℕ) : MeasurableEmbedding (List.ofFn (n := n) (α := α)) where
  injective := List.ofFn_injective
  measurable := measurable_ofFn n
  measurableSet_image' s hs := measurableSet_list.2 fun m ↦ by
    by_cases h : m = n
    · subst h; rwa [preimage_image_eq _ List.ofFn_injective]
    · convert MeasurableSet.empty
      ext v; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨w, -, hw⟩
      exact h (by simpa using (congrArg List.length hw).symm)

lemma measurable_cons : Measurable fun q : α × List α ↦ q.1 :: q.2 := by
  intro S hS
  let g (n : ℕ) : α × (Fin n → α) → α × List α := Prod.map id List.ofFn
  have hg (n : ℕ) : MeasurableEmbedding (g n) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_ofFn n)
  have hU : (fun q : α × List α ↦ q.1 :: q.2) ⁻¹' S =
      ⋃ n, g n '' ((fun q : α × (Fin n → α) ↦ List.ofFn (Fin.cons q.1 q.2 : Fin (n + 1) → α)) ⁻¹' S) := by
    ext ⟨a, l⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists]
    constructor
    · intro h
      exact ⟨l.length, a, l.get, by simpa [List.ofFn_succ] using h, by simp [g]⟩
    · rintro ⟨n, b, v, h, hb⟩
      simp only [g, Prod.map_apply, id_eq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simpa [List.ofFn_succ] using h
  rw [hU]
  refine .iUnion fun n ↦ (hg n).measurableSet_image.2 (((measurable_ofFn (n + 1)).comp ?_) hS)
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i using Fin.cases <;> simp <;> fun_prop

/-- For countable `α` with measurable points, this is `⊤`. -/
instance [Countable α] [MeasurableSingletonClass α] : DiscreteMeasurableSpace (List α) :=
  ⟨fun _ ↦ measurableSet_list.2 fun _ ↦ .of_discrete⟩

/-- The quotient of the σ-algebra on lists. -/
instance multisetMS : MeasurableSpace (Multiset α) := listMS.map Multiset.ofList

lemma measurable_coe_multiset : Measurable (Multiset.ofList (α := α)) := fun _ h ↦ h

lemma measurable_from_multiset {β : Type*} [MeasurableSpace β] {f : Multiset α → β} :
    Measurable f ↔ Measurable fun l : List α ↦ f (Multiset.ofList l) :=
  ⟨fun h ↦ h.comp measurable_coe_multiset, fun h _ hs ↦ h hs⟩

/-- The number of points in a measurable set. -/
lemma measurable_multiset_countP {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable (Multiset.countP p) :=
  measurable_from_multiset.2 <| by
    simpa using measurable_countP (p := fun a ↦ decide (p a)) (measurable_to_bool (by
      convert hp using 1; ext a; simp))

lemma measurable_multiset_count [DecidableEq α] [MeasurableSingletonClass α] (a : α) :
    Measurable (Multiset.count a) :=
  measurable_multiset_countP (by
    convert measurableSet_singleton a using 1; ext b; simp [eq_comm])

instance [Countable α] [MeasurableSingletonClass α] : DiscreteMeasurableSpace (Multiset α) :=
  ⟨fun s ↦ show MeasurableSet (Multiset.ofList ⁻¹' s) from .of_discrete⟩

end ListMeasurable
