/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# `IsDiscreteMeasure`, with `def discreteMeasure`

Prototype of David Ledvinka's proposal on PR #34138:

```
def discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α := sum fun i ↦ p i • dirac (x i)
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id
```

The point of the class: with `[MeasurableSingletonClass α] [IsDiscreteMeasure μ] [SFinite μ]`,
every set is `μ`-null-measurable and every function is `μ`-a.e.-measurable, also on uncountable
spaces such as `ℝ`. Hence the monad laws hold without measurability side conditions.

Compare with `IsDiscreteMeasureNoDef.lean`, which is the same file without the definition.

## Main results

* `IsDiscreteMeasure.exists_countable`: an s-finite discrete measure lives on a countable set.
* `isDiscreteMeasure_of_countable`: conversely, a measure living on a countable set is discrete.
* `IsDiscreteMeasure.nullMeasurableSet`, `IsDiscreteMeasure.aemeasurable`.
* `dirac_bind''`, `bind_bind''`, `bind_dirac_eq_map''`: monad laws without measurability.
* Instances for countable spaces, `dirac`, `bernoulliMeasure`, `poissonMeasure`, `Po(ℝ, r)`,
  `binomial`.
-/

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-! ## Definition and class -/

/-- The discrete measure with weights `p` at the points `x`. -/
noncomputable def discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α :=
  sum fun i ↦ p i • dirac (x i)

/-- A measure is discrete if it is a sum of weighted diracs. -/
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id

instance (p : α → ℝ≥0∞) : IsDiscreteMeasure (discreteMeasure p id) := ⟨⟨p, rfl⟩⟩

lemma discreteMeasure_id_apply (p : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    discreteMeasure p id s = ∑' a, s.indicator p a := by
  rw [discreteMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h, dirac_apply' _ hs]

section MeasurableSingletonClass

variable [MeasurableSingletonClass α]

@[simp]
lemma discreteMeasure_id_apply_singleton (p : α → ℝ≥0∞) (a : α) :
    discreteMeasure p id {a} = p a :=
  sum_smul_dirac_singleton

lemma IsDiscreteMeasure.eq (μ : Measure α) [IsDiscreteMeasure μ] :
    discreteMeasure (fun a ↦ μ {a}) id = μ := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq_discreteMeasure (μ := μ)
  simp only [discreteMeasure_id_apply_singleton]

/-! ## Discrete measures live on countable sets -/

/-- An s-finite discrete measure lives on a countable set. -/
lemma IsDiscreteMeasure.exists_countable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ] :
    ∃ C : Set α, C.Countable ∧ μ Cᶜ = 0 := by
  obtain ⟨p, hp⟩ := IsDiscreteMeasure.exists_eq_discreteMeasure (μ := μ)
  have hsing (a : α) : μ {a} = p a := by rw [hp, discreteMeasure_id_apply_singleton]
  have hC : {a | p a ≠ 0}.Countable := by
    have := countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun a : α ↦ ({a} : Set α))
      (fun _ ↦ measurableSet_singleton _) (fun a b hab ↦ disjoint_singleton.2 hab)
    simpa [hsing, pos_iff_ne_zero] using this
  refine ⟨_, hC, ?_⟩
  rw [hp, discreteMeasure_id_apply _ hC.measurableSet.compl, tsum_eq_zero_iff]
  intro a
  by_cases h : p a = 0 <;> simp [h]

/-- A measure that lives on a countable set is discrete. -/
lemma isDiscreteMeasure_of_countable {μ : Measure α} {C : Set α} (hC : C.Countable)
    (hμ : μ Cᶜ = 0) : IsDiscreteMeasure μ := by
  refine ⟨⟨fun a ↦ μ {a}, ?_⟩⟩
  ext s hs
  have hw : s.indicator (fun a ↦ μ {a}) = (s ∩ C).indicator (fun a ↦ μ {a}) := by
    ext a
    by_cases haC : a ∈ C
    · by_cases has : a ∈ s <;> simp [has, haC]
    · have h0 : μ {a} = 0 := measure_mono_null (singleton_subset_iff.2 haC) hμ
      by_cases has : a ∈ s <;> simp [has, haC, h0]
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  rw [discreteMeasure_id_apply _ hs, hw, ← tsum_subtype,
    ← measure_inter_add_sdiff s hC.measurableSet, hdiff, add_zero]
  exact (tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
    (fun _ _ ↦ measurableSet_singleton _)).symm

/-! ## Measurability for free -/

section countableSupport

variable {μ : Measure α} {C : Set α}

omit [MeasurableSingletonClass α] in
lemma ae_mem_of_measure_compl_eq_zero (hμ : μ Cᶜ = 0) : ∀ᵐ a ∂μ, a ∈ C :=
  (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ h ↦ not_not.1 h

lemma nullMeasurableSet_of_countable (hC : C.Countable) (hμ : μ Cᶜ = 0) (s : Set α) :
    NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    (hC.mono inter_subset_right).measurableSet.nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

lemma aemeasurable_of_countable (hC : C.Countable) (hμ : μ Cᶜ = 0) (f : α → β) :
    AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  rw [← restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl_eq_zero hμ)]
  exact aemeasurable_restrict_of_measurable_subtype hC.measurableSet .of_discrete

/-- A measure that lives on a countable set is s-finite. -/
lemma sFinite_of_countable (hC : C.Countable) (hμ : μ Cᶜ = 0) : SFinite μ := by
  have : Countable C := hC.to_subtype
  have h : μ = sum fun c : C ↦ μ {(c : α)} • dirac (c : α) := by
    ext s hs
    have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
    rw [Measure.sum_apply _ hs]
    calc μ s = μ (s ∩ C) := by
          rw [← measure_inter_add_sdiff s hC.measurableSet, hdiff, add_zero]
      _ = ∑' x : ↑(s ∩ C), μ {(x : α)} :=
          (tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
            (fun _ _ ↦ measurableSet_singleton _)).symm
      _ = ∑' a, (s ∩ C).indicator (fun a ↦ μ {a}) a := tsum_subtype (s ∩ C) (fun a ↦ μ {a})
      _ = ∑' c : C, s.indicator (fun a ↦ μ {a}) c := by
          rw [tsum_subtype C, indicator_indicator, inter_comm]
      _ = _ := tsum_congr fun c ↦ by by_cases h : (c : α) ∈ s <;> simp [h, dirac_apply' _ hs]
  rw [h]
  infer_instance

end countableSupport

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]

lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  nullMeasurableSet_of_countable hC hμ s

lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  aemeasurable_of_countable hC hμ f

/-! ## Monad laws without measurability -/

omit [IsDiscreteMeasure μ] [SFinite μ] in
@[simp]
lemma dirac_bind'' (a : α) (f : α → Measure β) : (dirac a).bind f = f a := by
  have hf : AEMeasurable f (dirac a) :=
    aemeasurable_of_countable (countable_singleton a) (by simp) f
  have h := hf.ae_eq_mk
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h
  rw [bind_congr_right hf.ae_eq_mk, dirac_bind hf.measurable_mk, h]

omit [IsDiscreteMeasure μ] [SFinite μ] in
/-- `μ.bind f` lives on the union of the supports of the `f a`, `a` in the support of `μ`. -/
lemma bind_measure_compl_eq_zero {C : Set α} (hC : C.Countable) (hμ : μ Cᶜ = 0)
    {f : α → Measure β} {D : α → Set β} (hD : ∀ a, (D a).Countable) (hf : ∀ a, f a (D a)ᶜ = 0)
    [MeasurableSingletonClass β] : μ.bind f (⋃ a ∈ C, D a)ᶜ = 0 := by
  have hm : MeasurableSet (⋃ a ∈ C, D a)ᶜ := (hC.biUnion fun a _ ↦ hD a).measurableSet.compl
  rw [bind_apply hm (aemeasurable_of_countable hC hμ f)]
  have h0 : (fun a ↦ f a (⋃ a ∈ C, D a)ᶜ) =ᵐ[μ] 0 :=
    (ae_mem_of_measure_compl_eq_zero hμ).mono fun a ha ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem ha)) (hf a)
  rw [lintegral_congr_ae h0]
  simp

variable [MeasurableSingletonClass β]

/-- `bind` of discrete measures is discrete and lives on a countable set. -/
lemma IsDiscreteMeasure.exists_countable_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] : ∃ C : Set β, C.Countable ∧ μ.bind f Cᶜ = 0 := by
  obtain ⟨C, hC, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  choose D hD hf using fun a ↦ IsDiscreteMeasure.exists_countable (f a)
  exact ⟨_, hC.biUnion fun a _ ↦ hD a, bind_measure_compl_eq_zero μ hC hμ hD hf⟩

instance isDiscreteMeasure_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] : IsDiscreteMeasure (μ.bind f) :=
  have ⟨_, hC, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  isDiscreteMeasure_of_countable hC h

instance sFinite_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] : SFinite (μ.bind f) :=
  have ⟨_, hC, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  sFinite_of_countable hC h

instance isDiscreteMeasure_map (g : α → β) : IsDiscreteMeasure (μ.map g) := by
  obtain ⟨C, hC, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  refine isDiscreteMeasure_of_countable (hC.image g) ?_
  rw [map_apply_of_aemeasurable (IsDiscreteMeasure.aemeasurable μ g)
    (hC.image g).measurableSet.compl]
  exact measure_mono_null (show g ⁻¹' (g '' C)ᶜ ⊆ Cᶜ from fun a ha h ↦ ha ⟨a, h, rfl⟩) hμ

instance sFinite_map' (g : α → β) : SFinite (μ.map g) := by
  obtain ⟨C, hC, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  refine sFinite_of_countable (hC.image g) ?_
  rw [map_apply_of_aemeasurable (IsDiscreteMeasure.aemeasurable μ g)
    (hC.image g).measurableSet.compl]
  exact measure_mono_null (show g ⁻¹' (g '' C)ᶜ ⊆ Cᶜ from fun a ha h ↦ ha ⟨a, h, rfl⟩) hμ

/-- Associativity of `bind`, without measurability side conditions. -/
lemma bind_bind'' (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] [∀ a, SFinite (f a)]
    (g : β → Measure γ) : (μ.bind f).bind g = μ.bind fun a ↦ (f a).bind g :=
  bind_bind (IsDiscreteMeasure.aemeasurable μ f) (IsDiscreteMeasure.aemeasurable _ g)

omit [MeasurableSingletonClass β] in
/-- `return` after a draw is a pushforward, for every function `g`. -/
lemma bind_dirac_eq_map'' (g : α → β) : μ.bind (fun a ↦ dirac (g a)) = μ.map g := by
  have hg := IsDiscreteMeasure.aemeasurable μ g
  rw [bind_congr_right (g := fun a ↦ dirac (hg.mk g a)) (hg.ae_eq_mk.mono fun a ha ↦ by rw [ha]),
    bind_dirac_eq_map _ hg.measurable_mk]
  exact (map_congr hg.ae_eq_mk).symm

omit [MeasurableSingletonClass β] in
instance isProbabilityMeasure_bind'' [IsProbabilityMeasure μ] (f : α → Measure β)
    [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  isProbabilityMeasure_bind (IsDiscreteMeasure.aemeasurable μ f) (ae_of_all _ inferInstance)

/-! ## Instances -/

omit [IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass β] in
instance [Countable α] : IsDiscreteMeasure μ :=
  isDiscreteMeasure_of_countable countable_univ (by simp)

omit [IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass β] in
instance (a : α) : IsDiscreteMeasure (dirac a) :=
  isDiscreteMeasure_of_countable (countable_singleton a) (by simp)

omit [IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass β] in
instance (x y : α) (p : unitInterval) : IsDiscreteMeasure (bernoulliMeasure x y p) := by
  refine isDiscreteMeasure_of_countable (C := {x, y}) (by simp) ?_
  simp [bernoulliMeasure_def]

end MeasurableSingletonClass

instance (r : ℝ≥0) : IsDiscreteMeasure (poissonMeasure r) := ⟨⟨_, rfl⟩⟩

/-! ## Examples on `ℝ`: no measurability anywhere -/

example (r : ℝ≥0) (s : Set ℝ) : NullMeasurableSet s Po(ℝ, r) :=
  IsDiscreteMeasure.nullMeasurableSet _ s

example (r : ℝ≥0) (f g : ℝ → Measure ℝ) [∀ x, IsDiscreteMeasure (f x)] [∀ x, SFinite (f x)] :
    (Po(ℝ, r).bind f).bind g = Po(ℝ, r).bind fun x ↦ (f x).bind g :=
  bind_bind'' _ f g

example (x y : ℝ) (p : unitInterval) (f : ℝ → ℝ) :
    (bernoulliMeasure x y p).bind (fun a ↦ dirac (f a)) = (bernoulliMeasure x y p).map f :=
  bind_dirac_eq_map'' _ f

/-- A two-stage experiment on `ℝ`: Poisson number of coins, each with arbitrary real payoffs. -/
example (r : ℝ≥0) (p : unitInterval) (u v : ℝ → ℝ) :
    IsProbabilityMeasure (Po(ℝ, r).bind fun n ↦ bernoulliMeasure (u n) (v n) p) := inferInstance


end MeasureTheory.Measure
