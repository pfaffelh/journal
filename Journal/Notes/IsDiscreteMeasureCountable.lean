/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# `IsDiscreteMeasure`: living on countably many measurable points

Variant for PR #34138 (compare `IsDiscreteMeasure.lean`, `IsDiscreteMeasureNoDef.lean`).
The class does not mention any spelling of a discrete measure, and it puts no condition on the
space, only on the atoms:

```
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_countable : ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet {c}) ∧ μ Cᶜ = 0
```

## Main results

* Every function is a.e.-measurable and every set is null-measurable
  (`IsDiscreteMeasure.aemeasurable`, `IsDiscreteMeasure.nullMeasurableSet`); `SFinite` is an
  instance; `IsDiscreteMeasure.sum_smul_dirac : sum (fun a ↦ μ {a} • dirac a) = μ`.
* Closure: `dirac` (iff the point is measurable), `c • μ`, `μ + ν`, `sum`, `map` (measurable
  points in the target), `bind` (no measurability of the kernel), `join` (the atoms of `m` need
  not be measurable points).
* Monad laws without measurability: `dirac_bind''`, `bind_bind''`, `bind_dirac_eq_map''`.
* Generic API from point masses: `apply_eq_tsum`, `lintegral_eq_tsum`, `integral_eq_tsum`,
  `ext_iff`, `isProbabilityMeasure_iff`.
* With `MeasurableSingletonClass`: `isDiscreteMeasure_iff_exists_sum` (equivalence with
  "sum of diracs + s-finite", David Ledvinka's formulation).
* On `ℝ`: finite measures are measurable points of `Measure ℝ`, so discrete mixtures of finite
  measures on `ℝ` are discrete measures on `Measure ℝ`.
-/

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A measure is discrete if it lives on countably many measurable points. -/
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0

/-! ## Countable sets of measurable points -/

section countable

variable {μ : Measure α} {C : Set α}

lemma measurableSet_of_countable_of_singleton (hC : C.Countable)
    (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) : MeasurableSet C := by
  rw [← biUnion_of_singleton C]
  exact .biUnion hC hCm

lemma ae_mem_of_measure_compl_eq_zero (hμ : μ Cᶜ = 0) : ∀ᵐ a ∂μ, a ∈ C :=
  (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ h ↦ not_not.1 h

variable (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) (hμ : μ Cᶜ = 0)
include hC hCm hμ

lemma aemeasurable_of_countable (f : α → β) : AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  have : MeasurableSingletonClass C := ⟨fun c ↦ by
    have := (hCm c c.2).preimage (measurable_subtype_coe (p := (· ∈ C)))
    convert this using 1
    ext x
    simp [Subtype.ext_iff]⟩
  rw [← restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl_eq_zero hμ)]
  exact aemeasurable_restrict_of_measurable_subtype
    (measurableSet_of_countable_of_singleton hC hCm) .of_discrete

lemma nullMeasurableSet_of_countable (s : Set α) : NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    (measurableSet_of_countable_of_singleton (hC.mono inter_subset_right)
      fun c hc ↦ hCm c hc.2).nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

lemma eq_sum_subtype_of_countable : μ = sum fun c : C ↦ μ {(c : α)} • dirac (c : α) := by
  ext s hs
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  rw [Measure.sum_apply _ hs]
  calc μ s = μ (s ∩ C) := by
        rw [← measure_inter_add_sdiff s (measurableSet_of_countable_of_singleton hC hCm), hdiff,
          add_zero]
    _ = ∑' x : ↑(s ∩ C), μ {(x : α)} :=
        (tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
          (fun y hy ↦ hCm y hy.2)).symm
    _ = ∑' a, (s ∩ C).indicator (fun a ↦ μ {a}) a := tsum_subtype (s ∩ C) (fun a ↦ μ {a})
    _ = ∑' c : C, s.indicator (fun a ↦ μ {a}) c := by
        rw [tsum_subtype C, indicator_indicator, inter_comm]
    _ = _ := tsum_congr fun c ↦ by by_cases h : (c : α) ∈ s <;> simp [h, dirac_apply' _ hs]

lemma eq_sum_of_countable : (sum fun a ↦ μ {a} • dirac a) = μ := by
  ext s hs
  have hw : s.indicator (fun a ↦ μ {a}) = (s ∩ C).indicator (fun a ↦ μ {a}) := by
    ext a
    by_cases haC : a ∈ C
    · by_cases has : a ∈ s <;> simp [has, haC]
    · have h0 : μ {a} = 0 := measure_mono_null (singleton_subset_iff.2 haC) hμ
      by_cases has : a ∈ s <;> simp [has, haC, h0]
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  have hsum : (sum fun a ↦ μ {a} • dirac a) s = ∑' a, s.indicator (fun a ↦ μ {a}) a := by
    rw [Measure.sum_apply _ hs]
    refine tsum_congr fun a ↦ ?_
    by_cases h : a ∈ s <;> simp [h, dirac_apply' _ hs]
  rw [hsum, hw, ← tsum_subtype,
    ← measure_inter_add_sdiff s (measurableSet_of_countable_of_singleton hC hCm), hdiff, add_zero]
  exact tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
    (fun y hy ↦ hCm y hy.2)

end countable

/-! ## Basic consequences of the class -/

section basic

variable (μ : Measure α) [IsDiscreteMeasure μ]

lemma IsDiscreteMeasure.sum_smul_dirac : (sum fun a ↦ μ {a} • dirac a) = μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  eq_sum_of_countable hC hCm hμ

/-- `SFinite` comes for free. -/
instance (priority := 100) IsDiscreteMeasure.sFinite : SFinite μ := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  have : Countable C := hC.to_subtype
  rw [eq_sum_subtype_of_countable hC hCm hμ]
  infer_instance

lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  nullMeasurableSet_of_countable hC hCm hμ s

lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  aemeasurable_of_countable hC hCm hμ f

end basic

/-! ## Closure properties -/

section closure

lemma isDiscreteMeasure_dirac_iff {a : α} : IsDiscreteMeasure (dirac a) ↔ MeasurableSet {a} := by
  refine ⟨fun ⟨C, _, hCm, hμ⟩ ↦ ?_, fun ha ↦
    ⟨⟨{a}, countable_singleton a, by simpa using ha, by rw [dirac_apply' _ ha.compl]; simp⟩⟩⟩
  by_contra h
  have haC : a ∈ C := by
    by_contra haC
    rw [dirac_apply_of_mem haC] at hμ
    exact one_ne_zero hμ
  exact h (hCm a haC)

instance [MeasurableSingletonClass α] (a : α) : IsDiscreteMeasure (dirac a) :=
  isDiscreteMeasure_dirac_iff.2 (measurableSet_singleton a)

instance [Countable α] [MeasurableSingletonClass α] (μ : Measure α) : IsDiscreteMeasure μ :=
  ⟨⟨univ, countable_univ, fun c _ ↦ measurableSet_singleton c, by simp⟩⟩

instance (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0∞) : IsDiscreteMeasure (c • μ) :=
  have ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  ⟨⟨C, hC, hCm, by simp [hμ]⟩⟩

instance (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0) : IsDiscreteMeasure (c • μ) :=
  have ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  ⟨⟨C, hC, hCm, by simp [hμ]⟩⟩

instance {ι : Type*} [Countable ι] (μ : ι → Measure α) [∀ i, IsDiscreteMeasure (μ i)] :
    IsDiscreteMeasure (sum μ) := by
  choose C hC hCm hμ using fun i ↦ IsDiscreteMeasure.exists_countable (μ := μ i)
  have hpts : ∀ x ∈ ⋃ i, C i, MeasurableSet ({x} : Set α) := by
    intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    exact hCm i x hx
  have hE := measurableSet_of_countable_of_singleton (countable_iUnion hC) hpts
  refine ⟨⟨_, countable_iUnion hC, hpts, ?_⟩⟩
  rw [Measure.sum_apply _ hE.compl, tsum_eq_zero_iff]
  exact fun i ↦ measure_mono_null (compl_subset_compl.2 (subset_iUnion C i)) (hμ i)

instance (μ ν : Measure α) [IsDiscreteMeasure μ] [IsDiscreteMeasure ν] :
    IsDiscreteMeasure (μ + ν) := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  obtain ⟨D, hD, hDm, hν⟩ := IsDiscreteMeasure.exists_countable (μ := ν)
  refine ⟨⟨C ∪ D, hC.union hD, fun x hx ↦ hx.elim (hCm x) (hDm x), ?_⟩⟩
  rw [add_apply, measure_mono_null (compl_subset_compl.2 subset_union_left) hμ,
    measure_mono_null (compl_subset_compl.2 subset_union_right) hν, add_zero]

variable (μ : Measure α) [IsDiscreteMeasure μ]

/-- `bind` of discrete measures is discrete. No measurability of `f` is needed. -/
instance isDiscreteMeasure_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] :
    IsDiscreteMeasure (μ.bind f) := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  choose D hD hDm hf using fun a ↦ IsDiscreteMeasure.exists_countable (μ := f a)
  have hpts : ∀ x ∈ ⋃ a ∈ C, D a, MeasurableSet ({x} : Set β) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨a, -, hx⟩ := hx
    exact hDm a x hx
  have hE := measurableSet_of_countable_of_singleton (hC.biUnion fun a _ ↦ hD a) hpts
  refine ⟨⟨_, hC.biUnion fun a _ ↦ hD a, hpts, ?_⟩⟩
  rw [bind_apply hE.compl (aemeasurable_of_countable hC hCm hμ f)]
  have h0 : (fun a ↦ f a (⋃ a ∈ C, D a)ᶜ) =ᵐ[μ] 0 :=
    (ae_mem_of_measure_compl_eq_zero hμ).mono fun a ha ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem ha)) (hf a)
  rw [lintegral_congr_ae h0]
  simp

/-- Pushforward of a discrete measure is discrete, if points of the target are measurable. -/
instance isDiscreteMeasure_map [MeasurableSingletonClass β] (g : α → β) :
    IsDiscreteMeasure (μ.map g) := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  refine ⟨⟨g '' C, hC.image g, fun c _ ↦ measurableSet_singleton c, ?_⟩⟩
  rw [map_apply_of_aemeasurable (IsDiscreteMeasure.aemeasurable μ g)
    (hC.image g).measurableSet.compl]
  exact measure_mono_null (show g ⁻¹' (g '' C)ᶜ ⊆ Cᶜ from fun a ha h ↦ ha ⟨a, h, rfl⟩) hμ

omit [IsDiscreteMeasure μ] in
/-- The pushforward of *any* measure under an a.e.-measurable map with countable range of
measurable points is discrete: the law of a discrete random variable is a discrete measure. -/
lemma isDiscreteMeasure_map_of_countable_range {g : α → β} (hgae : AEMeasurable g μ)
    (hg : (range g).Countable) (hgm : ∀ b ∈ range g, MeasurableSet ({b} : Set β)) :
    IsDiscreteMeasure (μ.map g) := by
  have hE := measurableSet_of_countable_of_singleton hg hgm
  refine ⟨⟨range g, hg, hgm, ?_⟩⟩
  rw [map_apply_of_aemeasurable hgae hE.compl, preimage_compl, preimage_range, compl_univ,
    measure_empty]

instance : IsDiscreteMeasure (0 : Measure α) := ⟨⟨∅, countable_empty, by simp, by simp⟩⟩

omit [IsDiscreteMeasure μ] in
/-- With measurable points in the target, no measurability of `g` is needed (if `g` is not
a.e.-measurable, `μ.map g` is a junk `dirac`). -/
lemma isDiscreteMeasure_map_of_countable_range' [MeasurableSingletonClass β] {g : α → β}
    (hg : (range g).Countable) : IsDiscreteMeasure (μ.map g) := by
  by_cases hgae : AEMeasurable g μ
  · exact isDiscreteMeasure_map_of_countable_range μ hgae hg fun b _ ↦ measurableSet_singleton b
  by_cases hμ : μ = 0
  · subst hμ
    rw [Measure.map_zero]
    infer_instance
  rw [map_of_not_aemeasurable_of_ne_zero hgae hμ]
  infer_instance

/-- `join` of a mixture of discrete measures is discrete. The atoms of `m` need not be
measurable points of `Measure α`. -/
lemma isDiscreteMeasure_join {m : Measure (Measure α)} {M : Set (Measure α)} (hM : M.Countable)
    (hm : m Mᶜ = 0) (hν : ∀ ν ∈ M, IsDiscreteMeasure ν) : IsDiscreteMeasure m.join := by
  have hex (ν : Measure α) : ∃ D : Set α, ν ∈ M →
      D.Countable ∧ (∀ x ∈ D, MeasurableSet ({x} : Set α)) ∧ ν Dᶜ = 0 := by
    by_cases h : ν ∈ M
    · obtain ⟨D, hD⟩ := (hν ν h).exists_countable
      exact ⟨D, fun _ ↦ hD⟩
    · exact ⟨∅, fun h' ↦ absurd h' h⟩
  choose D hD using hex
  have hpts : ∀ x ∈ ⋃ ν ∈ M, D ν, MeasurableSet ({x} : Set α) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨ν, hνM, hx⟩ := hx
    exact (hD ν hνM).2.1 x hx
  have hcount : (⋃ ν ∈ M, D ν).Countable := hM.biUnion fun ν hνM ↦ (hD ν hνM).1
  have hE := measurableSet_of_countable_of_singleton hcount hpts
  refine ⟨⟨_, hcount, hpts, ?_⟩⟩
  rw [join_apply hE.compl]
  have h0 : (fun ν : Measure α ↦ ν (⋃ ν ∈ M, D ν)ᶜ) =ᵐ[m] 0 :=
    (ae_mem_of_measure_compl_eq_zero hm).mono fun ν hνM ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem (u := D) hνM)) (hD ν hνM).2.2
  rw [lintegral_congr_ae h0]
  simp

end closure

/-! ## Monad laws without measurability -/

section laws

lemma dirac_bind'' (a : α) [IsDiscreteMeasure (dirac a)] (f : α → Measure β) :
    (dirac a).bind f = f a := by
  have hf := IsDiscreteMeasure.aemeasurable (dirac a) f
  have h : f a = hf.mk f a := by
    by_contra hne
    have h0 := ae_iff.1 hf.ae_eq_mk
    rw [dirac_apply_of_mem hne] at h0
    exact one_ne_zero h0
  rw [bind_congr_right hf.ae_eq_mk, dirac_bind hf.measurable_mk, h]

variable (μ : Measure α) [IsDiscreteMeasure μ]

lemma bind_bind'' (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a ↦ (f a).bind g :=
  bind_bind (IsDiscreteMeasure.aemeasurable μ f) (IsDiscreteMeasure.aemeasurable _ g)

lemma bind_dirac_eq_map'' (g : α → β) : μ.bind (fun a ↦ dirac (g a)) = μ.map g := by
  have hg := IsDiscreteMeasure.aemeasurable μ g
  rw [bind_congr_right (g := fun a ↦ dirac (hg.mk g a)) (hg.ae_eq_mk.mono fun a ha ↦ by rw [ha]),
    bind_dirac_eq_map _ hg.measurable_mk]
  exact (map_congr hg.ae_eq_mk).symm

instance isProbabilityMeasure_bind'' [IsProbabilityMeasure μ] (f : α → Measure β)
    [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  isProbabilityMeasure_bind (IsDiscreteMeasure.aemeasurable μ f) (ae_of_all _ inferInstance)

/-- A mixture, followed by an arbitrary map. -/
lemma sum_smul_dirac_bind {ι : Type*} [Countable ι] (w : ι → ℝ≥0∞) (x : ι → α)
    [∀ i, IsDiscreteMeasure (dirac (x i))] (f : α → Measure β) :
    (sum fun i ↦ w i • dirac (x i)).bind f = sum fun i ↦ w i • f (x i) := by
  rw [bind_sum _ _ (IsDiscreteMeasure.aemeasurable _ f)]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [bind_smul _ _ (IsDiscreteMeasure.aemeasurable _ f), dirac_bind'']

lemma join_sum_smul_dirac {ι : Type*} (w : ι → ℝ≥0∞) (ν : ι → Measure α) :
    join (sum fun i ↦ w i • dirac (ν i)) = sum fun i ↦ w i • ν i := by
  simp [join_sum, join_smul, join_dirac]

end laws

/-! ## Generic API: everything follows from the point masses -/

section generic

variable {μ ν : Measure α} [IsDiscreteMeasure μ]

lemma IsDiscreteMeasure.apply_eq_tsum {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a := by
  conv_lhs => rw [← IsDiscreteMeasure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h, dirac_apply' _ hs]

lemma IsDiscreteMeasure.ext_iff [IsDiscreteMeasure ν] : μ = ν ↔ ∀ a, μ {a} = ν {a} := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← IsDiscreteMeasure.sum_smul_dirac μ, ← IsDiscreteMeasure.sum_smul_dirac ν]
  simp_rw [h]

lemma IsDiscreteMeasure.isProbabilityMeasure_iff : IsProbabilityMeasure μ ↔ ∑' a, μ {a} = 1 := by
  rw [MeasureTheory.isProbabilityMeasure_iff, IsDiscreteMeasure.apply_eq_tsum .univ]
  simp

variable [MeasurableSingletonClass α]

lemma IsDiscreteMeasure.lintegral_eq_tsum (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂μ = ∑' a, μ {a} * f a := by
  conv_lhs => rw [← IsDiscreteMeasure.sum_smul_dirac μ]
  simp [lintegral_sum_measure]

lemma IsDiscreteMeasure.integral_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [IsFiniteMeasure μ] (f : α → E) :
    ∫ a, f a ∂μ = ∑' a, μ.real {a} • f a := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
  have : Countable C := hC.to_subtype
  conv_lhs => rw [eq_sum_subtype_of_countable hC hCm hμ]
  rw [integral_sum_dirac (fun _ ↦ measure_ne_top _ _)]
  refine tsum_subtype_eq_of_support_subset (f := fun a ↦ μ.real {a} • f a) fun a ha ↦ ?_
  by_contra hC'
  have h0 : μ {a} = 0 := measure_mono_null (singleton_subset_iff.2 hC') hμ
  exact ha (by simp [measureReal_def, h0])

omit [IsDiscreteMeasure μ] in
/-- With measurable points: the class is "sum of diracs + s-finite" (David Ledvinka's version). -/
lemma isDiscreteMeasure_iff_exists_sum (μ : Measure α) :
    IsDiscreteMeasure μ ↔ (∃ p : α → ℝ≥0∞, μ = sum fun a ↦ p a • dirac a) ∧ SFinite μ := by
  refine ⟨fun _ ↦ ⟨⟨_, (IsDiscreteMeasure.sum_smul_dirac μ).symm⟩, inferInstance⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, _⟩
  have hsing (a : α) : μ {a} = p a := by rw [hp, sum_smul_dirac_singleton]
  have hC : {a | p a ≠ 0}.Countable := by
    have := countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun a : α ↦ ({a} : Set α))
      (fun _ ↦ measurableSet_singleton _) (fun a b hab ↦ disjoint_singleton.2 hab)
    simpa [hsing, pos_iff_ne_zero] using this
  refine ⟨⟨_, hC, fun c _ ↦ measurableSet_singleton c, ?_⟩⟩
  rw [hp, Measure.sum_apply _ hC.measurableSet.compl, tsum_eq_zero_iff]
  intro a
  by_cases h : p a = 0 <;> simp [h, dirac_apply' _ hC.measurableSet.compl]

omit [IsDiscreteMeasure μ] in
lemma withDensity_count_apply (f : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    count.withDensity f s = ∑' a, s.indicator f a := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count]

omit [IsDiscreteMeasure μ] in
/-- Discrete = density w.r.t. the counting measure, with countable support of the density. -/
lemma isDiscreteMeasure_iff_withDensity_count (μ : Measure α) :
    IsDiscreteMeasure μ ↔ ∃ f : α → ℝ≥0∞, (Function.support f).Countable ∧ μ = count.withDensity f := by
  constructor
  · intro _
    obtain ⟨C, hC, -, hμ⟩ := IsDiscreteMeasure.exists_countable (μ := μ)
    refine ⟨fun a ↦ μ {a}, hC.mono fun a ha ↦ ?_, ?_⟩
    · by_contra haC
      exact ha (measure_mono_null (singleton_subset_iff.2 haC) hμ)
    · ext s hs
      rw [withDensity_count_apply _ hs, IsDiscreteMeasure.apply_eq_tsum hs]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨_, hf, fun c _ ↦ measurableSet_singleton c, ?_⟩⟩
    rw [withDensity_count_apply _ hf.measurableSet.compl, tsum_eq_zero_iff]
    intro a
    by_cases ha : a ∈ Function.support f
    · simp [ha]
    · simp [ha, Function.notMem_support.1 ha]

/-- A density w.r.t. `count` alone is not enough: `count` on `ℝ` has density `1`, but it is not
discrete (it is not even s-finite). -/
example : ¬ IsDiscreteMeasure (count : Measure ℝ) := by
  intro h
  have := countable_meas_pos_of_disjoint_iUnion (μ := (count : Measure ℝ))
    (As := fun x : ℝ ↦ ({x} : Set ℝ)) (fun _ ↦ measurableSet_singleton _)
    (fun a b hab ↦ disjoint_singleton.2 hab)
  simp at this
  exact not_countable_univ this

instance (x y : α) (p : unitInterval) : IsDiscreteMeasure (bernoulliMeasure x y p) := by
  rw [bernoulliMeasure_def]
  infer_instance

end generic

/-! ## David Ledvinka's characterization (comment of 2026-11-30, 14:51) -/

/-- A null-measurable singleton of positive mass is measurable. -/
lemma measurableSet_singleton_of_nullMeasurableSet {μ : Measure α} {a : α}
    (h : NullMeasurableSet ({a} : Set α) μ) (ha : μ {a} ≠ 0) : MeasurableSet ({a} : Set α) := by
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  rcases subset_singleton_iff_eq.1 hts with rfl | rfl
  · exact absurd ((measure_congr hae).symm.trans measure_empty) ha
  · exact ht

/-- Our class = sum of diracs + s-finite + null-measurable points. No assumption on `α`. -/
lemma isDiscreteMeasure_iff_sum_sFinite_nullMeasurable (μ : Measure α) :
    IsDiscreteMeasure μ ↔ (∃ p : α → ℝ≥0∞, μ = sum fun a ↦ p a • dirac a) ∧ SFinite μ ∧
      MeasurableSingletonClass (NullMeasurableSpace α μ) := by
  refine ⟨fun _ ↦ ⟨⟨_, (IsDiscreteMeasure.sum_smul_dirac μ).symm⟩, inferInstance,
    ⟨fun a ↦ IsDiscreteMeasure.nullMeasurableSet μ {a}⟩⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, _, hnull⟩
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    measurableSet_singleton_of_nullMeasurableSet (hnm c) (ne_of_gt hc)
  have hCmeas := measurableSet_of_countable_of_singleton hC hCm
  refine ⟨⟨C, hC, hCm, ?_⟩⟩
  have hle (a : α) : p a ≤ μ {a} := by
    calc p a = (p a • dirac a) {a} := by simp [dirac_apply_of_mem (mem_singleton a)]
      _ ≤ (sum fun b ↦ p b • dirac b) {a} := le_iff'.1 (le_sum (fun b ↦ p b • dirac b) a) _
      _ = μ {a} := by rw [hp]
  rw [hp, Measure.sum_apply _ hCmeas.compl, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ C
  · rw [smul_apply, dirac_apply' _ hCmeas.compl, indicator_of_notMem (show a ∉ Cᶜ from fun h ↦ h ha), smul_zero]
  · have h0 : μ {a} = 0 := by simpa [C, pos_iff_ne_zero] using ha
    have : p a = 0 := le_antisymm ((hle a).trans h0.le) zero_le
    simp [this]

/-! ## David Ledvinka's indexed form gets the class automatically -/

/-- `discreteMeasure p x` in David's sense, for a countable index type. -/
example {ι : Type*} [Countable ι] [MeasurableSingletonClass α] (p : ι → ℝ≥0∞) (x : ι → α) :
    IsDiscreteMeasure (sum fun i ↦ p i • dirac (x i)) := inferInstance

/-- E.g. an empirical measure of `n` real points (eigenvalues, with multiplicity). -/
example (n : ℕ) (x : Fin n → ℝ) :
    IsDiscreteMeasure (sum fun i ↦ (n : ℝ≥0∞)⁻¹ • dirac (x i)) := inferInstance

/-- No σ-algebra on the index type? Pull back the one of `α` along `x`. Then `x` is measurable
and the pushforward is discrete, also for non-injective `x` (multiplicities), although points of
`ι` need not be measurable in the pulled-back σ-algebra. -/
example {ι : Type*} [MeasurableSingletonClass α] (p : ι → ℝ≥0∞) (x : ι → α)
    (hp : (Function.support p).Countable) :
    letI : MeasurableSpace ι := MeasurableSpace.comap x inferInstance
    IsDiscreteMeasure ((sum fun i ↦ p i • dirac i).map x) := by
  let : MeasurableSpace ι := MeasurableSpace.comap x inferInstance
  have hx : Measurable x := comap_measurable x
  have hS := hp.image x
  refine ⟨⟨x '' Function.support p, hS, fun c _ ↦ measurableSet_singleton c, ?_⟩⟩
  rw [map_apply hx hS.measurableSet.compl, Measure.sum_apply _ (hx hS.measurableSet.compl),
    tsum_eq_zero_iff]
  intro i
  by_cases hi : p i = 0
  · simp [hi]
  · have : i ∉ x ⁻¹' (x '' Function.support p)ᶜ := fun h ↦ h ⟨i, hi, rfl⟩
    rw [smul_apply, dirac_apply' _ (hx hS.measurableSet.compl), indicator_of_notMem this,
      smul_zero]

/-! ## `ℝ` and `Measure ℝ` -/

section real

/-- Finite measures are measurable points of `Measure ℝ` (unlike, e.g., the counting measure). -/
lemma measurableSet_singleton_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MeasurableSet ({μ} : Set (Measure ℝ)) := by
  have h : ({μ} : Set (Measure ℝ)) =
      (fun ν : Measure ℝ ↦ ν univ) ⁻¹' {μ univ} ∩
        ⋂ q : ℚ, (fun ν : Measure ℝ ↦ ν (Iio (q : ℝ))) ⁻¹' {μ (Iio (q : ℝ))} := by
    ext ν
    simp only [mem_singleton_iff, mem_inter_iff, mem_preimage, mem_iInter]
    refine ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨huniv, hq⟩ ↦ ?_⟩
    refine (ext_of_generate_finite _
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat) Real.isPiSystem_Iio_rat
      (μ := μ) (fun s hs ↦ ?_) huniv.symm).symm
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨q, rfl⟩ := hs
    exact (hq q).symm
  rw [h]
  exact (measurable_coe .univ (measurableSet_singleton _)).inter
    (.iInter fun q ↦ measurable_coe measurableSet_Iio (measurableSet_singleton _))

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsDiscreteMeasure (dirac μ) :=
  isDiscreteMeasure_dirac_iff.2 (measurableSet_singleton_of_isFiniteMeasure μ)

-- Distributions on `ℕ` are covered by the countable instance; `Po(ℝ, r)` by `map`.
example (r : ℝ≥0) : IsDiscreteMeasure Po(ℝ, r) := inferInstance

example (r : ℝ≥0) (s : Set ℝ) : NullMeasurableSet s Po(ℝ, r) :=
  IsDiscreteMeasure.nullMeasurableSet _ s

example (r : ℝ≥0) (f g : ℝ → Measure ℝ) [∀ x, IsDiscreteMeasure (f x)] :
    (Po(ℝ, r).bind f).bind g = Po(ℝ, r).bind fun x ↦ (f x).bind g :=
  bind_bind'' _ f g

example (r : ℝ≥0) (p : unitInterval) (u v : ℝ → ℝ) :
    IsDiscreteMeasure (Po(ℝ, r).bind fun n ↦ bernoulliMeasure (u n) (v n) p) := inferInstance

/-- A discrete measure on `Measure ℝ`: a fair mixture of two Gaussians; then an arbitrary map. -/
example (F : Measure ℝ → Measure ℝ) :
    (sum fun b : Bool ↦ (2⁻¹ : ℝ≥0∞) • dirac (gaussianReal (if b then 1 else -1) 1)).bind F =
      sum fun b : Bool ↦ (2⁻¹ : ℝ≥0∞) • F (gaussianReal (if b then 1 else -1) 1) :=
  sum_smul_dirac_bind _ _ F

/-- `join` of a mixture of discrete measures on `ℝ` is discrete. -/
example (r s : ℝ≥0) :
    IsDiscreteMeasure (join (sum fun b : Bool ↦ (2⁻¹ : ℝ≥0∞) • dirac (if b then Po(ℝ, r) else Po(ℝ, s)))) := by
  rw [join_sum_smul_dirac]
  have : ∀ b : Bool, IsDiscreteMeasure (if b then Po(ℝ, r) else Po(ℝ, s)) := by
    intro b; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  infer_instance

/-- Rounding a Gaussian gives a discrete measure on `ℝ`. -/
example : IsDiscreteMeasure ((gaussianReal 0 1).map fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
  isDiscreteMeasure_map_of_countable_range' _ ((countable_range (fun n : ℤ ↦ (n : ℝ))).mono
    (by rintro _ ⟨x, rfl⟩; exact ⟨⌊x⌋, rfl⟩))

/-- The law of any random variable with countably many values is discrete, whatever `P` is. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (hX : (range X).Countable) :
    IsDiscreteMeasure (P.map X) :=
  isDiscreteMeasure_map_of_countable_range' P hX

/-- Simple functions have finite range. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : SimpleFunc Ω ℝ) :
    IsDiscreteMeasure (P.map X) :=
  isDiscreteMeasure_map_of_countable_range' P X.finite_range.countable

end real

end MeasureTheory.Measure
