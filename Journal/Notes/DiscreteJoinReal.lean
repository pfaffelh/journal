/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# Discrete mixtures of measures on `ℝ`, and `join`

`join m = m.bind id`, so `join` itself needs no measurability. It is needed as soon as one
continues after `join`: `(join m).bind g = m.bind (fun ν ↦ ν.bind g)` requires
`fun ν ↦ ν.bind g` to be `m`-a.e.-measurable on `Measure ℝ`.

`Measure ℝ` with the Giry σ-algebra has no `MeasurableSingletonClass` (the counting measure is not
a measurable point). But every *finite* measure is a measurable point
(`measurableSet_singleton_of_isFiniteMeasure`). It therefore suffices that the support of `m` is a
countable set of finite measures: then every function on `Measure ℝ` is `m`-a.e.-measurable
(`aemeasurable_of_countable'`). The global `MeasurableSingletonClass` from
`IsDiscreteMeasureCountable.lean` is replaced by "measurable points on the support".
-/

open MeasureTheory Measure Set
open scoped ENNReal

/-! ## Finite measures are measurable points of `Measure ℝ` -/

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

/-! ## Measurable points on the support suffice -/

section general

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {C : Set α}

lemma measurableSet_of_countable_of_singleton (hC : C.Countable)
    (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) : MeasurableSet C := by
  rw [← biUnion_of_singleton C]
  exact .biUnion hC hCm

/-- Every function is a.e.-measurable for a measure living on a countable set of measurable
points. No `MeasurableSingletonClass` on the whole space is needed. -/
lemma aemeasurable_of_countable' (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α))
    (hμ : μ Cᶜ = 0) (f : α → β) : AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  have : MeasurableSingletonClass C := ⟨fun c ↦ by
    have := (hCm c c.2).preimage (measurable_subtype_coe (p := (· ∈ C)))
    convert this using 1
    ext x
    simp [Subtype.ext_iff]⟩
  have hae : ∀ᵐ a ∂μ, a ∈ C := (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ h ↦ not_not.1 h
  rw [← restrict_eq_self_of_ae_mem hae]
  exact aemeasurable_restrict_of_measurable_subtype
    (measurableSet_of_countable_of_singleton hC hCm) .of_discrete

/-- `dirac_bind` for a measurable point, without measurability of `f`. -/
lemma dirac_bind_of_measurableSet_singleton {a : α} (ha : MeasurableSet ({a} : Set α))
    (f : α → Measure β) : (dirac a).bind f = f a := by
  have hf : AEMeasurable f (dirac a) :=
    aemeasurable_of_countable' (countable_singleton a) (by simpa using ha)
      (by rw [dirac_apply' _ ha.compl]; simp) f
  have h : f a = hf.mk f a := by
    by_contra hne
    have h0 := ae_iff.1 hf.ae_eq_mk
    rw [dirac_apply_of_mem hne] at h0
    exact one_ne_zero h0
  rw [bind_congr_right hf.ae_eq_mk, dirac_bind hf.measurable_mk, h]

end general

/-! ## Discrete mixtures of finite measures on `ℝ` -/

section mixture

variable {ι : Type*} (w : ι → ℝ≥0∞) (ν : ι → Measure ℝ)

/-- `join` of the mixture is the mixture of the measures; no assumption at all. -/
lemma join_mixture : join (sum fun i ↦ w i • dirac (ν i)) = sum fun i ↦ w i • ν i := by
  simp [join_sum, join_smul, join_dirac]

/-- Continuing after `join`: only `g` on `ℝ` needs measurability, the step on `Measure ℝ` is free
(`id` is measurable). -/
lemma join_mixture_bind (g : ℝ → Measure ℝ)
    (hg : AEMeasurable g (join (sum fun i ↦ w i • dirac (ν i)))) :
    (join (sum fun i ↦ w i • dirac (ν i))).bind g =
      (sum fun i ↦ w i • dirac (ν i)).bind fun ρ ↦ ρ.bind g := by
  rw [join_eq_bind, bind_bind aemeasurable_id (by simpa [join_eq_bind] using hg)]
  rfl

variable [Countable ι] [∀ i, IsFiniteMeasure (ν i)]

/-- The mixing measure `∑ wᵢ δ_{νᵢ}` on `Measure ℝ` lives on `range ν`. -/
lemma mixture_compl_range :
    (sum fun i ↦ w i • dirac (ν i)) (range ν)ᶜ = 0 := by
  have hm : MeasurableSet (range ν) := measurableSet_of_countable_of_singleton (countable_range ν)
    (by rintro _ ⟨i, rfl⟩; exact measurableSet_singleton_of_isFiniteMeasure (ν i))
  rw [Measure.sum_apply _ hm.compl]
  simp [dirac_apply' _ hm.compl]

/-- Every function `Measure ℝ → β` is a.e.-measurable for the mixing measure. -/
lemma aemeasurable_mixture {β : Type*} [MeasurableSpace β] (F : Measure ℝ → β) :
    AEMeasurable F (sum fun i ↦ w i • dirac (ν i)) :=
  aemeasurable_of_countable' (countable_range ν)
    (by rintro _ ⟨i, rfl⟩; exact measurableSet_singleton_of_isFiniteMeasure (ν i))
    (mixture_compl_range w ν) F

/-- `bind` on the mixing measure with an arbitrary (non-measurable) map `F`. -/
lemma mixture_bind (F : Measure ℝ → Measure ℝ) :
    (sum fun i ↦ w i • dirac (ν i)).bind F = sum fun i ↦ w i • F (ν i) := by
  rw [bind_sum _ _ (aemeasurable_mixture w ν F)]
  refine congrArg _ (funext fun i ↦ ?_)
  have hi := measurableSet_singleton_of_isFiniteMeasure (ν i)
  rw [bind_smul _ _ (aemeasurable_of_countable' (countable_singleton _) (by simpa using hi)
    (by rw [dirac_apply' _ hi.compl]; simp) F), dirac_bind_of_measurableSet_singleton hi]

/-- A concrete case: a fair mixture of two Gaussians, followed by an arbitrary map on the
level of measures. -/
example (F : Measure ℝ → Measure ℝ) :
    (sum fun b : Bool ↦ (2⁻¹ : ℝ≥0∞) • dirac (ProbabilityTheory.gaussianReal (if b then 1 else -1) 1)).bind F =
      sum fun b : Bool ↦ (2⁻¹ : ℝ≥0∞) • F (ProbabilityTheory.gaussianReal (if b then 1 else -1) 1) :=
  mixture_bind _ _ F

end mixture

/-! ## Inheritance under `join`

If `m` lives on a countable set `C` of measures, and each `ν ∈ C` lives on a countable set `D ν`
of measurable points, then `join m` lives on the countable set `⋃ ν ∈ C, D ν` of measurable points.
Note: the atoms of `m` need *not* be measurable points of `Measure α` for this. -/

section join

variable {α : Type*} [MeasurableSpace α] {m : Measure (Measure α)} {C : Set (Measure α)}
  {D : Measure α → Set α}

lemma join_compl_biUnion_eq_zero (hC : C.Countable) (hm : m Cᶜ = 0)
    (hD : ∀ ν ∈ C, (D ν).Countable) (hDm : ∀ ν ∈ C, ∀ x ∈ D ν, MeasurableSet ({x} : Set α))
    (hν : ∀ ν ∈ C, ν (D ν)ᶜ = 0) :
    join m (⋃ ν ∈ C, D ν)ᶜ = 0 := by
  have hE : MeasurableSet (⋃ ν ∈ C, D ν) :=
    measurableSet_of_countable_of_singleton (hC.biUnion hD) (by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨ν, hνC, hx⟩ := hx
      exact hDm ν hνC x hx)
  rw [join_apply hE.compl]
  have hae : ∀ᵐ ν ∂m, ν ∈ C := (measure_eq_zero_iff_ae_notMem.1 hm).mono fun _ h ↦ not_not.1 h
  have h0 : (fun ν : Measure α ↦ ν (⋃ ν ∈ C, D ν)ᶜ) =ᵐ[m] 0 :=
    hae.mono fun ν hν' ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem (u := D) hν')) (hν ν hν')
  rw [lintegral_congr_ae h0]
  simp

end join
