/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# Discrete measures without a definition

Companion of `Journal/Notes/RandDo.lean`, testing Yaël Dillies' suggestion (PR #34138) to have
**no** `def discreteMeasure`. A discrete measure with weights `w : α → ℝ≥0∞` is just the term

  `Measure.sum fun a ↦ w a • dirac a`,

as Mathlib already does for `poissonMeasure` and `geometricMeasure`. All lemmas below are stated
about this pattern; they apply to a concrete distribution after unfolding its definition.

The `do_rand` notation, the monad laws and the `apply` section are copied verbatim from
`RandDo.lean` (the rest of `RandDo.lean` does not use `discreteMeasure`).

## Contents

* `sum_smul_dirac_apply`, `sum_smul_dirac_univ`, `isProbabilityMeasure_sum_smul_dirac_iff`,
  `map_sum_smul_dirac`, `sum_smul_dirac_bind`, `finset_sum_smul_dirac_eq_sum`,
  `sum_smul_dirac_inj`, `lintegral_sum_smul_dirac`, `IsDiscreteMeasure`.
* How to construct a discrete measure from a weight function (section `construction`).
* Mathlib's distributions in this language (section `bridges`).
* Where the missing name hurts (section `pitfalls`).
-/
section DoRandNotation

open Lean Lean.Parser Lean.Meta Lean.Elab Lean.Elab.Do Lean.Elab.Term

set_option backward.do.legacy false

/-- The `DoOps` for `do_rand`: `pure := Measure.dirac`, `bind := Measure.bind`. -/
meta def MeasureTheory.Measure.randOps : DoOps := { DoOps.default with
  mkPureApp _ e := do
    let eStx ← Term.exprToSyntax e
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.dirac $eStx)) none
  mkBindApp _ _ e k := do
    let eStx ← Term.exprToSyntax e
    let kStx ← Term.exprToSyntax k
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.bind $eStx $kStx)) none
  isPureApp? e :=
    if e.isAppOfArity ``MeasureTheory.Measure.dirac 3 then some e.appArg! else none
  splitMonadApp? type := do
    let type ← whnfR type.consumeMData
    unless type.isAppOfArity ``MeasureTheory.Measure 2 do return none
    let resultType := type.getAppArgs[0]!
    let u ← getDecLevel resultType
    return some ({ m := type.getAppFn, u := u.normalize, v := u.normalize }, resultType)
  mkMonadApp α := do
    let m ← Term.exprToSyntax (← read).monadInfo.m
    Term.elabTermEnsuringType (← `($m $(← Term.exprToSyntax α))) none }

/-- `do_rand` is `do`-notation for `Measure`, with `return = dirac` and `← = Measure.bind`. -/
syntax (name := doRand) "do_rand " doSeq : term

@[term_elab doRand] meta def elabDoRand : Term.TermElab := fun stx et? => do
  let `(do_rand $doSeq) := stx | throwUnsupportedSyntax
  elabDoWith MeasureTheory.Measure.randOps doSeq et?

end DoRandNotation

namespace DiscreteFallback

/-- Fallback: a type without any `MeasurableSpace` instance gets the discrete σ-algebra `⊤`
(and then `DiscreteMeasurableSpace` from Mathlib). Types with an instance (`ℝ`, `α → ℕ`, ...)
keep theirs. Activate with `open scoped DiscreteFallback`. -/
scoped instance (priority := 10) instMeasurableSpace {α : Type*} : MeasurableSpace α := ⊤

end DiscreteFallback

open scoped DiscreteFallback

open MeasureTheory ProbabilityTheory Measure Function unitInterval
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-! ## Monad laws on discrete spaces -/

section laws

variable [DiscreteMeasurableSpace α]

@[simp]
lemma dirac_bind' (a : α) (f : α → Measure β) : (dirac a).bind f = f a :=
  dirac_bind .of_discrete a

lemma bind_bind' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → Measure β) (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g :=
  bind_bind .of_discrete .of_discrete

lemma bind_dirac' (μ : Measure α) (f : α → β) : μ.bind (fun a => dirac (f a)) = μ.map f :=
  bind_dirac_eq_map μ .of_discrete

lemma map_eq_bind (μ : Measure α) (f : α → β) : μ.map f = μ.bind (fun a => dirac (f a)) :=
  (bind_dirac' μ f).symm

lemma map_bind' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → Measure β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g :=
  map_bind .of_discrete .of_discrete

lemma bind_map' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → β) (g : β → Measure γ) :
    (μ.map f).bind g = μ.bind fun a => g (f a) :=
  bind_map .of_discrete .of_discrete

@[simp]
lemma map_dirac'' (a : α) (f : α → β) : (dirac a).map f = dirac (f a) :=
  map_dirac' .of_discrete a

omit [DiscreteMeasurableSpace α] in
/-- An experiment of mass `1` whose result is thrown away changes nothing. -/
@[simp]
lemma bind_const' (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) :
    μ.bind (fun _ => ν) = ν := by
  simp [bind_const]

instance isProbabilityMeasure_bind' (μ : Measure α) [IsProbabilityMeasure μ] (f : α → Measure β)
    [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  isProbabilityMeasure_bind .of_discrete (ae_of_all _ inferInstance)

end laws

lemma bind_congr_fun {μ : Measure α} {f g : α → Measure β} (h : ∀ a, f a = g a) :
    μ.bind f = μ.bind g :=
  congrArg _ (funext h)

/-- Normal form for `do_rand`-blocks: re-associate binds, eliminate `dirac`s. -/
macro "rand_norm" : tactic =>
  `(tactic| simp only [bind_bind', dirac_bind', bind_dirac, map_eq_bind])

section apply

variable [Countable α] [MeasurableSingletonClass α]

/-- The fundamental formula: evaluating a `bind` at a point is a countable sum. -/
lemma bind_apply_singleton [MeasurableSingletonClass β] (μ : Measure α) (f : α → Measure β) (b : β) :
    μ.bind f {b} = ∑' a, μ {a} * f a {b} := by
  rw [bind_apply (measurableSet_singleton b) .of_discrete, lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _

lemma bind_apply_eq_tsum (μ : Measure α) (f : α → Measure β) {s : Set β}
    (hs : MeasurableSet s) : μ.bind f s = ∑' a, μ {a} * f a s := by
  rw [bind_apply hs .of_discrete, lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _

variable [Countable β] [MeasurableSingletonClass β]

/-- Two independent draws can be swapped. -/
lemma bind_comm' [MeasurableSingletonClass γ] [Countable γ] (μ : Measure α) (ν : Measure β)
    (f : α → β → Measure γ) :
    (μ.bind fun a => ν.bind (f a)) = ν.bind fun b => μ.bind fun a => f a b := by
  rw [ext_iff_singleton]
  intro c
  simp_rw [bind_apply_singleton, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

end apply

/-! ## Discrete measures, without a definition -/

section sumDirac

lemma sum_smul_dirac_apply (w : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    (sum fun a => w a • dirac a) s = ∑' a, s.indicator w a := by
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun a => ?_
  simp only [smul_apply, dirac_apply' _ hs, smul_eq_mul]
  by_cases h : a ∈ s <;> simp [h]

lemma sum_smul_dirac_univ (w : α → ℝ≥0∞) :
    (sum fun a => w a • dirac a) Set.univ = ∑' a, w a := by
  simp [sum_smul_dirac_apply _ .univ]

lemma isProbabilityMeasure_sum_smul_dirac_iff (w : α → ℝ≥0∞) :
    IsProbabilityMeasure (sum fun a => w a • dirac a) ↔ ∑' a, w a = 1 := by
  rw [isProbabilityMeasure_iff, sum_smul_dirac_univ]

/-- The general form `sum fun i ↦ w i • dirac (x i)` is a pushforward. -/
lemma map_sum_smul_dirac {ι : Type*} [MeasurableSpace ι] (w : ι → ℝ≥0∞) {x : ι → α}
    (hx : Measurable x) :
    (sum fun i => w i • dirac i).map x = sum fun i => w i • dirac (x i) := by
  rw [map_sum hx.aemeasurable]
  refine congrArg _ (funext fun i => ?_)
  rw [Measure.map_smul _ hx.aemeasurable, map_dirac' hx]

lemma sum_smul_dirac_bind [DiscreteMeasurableSpace α] (w : α → ℝ≥0∞) (f : α → Measure β) :
    (sum fun a => w a • dirac a).bind f = sum fun a => w a • f a := by
  rw [bind_sum _ _ .of_discrete]
  refine congrArg _ (funext fun a => ?_)
  rw [bind_smul _ _ .of_discrete, dirac_bind']

/-- A `Finset`-sum of diracs is a (countable) sum of diracs. -/
lemma finset_sum_smul_dirac_eq_sum (s : Finset α) (w : α → ℝ≥0∞) :
    ∑ a ∈ s, w a • dirac a = sum fun a => (s : Set α).indicator w a • dirac a := by
  classical
  ext t ht
  rw [sum_smul_dirac_apply _ ht, FunLike.coe_sum, Finset.sum_apply, Set.indicator_indicator,
    tsum_eq_sum (s := s) (fun b hb => by simp [hb])]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : a ∈ t <;> simp [dirac_apply' _ ht, h, ha]

variable [MeasurableSingletonClass α]

-- `sum_smul_dirac_singleton` is already in Mathlib.

lemma sum_smul_dirac_inj {w v : α → ℝ≥0∞} :
    (sum fun a => w a • dirac a) = (sum fun a => v a • dirac a) ↔ w = v := by
  refine ⟨fun h => funext fun a => ?_, fun h => h ▸ rfl⟩
  have : (sum fun a => w a • dirac a) {a} = (sum fun a => v a • dirac a) {a} := by rw [h]
  rwa [sum_smul_dirac_singleton, sum_smul_dirac_singleton] at this

-- `sum_smul_dirac` (`sum fun a ↦ μ {a} • dirac a = μ` on countable spaces) is in Mathlib.

lemma lintegral_sum_smul_dirac (w : α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(sum fun a => w a • dirac a) = ∑' a, w a * f a := by
  simp [lintegral_sum_measure]

class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_sum : ∃ w : α → ℝ≥0∞, μ = sum fun a => w a • dirac a

lemma IsDiscreteMeasure.eq {μ : Measure α} [IsDiscreteMeasure μ] :
    (sum fun a => μ {a} • dirac a) = μ := by
  obtain ⟨w, rfl⟩ := IsDiscreteMeasure.exists_eq_sum (μ := μ)
  simp only [sum_smul_dirac_singleton]

instance (w : α → ℝ≥0∞) : IsDiscreteMeasure (sum fun a => w a • dirac a) := ⟨⟨w, rfl⟩⟩

instance [Countable α] (μ : Measure α) : IsDiscreteMeasure μ := ⟨⟨_, (sum_smul_dirac μ).symm⟩⟩

end sumDirac

/-! ## How to construct a discrete measure from weights

There is nothing to call: one writes the term. -/

section construction

/-- The measure on `ℕ` with weights `2⁻¹ ^ (n + 1)`. -/
noncomputable def halfGeom : Measure ℕ := sum fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • dirac n

-- The API applies after unfolding.
example (n : ℕ) : halfGeom {n} = 2⁻¹ ^ (n + 1) := by
  rw [halfGeom, sum_smul_dirac_singleton]

example : IsProbabilityMeasure halfGeom := by
  rw [halfGeom, isProbabilityMeasure_sum_smul_dirac_iff, ENNReal.tsum_geometric_add_one]
  norm_num [ENNReal.inv_mul_cancel]

-- An anonymous one, inline in a `do_rand` block.
noncomputable example : Measure ℕ := do_rand
  let n ← sum fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • dirac n
  return n + 1

end construction

/-! ## Mathlib's distributions in this language -/

section bridges

example (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n} = ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) := by
  rw [poissonMeasure, sum_smul_dirac_singleton]

example {p : I} (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n} = ENNReal.ofReal ((1 - p) ^ n * p) := by
  rw [geometricMeasure_eq hp, sum_smul_dirac_singleton]

lemma uniformOfFinset_eq_sum (s : Finset α) :
    uniformOfFinset s =
      sum fun a => (s : Set α).indicator (fun _ => (s.card : ℝ≥0∞)⁻¹) a • dirac a :=
  finset_sum_smul_dirac_eq_sum s _

end bridges

/-! ## Where the missing name hurts -/

section pitfalls

/-! `simp` does not prove the point mass of `sum fun b ↦ w b • dirac b`, not even on `ℕ` and not
even when given `sum_smul_dirac_singleton`: `Measure.sum_apply` fires first and leaves
`∑' b, w b * {a}.indicator 1 b`. One has to `rw` first or remove `Measure.sum_apply`.
With `def discreteMeasure`, `discreteMeasure_apply_singleton` is `@[simp]`, and `simp` never sees
the `sum`. -/

set_option linter.unusedSimpArgs false in
example (w : ℕ → ℝ≥0∞) (a : ℕ) : (sum fun b => w b • dirac b) {a} = w a := by
  fail_if_success (simp [sum_smul_dirac_singleton]; done)
  rw [sum_smul_dirac_singleton]

set_option linter.unusedSimpArgs false in
example [MeasurableSingletonClass α] (w : α → ℝ≥0∞) (a : α) :
    (sum fun b => w b • dirac b) {a} = w a := by
  fail_if_success (simp [sum_smul_dirac_singleton]; done)
  simp [-Measure.sum_apply, sum_smul_dirac_singleton]

end pitfalls

end MeasureTheory.Measure
