/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# Discrete measures, unbundled

Prototype for PR #34138 after the discussion of 2026-11-30 (David Ledvinka, Yaël Dillies:
"unbundled would be better, at least initially").

```
def discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α := sum fun i ↦ p i • dirac (x i)
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id
```

The bundled condition "`μ` lives on countably many measurable points" (formerly a class, see
`IsDiscreteMeasureCountable.lean`) is no longer a class. It is equivalent to the three unbundled
instances

```
[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]
```

(`isDiscreteMeasure_sFinite_nullMeasurable_iff`), and the last one is inferred from
`[MeasurableSingletonClass α]`. It serves as the hub for proofs: closure under `bind` is proved by
showing the countable condition, and then all three instances follow.

## Main results

* API of `discreteMeasure` without any condition on `α`: `discreteMeasure_single`,
  `discreteMeasure_tsum`, `sum_discreteMeasure`, `map_discreteMeasure` (for a.e.-measurable `g`),
  `discreteMeasure_bind` (for a.e.-measurable `f`), `join_discreteMeasure` (no condition).
* `IsDiscreteMeasure` is closed under `dirac`, `0`, `•`, `+`, `sum` over *any* index type, `map`
  along *any* function, `bind` along a.e.-measurable kernels, and `join` of mixtures.
* Joint law (composition-product): `discreteMeasure_compProd`,
  `discreteMeasure_compProd_discreteMeasure`, `compProd_eq_bind_prodMk`, and the kernel-free
  version `μ.bind fun a ↦ (f a).map (Prod.mk a)` with marginals `μ.bind f` and `μ`.
* With `[MeasurableSingletonClass α]` only: `lintegral_eq_tsum`, `integral_eq_tsum`, `ext_iff`.
* With the three instances: all sets are null-measurable, all functions a.e.-measurable, the monad
  laws hold for arbitrary, not necessarily measurable, functions and kernels.
-/

/-!
## Plan for the Mathlib PRs (status 2026-12-05, evening)

Mathlib names differ from the names in this file in places; the table below gives the mapping.
Each declaration below carries a `-- PR n` marker.

### #46444 (David Ledvinka, not ours): generalize Dirac lemmas

Under review (Etienne Marion). Contains, among others, `dirac_apply₀` (`NullMeasurableSet s
(dirac a)`), `Measure.map_dirac₀` (here `map_dirac_of_aemeasurable`), `map_dirac` without
`[MeasurableSingletonClass β]`, `ae_dirac_eq' (ha : MeasurableSet {a})`, `aemeasurable_dirac'`,
`nullMeasurableSet_dirac'`, `mem_ae_dirac_iff₀`, `restrict_dirac₀`, the Bernoulli/Binomial
clean-up. Naming convention there (Etienne): `₀` for `NullMeasurableSet`/`AEMeasurable`, `'`/`''`
when `MeasurableSingletonClass` is replaced by an explicit `MeasurableSet {a}`.
Note: `NullMeasurableSet {a} (dirac a) ↔ MeasurableSet {a}`.

### PR 0 = #46965, branch `pfaffelh_dirac`, pushed

Depends on #46444 (merged into the branch). After David's review, our duplicates of #46444
(`map_dirac₀`, `map_dirac`, Bernoulli/Binomial) and `pure_le_ae_dirac` were removed.
* `GiryMonad.lean`: `dirac_bind₀` (here `dirac_bind_of_aemeasurable`); `dirac_bind` via it.
* `Kernel/Composition/MeasureCompProd.lean`: `dirac_compProd` without
  `[MeasurableSingletonClass α]`, `dirac_compProd_apply₀` (null measurable `s`),
  `dirac_compProd_apply` without `MeasurableSet s`; `dirac_unit_compProd` is a special case.
* `Kernel/Composition/MeasureComp.lean`: `compProd_eq_bind_prodMk`.
* `Integral/Lebesgue/Countable.lean`: `lintegral_dirac₀ (hf : AEMeasurable f (dirac a))` (needed
  in PR 1, David's review).

### PR 1 = new #34138, branch `pfaffelh_MF0`, file `Mathlib/MeasureTheory/Measure/DiscreteMeasure.lean`

Local commits, not yet pushed (Peter reviews first). Depends on #46444 and PR 0 (no `map`/`bind`).
PR description (title/body for #34138): `Journal/Notes/PR34138Body.md`. Pushed 2026-12-06 (25b177d).
Later changes to `DiscreteMeasure.lean` go into PR 2 (Peter's decision), so PR 1 stays as reviewed.
* From this file: `discreteMeasure`, `discreteMeasure_apply`, `discreteMeasure_id_apply_singleton`,
  `discreteMeasure_zero`, `dirac_eq_discreteMeasure`, `discreteMeasure_smul`,
  `discreteMeasure_add`, `discreteMeasure_tsum`, `sum_discreteMeasure`, `discreteMeasure_eq_id`,
  `join_discreteMeasure`, `lintegral_discreteMeasure`; class `IsDiscreteMeasure` (namespace
  `MeasureTheory`, not `MeasureTheory.Measure`), `IsDiscreteMeasure.exists_eq`; instances, now
  named: `isDiscreteMeasure_discreteMeasure`, `_dirac`, `_zero`, `_smul`, `_smul_nnreal`, `_sum`,
  `_add`, `_of_countable` (for `[Countable α] [MeasurableSingletonClass α]`), `_join`;
  `IsDiscreteMeasure.eq_discreteMeasure`, `.ext_iff`, `.apply_eq_tsum`, `.lintegral_eq_tsum`,
  `.isProbabilityMeasure_iff`.
* Weakened assumptions: everything that needed `[MeasurableSingletonClass α]` in this file now
  only needs `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite`), with
  `μ = discreteMeasure p x` resp. the discrete measure in question: `discreteMeasure_id_apply_singleton`,
  `lintegral_discreteMeasure`, `discreteMeasure_id_apply_finset`, `_fintype`, and all of
  `IsDiscreteMeasure.eq_discreteMeasure`, `.ext_iff` (for `μ` and `ν`), `.apply_eq_tsum`,
  `.lintegral_eq_tsum`, `.isProbabilityMeasure_iff`. Key fact: if `{a}` is null measurable for
  `discreteMeasure w id`, then its mass is `w a`. `MeasurableSingletonClass α` remains only for
  `discreteMeasure_id_injective`/`_inj` (counterexample: trivial σ-algebra) and the instance
  `isDiscreteMeasure_of_countable`.
* Linearity in the weights is stated in the splitting direction, named after the left-hand side
  (like `map_add`): `discreteMeasure_smul : discreteMeasure (c • p) x = c • discreteMeasure p x`,
  `discreteMeasure_add`, `discreteMeasure_tsum`. `sum_discreteMeasure` (combining a sum with
  different points `x j` into one discrete measure on `ι' × ι`) keeps the combining direction.
* New (not in this file): additivity for arbitrary disjoint unions `discreteMeasure_iUnion`,
  `discreteMeasure_univ_eq_tsum`, `IsDiscreteMeasure.measure_iUnion`; all results of the old
  version of #34138, stated for `discreteMeasure w id`: `discreteMeasure_apply_eq_tsum_indicator`,
  `discreteMeasure_apply_univ`, `discreteMeasure_id_apply`, `_apply_eq_tsum_subtype`,
  `_apply_eq_zero_iff`, `_apply_inter`, `_apply_eq_of_inter_eq`, `_mono`,
  `restrict_discreteMeasure_id`, `discreteMeasure_id_apply_finset`, `_apply_fintype`,
  `_injective`, `_inj`; for the weakening: `dirac_absolutelyContinuous_discreteMeasure`,
  `NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero` (moved from PR 2, formerly
  `measurableSet_singleton_of_nullMeasurableSet`; general, so it goes to
  `Mathlib/MeasureTheory/Measure/NullMeasurable.lean` after `exists_measurable_subset_ae_eq`),
  `measurableSet_singleton_of_discreteMeasure`, `discreteMeasure_id_apply₀`,
  `IsDiscreteMeasure.apply_eq_tsum₀`.
* Dropped: `discreteMeasure_single`; the `count` example is only a remark in the docstring;
  the auxiliary lemmas `indicator.mul_indicator_eq`, `Set.PairwiseDisjoint.singleton_subtype'`,
  `Set.PairwiseDisjoint.fiber_subtype` of the old version.

### PR 2, branch `pfaffelh_MF1`, file `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Bind.lean`

Draft PR #47029 (opened 2026-12-06). PR description: `Journal/Notes/PR2Body.md`. Depends on PR 1 (and through it on PR 0 and #46444; uses
`Measure.map_dirac₀` from #46444 and `dirac_bind₀` from PR 0).
* `map`/`bind`: `aemeasurable_dirac_of_discreteMeasure`, `map_discreteMeasure`,
  `discreteMeasure_eq_map`, `discreteMeasure_bind`, instance `isDiscreteMeasure_map`, lemma
  `isDiscreteMeasure_bind`.
* In `DiscreteMeasure.lean` (section `Countable` and section `SFinite`, they do not use
  `map`/`bind`; the file then imports `WithDensity` instead of `GiryMonad`, for `SFinite (c • μ)`):
  countable criterion `measurableSet_of_countable_of_singleton`, `aemeasurable_of_countable`,
  `nullMeasurableSet_of_countable`, `eq_discreteMeasure_of_countable`,
  `isDiscreteMeasure_of_measure_compl_eq_zero` (here `isDiscreteMeasure_of_countable`),
  `sFinite_of_countable`, `measurableSingletonClass_nullMeasurableSpace_of_countable`;
  `IsDiscreteMeasure.exists_countable`, `.nullMeasurableSet`, `.aemeasurable`,
  `isDiscreteMeasure_sFinite_nullMeasurable_iff`; `ae_mem_of_measure_compl_eq_zero` dropped
  (it is `mem_ae_iff.2`). Also new there: `smul_dirac_le_discreteMeasure`,
  `le_discreteMeasure_apply_singleton`.
* Inheritance: `IsDiscreteMeasure.exists_countable_bind`, instances `.bind`, `.sFinite_bind`,
  `.measurableSingletonClass_bind`, `.sFinite_map`.
* Monad laws, renamed: `dirac_bind''` → `IsDiscreteMeasure.dirac_bind`, `bind_bind''` →
  `IsDiscreteMeasure.bind_bind`, `bind_dirac_eq_map''` → `IsDiscreteMeasure.bind_dirac_eq_map`,
  `isProbabilityMeasure_bind''` → instance `IsDiscreteMeasure.isProbabilityMeasure_bind`.

### PR 3: concrete distributions and integrals (not started)

* Instances for `bernoulliMeasure`, `poissonMeasure`, `geometricMeasure`, `binomial`,
  `uniformOfFinset`; section `indicator` (`map_ite_mem`, `map_ite_mem_eq_bernoulliMeasure`,
  `map_indicator_eq_bernoulliMeasure`, independent of everything else;
  `isDiscreteMeasure_map_of_countable_range` needs PR 2).
* `integral_discreteMeasure`, `IsDiscreteMeasure.integral_eq_tsum` (moved out of PR 1/PR 2 to
  avoid the Bochner integral import there; `integral_eq_tsum` needs PR 2).

### PR 4: joint law (not started)

Depends on PR 0 and PR 1; the kernel-free part on PR 2. Section `compProd`/`bindProd`:
`sFinite_discreteMeasure`, `discreteMeasure_compProd`, `discreteMeasure_compProd_discreteMeasure`,
`snd_discreteMeasure_compProd`, instance `isDiscreteMeasure_compProd`;
`IsDiscreteMeasure.snd_bind_prodMk`, `.fst_bind_prodMk`, `.isDiscreteMeasure_bind_prodMk`.
(`dirac_compProd`, `compProd_eq_bind_prodMk` are in PR 0.)

### Dependencies

```
#46444 ──► PR 0 (#46965) ──► PR 1 (#34138) ──► PR 2 ──► PR 3 (integral_eq_tsum, map_of_countable_range)
                                  │               └──► PR 4 (kernel-free part)
                                  └──► PR 3 (instances), PR 4
```

### Related open Mathlib PRs (checked 2026-12-05)

* #46444 (Ledvinka): see above; PR 0 builds on it.
* #42821 (Etienne Marion): deprecate `PMF`; preferred spelling `Measure.sum` + `dirac` (as for
  `poissonMeasure`, `geometricMeasure`). Our `discreteMeasure` is exactly this spelling, so the
  PR 1 description can point to it.
* #46492 (Ledvinka): `AEMeasurable.of_measureSum` (`AEMeasurable f (sum μ) → AEMeasurable f (μ i)`
  without countability). `aemeasurable_dirac_of_discreteMeasure` in PR 2 is a special case
  (currently proved via `dirac_absolutelyContinuous_discreteMeasure`).
* #37794, #45987, #46232 (Etienne Marion): Bernoulli/binomial lemmas; relevant for PR 3.
* #42735: `PMF` monad defeq clean-up; obsolete if `PMF` is deprecated.

### Not in the PRs

* do-notation and `RandDoUnbundled.lean` (coin, binom, thinning, multinom, hypergeometric):
  waits for `rdo` (core `elabDoWith`/`DoOps`, repo LeanMachineLearning/RandomDo).
* Examples of this file and `DiscreteJoinReal.lean`: stay in the journal.
* Abbreviation for `discreteMeasure p id`: at most a question in the review.
-/

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β γ ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-! ## The definition -/

-- PR 2
/-- The discrete measure with weights `p` at the points `x`. -/
noncomputable def discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α :=
  sum fun i ↦ p i • dirac (x i)

section discreteMeasure

variable {p q : ι → ℝ≥0∞} {x : ι → α}

-- PR 1
lemma discreteMeasure_apply {s : Set α} (hs : MeasurableSet s) :
    discreteMeasure p x s = ∑' i, p i * dirac (x i) s := by
  simp [discreteMeasure, Measure.sum_apply _ hs]

-- PR 1 (with `[MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure w id))]`)
@[simp]
lemma discreteMeasure_id_apply_singleton [MeasurableSingletonClass α] (p : α → ℝ≥0∞) (a : α) :
    discreteMeasure p id {a} = p a :=
  sum_smul_dirac_singleton

-- PR 1
@[simp]
lemma discreteMeasure_zero : discreteMeasure (0 : ι → ℝ≥0∞) x = 0 := by
  simp [discreteMeasure]

-- PR 1
lemma dirac_eq_discreteMeasure (a : α) :
    dirac a = discreteMeasure (fun _ : Unit ↦ 1) fun _ ↦ a := by
  simp [discreteMeasure]

-- dropped
lemma discreteMeasure_single [DecidableEq ι] (i : ι) (c : ℝ≥0∞) (x : ι → α) :
    discreteMeasure (Pi.single i c) x = c • dirac (x i) := by
  ext s hs
  rw [discreteMeasure_apply hs, tsum_eq_single i fun j hj ↦ by simp [hj]]
  simp

-- PR 1
lemma discreteMeasure_smul (c : ℝ≥0∞) : discreteMeasure (c • p) x = c • discreteMeasure p x := by
  ext s hs
  simp [discreteMeasure_apply hs, ← ENNReal.tsum_mul_left, mul_assoc]

-- PR 1
lemma discreteMeasure_add : discreteMeasure (p + q) x = discreteMeasure p x + discreteMeasure q x := by
  ext s hs
  simp [discreteMeasure_apply hs, add_mul, tsum_add]

-- PR 1
lemma discreteMeasure_tsum (p : κ → ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure (fun i ↦ ∑' j, p j i) x = sum fun j ↦ discreteMeasure (p j) x := by
  ext s hs
  simp only [discreteMeasure_apply hs, Measure.sum_apply _ hs, ← ENNReal.tsum_mul_right]
  exact tsum_comm

-- PR 1
/-- A sum of discrete measures, over any index type, is discrete. -/
lemma sum_discreteMeasure (p : κ → ι → ℝ≥0∞) (x : κ → ι → α) :
    (sum fun j ↦ discreteMeasure (p j) (x j)) =
      discreteMeasure (fun k : κ × ι ↦ p k.1 k.2) fun k ↦ x k.1 k.2 := by
  ext s hs
  simp only [discreteMeasure_apply hs, Measure.sum_apply _ hs]
  exact (tsum_prod (f := fun j i ↦ p j i * dirac (x j i) s)).symm

-- PR 1
/-- Regrouping along the fibres of `x`: every `discreteMeasure p x` is of the form
`discreteMeasure w id`. -/
lemma discreteMeasure_eq_id (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x = discreteMeasure (fun a ↦ ∑' i : {i // x i = a}, p i) id := by
  ext s hs
  rw [discreteMeasure_apply hs, discreteMeasure_apply hs,
    ← (Equiv.sigmaFiberEquiv x).tsum_eq, tsum_sigma']
  refine tsum_congr fun a ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  simp [i.2]

/-! ### General `dirac` lemmas

These do not involve `discreteMeasure`. Status in Mathlib:
* `eq_of_ae_eq_dirac`: dropped. It was `pure_le_ae_dirac` in PR 0, needed only for our proof of
  `map_dirac₀`, which now comes from #46444.
* `map_dirac_of_aemeasurable`: is `Measure.map_dirac₀` in #46444 (David Ledvinka).
* `dirac_bind_of_aemeasurable`: is `dirac_bind₀` in PR 0 (`GiryMonad.lean`).
-/

-- dropped (was `pure_le_ae_dirac` in PR 0; not needed since `Measure.map_dirac₀` is in #46444)
omit [MeasurableSpace β] in
/-- Two functions that agree `dirac a`-a.e. agree at `a`; no measurability needed. -/
lemma eq_of_ae_eq_dirac {f g : α → β} {a : α} (h : f =ᵐ[dirac a] g) : f a = g a := by
  by_contra hne
  have h0 := ae_iff.1 h
  rw [dirac_apply_of_mem (show a ∈ {b | ¬f b = g b} from hne)] at h0
  exact one_ne_zero h0

-- #46444 (as `Measure.map_dirac₀`), not ours
lemma map_dirac_of_aemeasurable {g : α → β} {a : α} (hg : AEMeasurable g (dirac a)) :
    (dirac a).map g = dirac (g a) := by
  rw [map_congr hg.ae_eq_mk, map_dirac' hg.measurable_mk, eq_of_ae_eq_dirac hg.ae_eq_mk]

-- PR 0 (as `dirac_bind₀`)
lemma dirac_bind_of_aemeasurable {f : α → Measure β} {a : α} (hf : AEMeasurable f (dirac a)) :
    (dirac a).bind f = f a := by
  rw [bind, map_dirac_of_aemeasurable hf, join_dirac]

-- PR 2
lemma aemeasurable_dirac_of_discreteMeasure {f : α → β} (hf : AEMeasurable f (discreteMeasure p x))
    {i : ι} (hi : p i ≠ 0) : AEMeasurable f (dirac (x i)) :=
  (hf.mono_measure (le_sum (fun j ↦ p j • dirac (x j)) i)).mono_ac (absolutelyContinuous_smul hi)

-- PR 1
/-- Pushforward along an a.e.-measurable map. -/
lemma map_discreteMeasure {g : α → β} (hg : AEMeasurable g (discreteMeasure p x)) :
    (discreteMeasure p x).map g = discreteMeasure p (g ∘ x) := by
  rw [discreteMeasure, map_sum hg, discreteMeasure]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hgi := aemeasurable_dirac_of_discreteMeasure hg hi
  rw [Measure.map_smul _ hgi, map_dirac_of_aemeasurable hgi, Function.comp_apply]

-- PR 1
/-- `discreteMeasure p x` is the pushforward of `discreteMeasure p id` along `x`. -/
lemma discreteMeasure_eq_map [MeasurableSpace ι] (hx : Measurable x) :
    discreteMeasure p x = (discreteMeasure p id).map x :=
  (map_discreteMeasure hx.aemeasurable).symm

-- PR 2
lemma discreteMeasure_bind {f : α → Measure β} (hf : AEMeasurable f (discreteMeasure p x)) :
    (discreteMeasure p x).bind f = sum fun i ↦ p i • f (x i) := by
  rw [discreteMeasure, bind_sum _ _ hf]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hfi := aemeasurable_dirac_of_discreteMeasure hf hi
  rw [bind_smul _ _ hfi, dirac_bind_of_aemeasurable hfi]

-- PR 1
/-- `join` of a discrete mixture of measures: no condition at all. -/
lemma join_discreteMeasure (p : ι → ℝ≥0∞) (ν : ι → Measure α) :
    join (discreteMeasure p ν) = sum fun i ↦ p i • ν i := by
  simp [discreteMeasure, join_sum, join_smul, join_dirac]

-- PR 1 (with `[MeasurableSingletonClass (NullMeasurableSpace α (discreteMeasure p x))]`)
lemma lintegral_discreteMeasure [MeasurableSingletonClass α] (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂discreteMeasure p x = ∑' i, p i * f (x i) := by
  simp [discreteMeasure, lintegral_sum_measure]

-- PR 3
lemma integral_discreteMeasure [Countable ι] [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hp : ∀ i, p i ≠ ∞) (f : α → E) :
    ∫ a, f a ∂discreteMeasure p x = ∑' i, (p i).toReal • f (x i) :=
  integral_sum_dirac hp

end discreteMeasure

/-! ## The class -/

-- PR 1
/-- A measure is discrete if it is a sum of weighted diracs. -/
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id

section instances

-- PR 1
instance isDiscreteMeasure_discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) :
    IsDiscreteMeasure (discreteMeasure p x) :=
  ⟨⟨_, discreteMeasure_eq_id p x⟩⟩

-- PR 1
lemma IsDiscreteMeasure.exists_eq (μ : Measure α) [IsDiscreteMeasure μ] :
    ∃ p : α → ℝ≥0∞, μ = discreteMeasure p id :=
  IsDiscreteMeasure.exists_eq_discreteMeasure

-- PR 1
instance (a : α) : IsDiscreteMeasure (dirac a) := by
  rw [dirac_eq_discreteMeasure]
  infer_instance

-- PR 1
instance : IsDiscreteMeasure (0 : Measure α) := by
  rw [← discreteMeasure_zero (x := (id : α → α))]
  infer_instance

-- PR 1
instance (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0∞) : IsDiscreteMeasure (c • μ) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [← discreteMeasure_smul]
  infer_instance

-- PR 1
instance (μ : Measure α) [IsDiscreteMeasure μ] (c : ℝ≥0) : IsDiscreteMeasure (c • μ) := by
  rw [ENNReal.smul_def]
  infer_instance

-- PR 1
/-- Sums over *any* index type. -/
instance (μ : κ → Measure α) [∀ j, IsDiscreteMeasure (μ j)] : IsDiscreteMeasure (sum μ) := by
  choose p hp using fun j ↦ IsDiscreteMeasure.exists_eq (μ j)
  rw [show μ = fun j ↦ discreteMeasure (p j) id from funext hp, sum_discreteMeasure]
  infer_instance

-- PR 1
instance (μ ν : Measure α) [IsDiscreteMeasure μ] [IsDiscreteMeasure ν] :
    IsDiscreteMeasure (μ + ν) := by
  rw [← sum_cond]
  have : ∀ b : Bool, IsDiscreteMeasure (bif b then μ else ν) := by
    intro b; cases b <;> assumption
  infer_instance

-- PR 1
instance [Countable α] [MeasurableSingletonClass α] (μ : Measure α) : IsDiscreteMeasure μ :=
  ⟨⟨fun a ↦ μ {a}, (sum_smul_dirac μ).symm⟩⟩

-- PR 1
/-- Pushforward along *any* map. (If `g` is not a.e.-measurable, `μ.map g` is a junk `dirac`.) -/
instance isDiscreteMeasure_map (μ : Measure α) [IsDiscreteMeasure μ] (g : α → β) :
    IsDiscreteMeasure (μ.map g) := by
  by_cases hg : AEMeasurable g μ
  · obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
    rw [map_discreteMeasure hg]
    infer_instance
  by_cases hμ : μ = 0
  · simp only [hμ, Measure.map_zero]
    infer_instance
  rw [map_of_not_aemeasurable_of_ne_zero hg hμ]
  infer_instance

-- PR 1
/-- `bind` along an a.e.-measurable kernel of discrete measures. -/
lemma isDiscreteMeasure_bind (μ : Measure α) [IsDiscreteMeasure μ] {f : α → Measure β}
    (hf : AEMeasurable f μ) [∀ a, IsDiscreteMeasure (f a)] : IsDiscreteMeasure (μ.bind f) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [discreteMeasure_bind hf]
  infer_instance

-- PR 1
/-- `join` of a discrete mixture of discrete measures; no condition on `Measure α`. -/
instance isDiscreteMeasure_join (p : ι → ℝ≥0∞) (ν : ι → Measure α)
    [∀ i, IsDiscreteMeasure (ν i)] : IsDiscreteMeasure (join (discreteMeasure p ν)) := by
  rw [join_discreteMeasure]
  infer_instance

-- PR 3
instance (x y : α) (p : unitInterval) : IsDiscreteMeasure (bernoulliMeasure x y p) := by
  rw [bernoulliMeasure_def]
  infer_instance

-- PR 3
instance (r : ℝ≥0) : IsDiscreteMeasure (poissonMeasure r) := ⟨⟨_, rfl⟩⟩

end instances

/-! ## API with `[MeasurableSingletonClass α]` only

In PR 1 all lemmas of this section only assume `[MeasurableSingletonClass (NullMeasurableSpace α μ)]`
(and the same for `ν` in `ext_iff`); `SFinite` is not needed. -/

section MeasurableSingletonClass

variable [MeasurableSingletonClass α] {μ ν : Measure α} [IsDiscreteMeasure μ]

-- PR 1
lemma IsDiscreteMeasure.eq_discreteMeasure (μ : Measure α) [IsDiscreteMeasure μ] :
    μ = discreteMeasure (fun a ↦ μ {a}) id := by
  obtain ⟨p, hp⟩ := IsDiscreteMeasure.exists_eq μ
  conv_lhs => rw [hp]
  simp [hp]

-- PR 1
lemma IsDiscreteMeasure.ext_iff [IsDiscreteMeasure ν] : μ = ν ↔ ∀ a, μ {a} = ν {a} := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [IsDiscreteMeasure.eq_discreteMeasure μ, IsDiscreteMeasure.eq_discreteMeasure ν]
  simp_rw [h]

-- PR 1
lemma IsDiscreteMeasure.apply_eq_tsum {s : Set α} (hs : MeasurableSet s) :
    μ s = ∑' a, s.indicator (fun a ↦ μ {a}) a := by
  conv_lhs => rw [IsDiscreteMeasure.eq_discreteMeasure μ]
  rw [discreteMeasure_apply hs]
  refine tsum_congr fun a ↦ ?_
  by_cases h : a ∈ s <;> simp [h, hs]

-- PR 1
lemma IsDiscreteMeasure.lintegral_eq_tsum (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂μ = ∑' a, μ {a} * f a := by
  conv_lhs => rw [IsDiscreteMeasure.eq_discreteMeasure μ]
  rw [lintegral_discreteMeasure]
  rfl

-- PR 1
lemma IsDiscreteMeasure.isProbabilityMeasure_iff : IsProbabilityMeasure μ ↔ ∑' a, μ {a} = 1 := by
  rw [MeasureTheory.isProbabilityMeasure_iff, IsDiscreteMeasure.apply_eq_tsum .univ]
  simp

-- PR 1 (only as a remark in the docstring)
/-- `count` on `ℝ` is a sum of diracs (so `IsDiscreteMeasure`), but not s-finite: this is why
the measurability API below needs `[SFinite μ]`. -/
example : IsDiscreteMeasure (count : Measure ℝ) ∧ ¬ SFinite (count : Measure ℝ) := by
  refine ⟨⟨⟨1, by simp [discreteMeasure, Measure.count]⟩⟩, fun _ ↦ ?_⟩
  have := countable_meas_pos_of_disjoint_iUnion (μ := (count : Measure ℝ))
      (As := fun x : ℝ ↦ ({x} : Set ℝ)) (fun _ ↦ measurableSet_singleton _)
      (fun a b hab ↦ disjoint_singleton.2 hab)
  simp at this
  exact not_countable_univ this

end MeasurableSingletonClass

/-! ## The countable condition: the three instances together

`[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds
iff `μ` lives on countably many measurable points. -/

section countable

variable {μ : Measure α} {C : Set α}

-- PR 2 (file `DiscreteMeasure.lean`)
lemma measurableSet_of_countable_of_singleton (hC : C.Countable)
    (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) : MeasurableSet C := by
  rw [← biUnion_of_singleton C]
  exact .biUnion hC hCm

-- PR 2 (file `DiscreteMeasure.lean`) (dropped: it is `mem_ae_iff.2`)
lemma ae_mem_of_measure_compl_eq_zero (hμ : μ Cᶜ = 0) : ∀ᵐ a ∂μ, a ∈ C :=
  (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ h ↦ not_not.1 h

-- PR 1 (moved from PR 2), Mathlib file `MeasureTheory/Measure/NullMeasurable.lean`
/-- A null measurable singleton of positive mass is measurable. -/
lemma _root_.MeasureTheory.NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero {a : α}
    (h : NullMeasurableSet ({a} : Set α) μ) (ha : μ {a} ≠ 0) : MeasurableSet ({a} : Set α) := by
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  rcases subset_singleton_iff_eq.1 hts with rfl | rfl
  · exact absurd ((measure_congr hae).symm.trans measure_empty) ha
  · exact ht

variable (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) (hμ : μ Cᶜ = 0)
include hC hCm hμ

-- PR 2 (file `DiscreteMeasure.lean`)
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

-- PR 2 (file `DiscreteMeasure.lean`)
lemma nullMeasurableSet_of_countable (s : Set α) : NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    (measurableSet_of_countable_of_singleton (hC.mono inter_subset_right)
      fun c hc ↦ hCm c hc.2).nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

-- PR 2 (file `DiscreteMeasure.lean`)
lemma eq_discreteMeasure_of_countable :
    μ = discreteMeasure (fun c : C ↦ μ {(c : α)}) Subtype.val := by
  ext s hs
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  rw [discreteMeasure_apply hs]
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

-- PR 2 (file `DiscreteMeasure.lean`) (as `isDiscreteMeasure_of_measure_compl_eq_zero`)
lemma isDiscreteMeasure_of_countable : IsDiscreteMeasure μ := by
  rw [eq_discreteMeasure_of_countable hC hCm hμ]
  infer_instance

-- PR 2 (file `DiscreteMeasure.lean`)
lemma sFinite_of_countable : SFinite μ := by
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ, discreteMeasure]
  infer_instance

-- PR 2 (file `DiscreteMeasure.lean`)
lemma measurableSingletonClass_nullMeasurableSpace_of_countable :
    MeasurableSingletonClass (NullMeasurableSpace α μ) :=
  ⟨fun a ↦ nullMeasurableSet_of_countable hC hCm hμ {a}⟩

end countable

section three

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

-- PR 2 (file `DiscreteMeasure.lean`)
/-- The three instances give countably many measurable points carrying `μ`. -/
lemma IsDiscreteMeasure.exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  obtain ⟨p, hp⟩ := IsDiscreteMeasure.exists_eq μ
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    (hnm c).measurableSet_singleton_of_measure_ne_zero (ne_of_gt hc)
  have hCmeas := measurableSet_of_countable_of_singleton hC hCm
  refine ⟨C, hC, hCm, ?_⟩
  have hle (a : α) : p a ≤ μ {a} := by
    calc p a = (p a • dirac a) {a} := by simp [dirac_apply_of_mem (mem_singleton a)]
      _ ≤ (sum fun b ↦ p b • dirac b) {a} := le_iff'.1 (le_sum (fun b ↦ p b • dirac b) a) _
      _ = μ {a} := by rw [hp]; rfl
  rw [hp, discreteMeasure_apply hCmeas.compl, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ C
  · rw [dirac_apply' _ hCmeas.compl, indicator_of_notMem (show id a ∉ Cᶜ from fun h ↦ h ha),
      mul_zero]
  · have h0 : μ {a} = 0 := by simpa [C, pos_iff_ne_zero] using ha
    have : p a = 0 := le_antisymm ((hle a).trans h0.le) zero_le
    simp [this]

-- PR 2 (file `DiscreteMeasure.lean`)
lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  nullMeasurableSet_of_countable hC hCm hμ s

-- PR 2 (file `DiscreteMeasure.lean`)
lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  aemeasurable_of_countable hC hCm hμ f

end three

-- PR 3
lemma IsDiscreteMeasure.integral_eq_tsum [MeasurableSingletonClass α] {μ : Measure α}
    [IsDiscreteMeasure μ] [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : α → E) :
    ∫ a, f a ∂μ = ∑' a, μ.real {a} • f a := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  have : Countable C := hC.to_subtype
  conv_lhs => rw [eq_discreteMeasure_of_countable hC hCm hμ]
  rw [integral_discreteMeasure (fun _ ↦ measure_ne_top _ _)]
  refine tsum_subtype_eq_of_support_subset (f := fun a ↦ μ.real {a} • f a) fun a ha ↦ ?_
  by_contra hC'
  have h0 : μ {a} = 0 := measure_mono_null (singleton_subset_iff.2 hC') hμ
  exact ha (by simp [measureReal_def, h0])

-- PR 2 (file `DiscreteMeasure.lean`)
/-- The former bundled class, as a lemma. -/
lemma isDiscreteMeasure_sFinite_nullMeasurable_iff (μ : Measure α) :
    (IsDiscreteMeasure μ ∧ SFinite μ ∧ MeasurableSingletonClass (NullMeasurableSpace α μ)) ↔
      ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  refine ⟨fun ⟨_, _, _⟩ ↦ IsDiscreteMeasure.exists_countable μ, fun ⟨C, hC, hCm, hμ⟩ ↦
    ⟨isDiscreteMeasure_of_countable hC hCm hμ, sFinite_of_countable hC hCm hμ,
      measurableSingletonClass_nullMeasurableSpace_of_countable hC hCm hμ⟩⟩

/-! ## Inheritance of the three instances under `bind` and `map` -/

section inherit

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

-- PR 2
lemma IsDiscreteMeasure.exists_countable_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))] :
    ∃ D : Set β, D.Countable ∧ (∀ d ∈ D, MeasurableSet ({d} : Set β)) ∧ μ.bind f Dᶜ = 0 := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  choose D hD hDm hf using fun a ↦ IsDiscreteMeasure.exists_countable (f a)
  have hpts : ∀ x ∈ ⋃ a ∈ C, D a, MeasurableSet ({x} : Set β) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨a, -, hx⟩ := hx
    exact hDm a x hx
  have hE := measurableSet_of_countable_of_singleton (hC.biUnion fun a _ ↦ hD a) hpts
  refine ⟨_, hC.biUnion fun a _ ↦ hD a, hpts, ?_⟩
  rw [bind_apply hE.compl (aemeasurable_of_countable hC hCm hμ f)]
  have h0 : (fun a ↦ f a (⋃ a ∈ C, D a)ᶜ) =ᵐ[μ] 0 :=
    (ae_mem_of_measure_compl_eq_zero hμ).mono fun a ha ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem ha)) (hf a)
  rw [lintegral_congr_ae h0]
  simp

variable (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] [∀ a, SFinite (f a)]
  [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))]

-- PR 2
instance IsDiscreteMeasure.bind : IsDiscreteMeasure (μ.bind f) :=
  isDiscreteMeasure_bind μ (IsDiscreteMeasure.aemeasurable μ f)

-- PR 2
instance IsDiscreteMeasure.sFinite_bind : SFinite (μ.bind f) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  sFinite_of_countable hD hDm h

-- PR 2
instance IsDiscreteMeasure.measurableSingletonClass_bind :
    MeasurableSingletonClass (NullMeasurableSpace β (μ.bind f)) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  measurableSingletonClass_nullMeasurableSpace_of_countable hD hDm h

-- PR 2
instance IsDiscreteMeasure.sFinite_map (g : α → β) : SFinite (μ.map g) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (discreteMeasure p id)
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ,
    map_discreteMeasure (aemeasurable_of_countable hC hCm (by
      rwa [← eq_discreteMeasure_of_countable hC hCm hμ]) g), discreteMeasure]
  infer_instance

end inherit

/-! ## Monad laws for arbitrary functions and kernels -/

section laws

-- PR 2 (as `IsDiscreteMeasure.dirac_bind`)
lemma dirac_bind'' (a : α) [MeasurableSingletonClass (NullMeasurableSpace α (dirac a))]
    (f : α → Measure β) : (dirac a).bind f = f a :=
  dirac_bind_of_aemeasurable (IsDiscreteMeasure.aemeasurable _ f)

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

-- PR 2 (as `IsDiscreteMeasure.bind_bind`)
lemma bind_bind'' (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] [∀ a, SFinite (f a)]
    [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))] (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a ↦ (f a).bind g :=
  bind_bind (IsDiscreteMeasure.aemeasurable μ f) (IsDiscreteMeasure.aemeasurable _ g)

-- PR 2 (as `IsDiscreteMeasure.bind_dirac_eq_map`)
lemma bind_dirac_eq_map'' (g : α → β) : μ.bind (fun a ↦ dirac (g a)) = μ.map g := by
  have hg := IsDiscreteMeasure.aemeasurable μ g
  rw [bind_congr_right (g := fun a ↦ dirac (hg.mk g a)) (hg.ae_eq_mk.mono fun a ha ↦ by rw [ha]),
    bind_dirac_eq_map _ hg.measurable_mk]
  exact (map_congr hg.ae_eq_mk).symm

-- PR 2 (as `IsDiscreteMeasure.isProbabilityMeasure_bind`)
instance isProbabilityMeasure_bind'' [IsProbabilityMeasure μ] (f : α → Measure β)
    [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  isProbabilityMeasure_bind (IsDiscreteMeasure.aemeasurable μ f) (ae_of_all _ inferInstance)

end laws

/-! ## The joint law: composition-product `μ ⊗ₘ η`

Mathlib has the composition-product `μ ⊗ₘ η : Measure (α × β)` of a measure and a kernel, the joint
law of `(X, Y)` with `X ∼ μ` and `Y ∼ η X` given `X`. `bind` is its second marginal
(`snd_compProd : (μ ⊗ₘ η).snd = η ∘ₘ μ`, and `η ∘ₘ μ = μ.bind η`).

In do-notation it is `do let a ← μ; let b ← η a; return (a, b)`, i.e.
`μ.bind fun a ↦ (η a).map (Prod.mk a)` (`compProd_eq_bind_prodMk`). This form needs no kernel:
for a discrete `μ` (with the three instances) any `f : α → Measure β` is allowed, and its
marginals are `μ.bind f` and `μ` (`IsDiscreteMeasure.snd_bind_prodMk`, `.fst_bind_prodMk`).
-/

section compProd

variable {η : Kernel α β} [IsSFiniteKernel η]

-- PR 0
/-- Mathlib's `dirac_compProd_apply` needs `[MeasurableSingletonClass α]`; this does not. -/
lemma dirac_compProd (a : α) : dirac a ⊗ₘ η = (η a).map (Prod.mk a) := by
  ext s hs
  rw [compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    map_apply measurable_prodMk_left hs]

-- PR 4
lemma discreteMeasure_compProd [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) :
    discreteMeasure p x ⊗ₘ η = sum fun i ↦ p i • (η (x i)).map (Prod.mk (x i)) := by
  rw [discreteMeasure, compProd_sum_left]
  refine congrArg sum (funext fun i ↦ ?_)
  rw [compProd_smul_left, dirac_compProd]

-- PR 4
lemma discreteMeasure_compProd_discreteMeasure [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α)
    {q : ι → κ → ℝ≥0∞} {y : ι → κ → β} (h : ∀ i, η (x i) = discreteMeasure (q i) (y i)) :
    discreteMeasure p x ⊗ₘ η =
      discreteMeasure (fun k : ι × κ ↦ p k.1 * q k.1 k.2) fun k ↦ (x k.1, y k.1 k.2) := by
  simp_rw [discreteMeasure_compProd, h,
    map_discreteMeasure measurable_prodMk_left.aemeasurable, ← discreteMeasure_smul,
    sum_discreteMeasure]
  rfl

-- PR 4
/-- The second marginal of the joint law is `bind`. -/
instance sFinite_discreteMeasure [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) : SFinite (discreteMeasure p x) := by
  unfold discreteMeasure; infer_instance

-- PR 4
lemma snd_discreteMeasure_compProd [Countable ι] (p : ι → ℝ≥0∞) (x : ι → α) :
    (discreteMeasure p x ⊗ₘ η).snd = sum fun i ↦ p i • η (x i) := by
  rw [snd_compProd, discreteMeasure_bind η.aemeasurable]

-- PR 0
/-- `μ ⊗ₘ η` in do-notation: `do let a ← μ; let b ← η a; return (a, b)`. -/
lemma compProd_eq_bind_prodMk (μ : Measure α) [SFinite μ] :
    μ ⊗ₘ η = μ.bind fun a ↦ (η a).map (Prod.mk a) := by
  rw [compProd_eq_comp_prod]
  congr 1
  funext a
  rw [Kernel.prod_apply, Kernel.id_apply, dirac_prod]

-- PR 4
instance isDiscreteMeasure_compProd (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
    [MeasurableSingletonClass (NullMeasurableSpace α μ)] [∀ a, IsDiscreteMeasure (η a)] :
    IsDiscreteMeasure (μ ⊗ₘ η) := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ, discreteMeasure_compProd]
  infer_instance

end compProd

section bindProd

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

-- PR 4 (needs PR 2)
/-- The joint law `do let a ← μ; let b ← f a; return (a, b)` for an arbitrary `f`. Its second
marginal is `μ.bind f`. -/
lemma IsDiscreteMeasure.snd_bind_prodMk (f : α → Measure β) :
    (μ.bind fun a ↦ (f a).map (Prod.mk a)).snd = μ.bind f := by
  ext s hs
  rw [Measure.snd, map_apply measurable_snd hs,
    bind_apply (measurable_snd hs) (IsDiscreteMeasure.aemeasurable μ _),
    bind_apply hs (IsDiscreteMeasure.aemeasurable μ f)]
  refine lintegral_congr fun a ↦ ?_
  rw [map_apply measurable_prodMk_left (measurable_snd hs)]
  rfl

-- PR 4 (needs PR 2)
/-- The first marginal of the joint law is `μ`, if all `f a` are probability measures. -/
lemma IsDiscreteMeasure.fst_bind_prodMk (f : α → Measure β) [∀ a, IsProbabilityMeasure (f a)] :
    (μ.bind fun a ↦ (f a).map (Prod.mk a)).fst = μ := by
  ext s hs
  rw [Measure.fst, map_apply measurable_fst hs,
    bind_apply (measurable_fst hs) (IsDiscreteMeasure.aemeasurable μ _)]
  have h (a : α) : (f a).map (Prod.mk a) (Prod.fst ⁻¹' s) = s.indicator 1 a := by
    rw [map_apply measurable_prodMk_left (measurable_fst hs)]
    by_cases ha : a ∈ s <;> simp [ha, preimage]
  simp_rw [h, lintegral_indicator_one hs]

-- PR 4 (needs PR 2)
lemma IsDiscreteMeasure.isDiscreteMeasure_bind_prodMk (f : α → Measure β)
    [∀ a, IsDiscreteMeasure (f a)] : IsDiscreteMeasure (μ.bind fun a ↦ (f a).map (Prod.mk a)) :=
  isDiscreteMeasure_bind μ (IsDiscreteMeasure.aemeasurable μ _)

end bindProd

/-! ## Examples -/

-- journal only: all examples of this section
section examples

/-- Eigenvalues of an `n × n` matrix, with multiplicities: a natural index. -/
example (n : ℕ) (x : Fin n → ℝ) :
    ∫⁻ y, ENNReal.ofReal y ^ 2 ∂discreteMeasure (fun _ ↦ (n : ℝ≥0∞)⁻¹) x =
      ∑' i, (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (x i) ^ 2 :=
  lintegral_discreteMeasure _

example (r : ℝ≥0) : IsDiscreteMeasure Po(ℝ, r) := inferInstance

example (r : ℝ≥0) (s : Set ℝ) : NullMeasurableSet s Po(ℝ, r) :=
  IsDiscreteMeasure.nullMeasurableSet _ s

example (r : ℝ≥0) (f g : ℝ → Measure ℝ) [∀ x, IsDiscreteMeasure (f x)] [∀ x, SFinite (f x)] :
    (Po(ℝ, r).bind f).bind g = Po(ℝ, r).bind fun x ↦ (f x).bind g :=
  bind_bind'' _ f g

example (r : ℝ≥0) (p : unitInterval) (u v : ℝ → ℝ) :
    IsDiscreteMeasure (Po(ℝ, r).bind fun n ↦ bernoulliMeasure (u n) (v n) p) := inferInstance

example (r : ℝ≥0) (p : unitInterval) (u v : ℝ → ℝ) :
    IsProbabilityMeasure (Po(ℝ, r).bind fun n ↦ bernoulliMeasure (u n) (v n) p) := inferInstance

/-- `join` of a mixture of discrete measures on `ℝ`: no measurability on `Measure ℝ` at all. -/
example (r s : ℝ≥0) :
    IsDiscreteMeasure (join (discreteMeasure (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
      fun b ↦ if b then Po(ℝ, r) else Po(ℝ, s))) := by
  have : ∀ b : Bool, IsDiscreteMeasure (if b then Po(ℝ, r) else Po(ℝ, s)) := by
    intro b; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  infer_instance

/-- Rounding a Gaussian gives a discrete measure on `ℝ` (pushforward along any map). -/
example : IsDiscreteMeasure ((gaussianReal 0 1).map fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  have : (gaussianReal 0 1).map (fun x : ℝ ↦ (⌊x⌋ : ℝ)) =
      ((gaussianReal 0 1).map fun x : ℝ ↦ ⌊x⌋).map fun n : ℤ ↦ (n : ℝ) := by
    rw [map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [this]
  infer_instance

end examples

/-! ## Indicators: the law of a two-valued random variable is Bernoulli -/

section indicator

open unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

-- PR 3 (needs PR 2)
/-- The law of a random variable with countably many values (measurable points) is discrete and
s-finite, for *every* measure `μ` (`μ` itself need be neither discrete nor s-finite). -/
lemma isDiscreteMeasure_map_of_countable_range {g : Ω → β} (hg : AEMeasurable g μ)
    (hc : (range g).Countable) (hm : ∀ b ∈ range g, MeasurableSet ({b} : Set β)) :
    IsDiscreteMeasure (μ.map g) ∧ SFinite (μ.map g) := by
  have h0 : μ.map g (range g)ᶜ = 0 := by
    rw [map_apply_of_aemeasurable hg (measurableSet_of_countable_of_singleton hc hm).compl,
      preimage_compl, preimage_range, compl_univ, measure_empty]
  exact ⟨isDiscreteMeasure_of_countable hc hm h0, sFinite_of_countable hc hm h0⟩

-- journal only (example)
example {A : Set Ω} (hA : MeasurableSet A) : IsDiscreteMeasure (μ.map (A.indicator (1 : Ω → ℝ))) :=
  (isDiscreteMeasure_map_of_countable_range μ (measurable_const.indicator hA).aemeasurable
    (((countable_singleton (0 : ℝ)).insert 1).mono (by
      rintro _ ⟨ω, rfl⟩
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]; exact Or.inl rfl
      · rw [indicator_of_notMem h]; exact Or.inr rfl))
    (fun b _ ↦ measurableSet_singleton b)).1

-- PR 3 (independent of the other PRs)
/-- The law of a two-valued random variable. -/
lemma map_ite_mem {A : Set Ω} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] (x y : β) :
    μ.map (fun ω ↦ if ω ∈ A then x else y) = μ A • dirac x + μ Aᶜ • dirac y := by
  have hf : Measurable (fun ω ↦ if ω ∈ A then x else y) :=
    Measurable.ite hA measurable_const measurable_const
  conv_lhs => rw [← restrict_add_restrict_compl (μ := μ) hA]
  rw [Measure.map_add _ _ hf,
    map_congr (μ := μ.restrict A) (g := fun _ ↦ x)
      ((ae_restrict_mem hA).mono fun ω h ↦ ite_eq_left h),
    map_congr (μ := μ.restrict Aᶜ) (g := fun _ ↦ y)
      ((ae_restrict_mem hA.compl).mono fun ω h ↦ ite_eq_right h),
    map_const, map_const, restrict_apply_univ, restrict_apply_univ]

-- PR 3 (independent of the other PRs)
/-- For a probability measure, the law of a two-valued random variable is Bernoulli with
success probability `μ A`. -/
lemma map_ite_mem_eq_bernoulliMeasure [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] (x y : β) :
    μ.map (fun ω ↦ if ω ∈ A then x else y) =
      bernoulliMeasure x y ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩ := by
  rw [map_ite_mem μ hA, bernoulliMeasure_def, ENNReal.smul_def, ENNReal.smul_def]
  congr 2
  · rw [← ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal]
    congr 1
    ext
    simp
  · rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_compl hA, probReal_univ,
      ENNReal.ofReal]
    congr 1
    ext
    simp [measureReal_le_one]

-- PR 3 (independent of the other PRs)
/-- In particular: the indicator of a measurable set is Bernoulli. -/
lemma map_indicator_eq_bernoulliMeasure [IsProbabilityMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) :
    μ.map (A.indicator (1 : Ω → ℝ)) =
      bernoulliMeasure 1 0 ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩ := by
  classical
  rw [← map_ite_mem_eq_bernoulliMeasure μ hA]
  congr 1

end indicator

end MeasureTheory.Measure
