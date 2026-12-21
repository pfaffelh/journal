Title: refactor(MeasureTheory): discrete measures as `Measure.discrete` and `Measure.IsDiscrete`

---

Following the review discussion, discrete measures are no longer a new type, but ordinary measures:

* `Measure.discrete (p : ι → ℝ≥0∞) (x : ι → α) : Measure α := sum fun i ↦ p i • dirac (x i)`
* `protected class Measure.IsDiscrete (μ : Measure α) : Prop`, stating `∃ p, μ = discrete p id`

This is the spelling of discrete measures suggested in #42821 (deprecating `PMF`): a sum of weighted `dirac`s.

The class is unbundled: it implies neither `SFinite μ` nor measurability of points. Later results assume `[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` where needed.

This PR adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Defs.lean`, which only imports `Mathlib.MeasureTheory.Measure.Dirac.Basic`:
* `discrete_apply₀` (null measurable sets) and `discrete_apply` (countable `ι`, arbitrary sets).
* `Measure.discrete` and `Measure.IsDiscrete` are closed under `smul`, `add`, `tsum` and `sum`; `Measure.IsDiscrete` also under finite sums (`isDiscrete_finsetSum`); the counting measure is discrete (`isDiscrete_count`); `discrete_single`, `dirac_eq_discrete`.
* `discrete_eq_discrete_id`: regrouping along the fibres of `x`, every `discrete p x` is of the form `discrete w id`, hence discrete.
* `measurableSet_singleton_of_discrete`: if points are null measurable, every point of positive weight is measurable. This uses a general lemma in `NullMeasurable.lean`: `NullMeasurableSet.measurableSet_of_measure_singleton_ne_zero`, a null measurable set all of whose points have positive mass is measurable.

Further API follows in separate PRs:
* #47136: basic properties (subadditivity and additivity for arbitrary unions, the results of the previous version of this PR for `discrete w id`, `ext_iff`, `isProbabilityMeasure_iff`);
* #47137: discrete measures on countably many measurable points, `lintegral`;
* #47029: `map`, `bind` and `join`, monad laws, products (`prod` and `pi`), convolutions.

Discussion thread on [zulip](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/PMF.20Refactor.3A.20FunLike.20vs.20Definition.20Change)

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
