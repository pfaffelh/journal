Following the review discussion, discrete measures are no longer a new type, but ordinary measures:

* `Measure.discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α := sum fun i ↦ p i • dirac (x i)`
* `class IsDiscreteMeasure (μ : Measure α) : Prop`, stating `∃ p, μ = discreteMeasure p id`

This is the spelling of discrete measures suggested in #42821 (deprecating `PMF`): a sum of weighted `dirac`s.

The class is unbundled: it implies neither `SFinite μ` nor measurability of points. Later results assume `[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` where needed.

This PR contains:
* API for `discreteMeasure` without any assumption on `α`: `smul`, `add`, `tsum`, `sum`, regrouping to `discreteMeasure w id`, `join`, and additivity for arbitrary (not only countable) disjoint unions.
* All results of the previous version of this PR, now for `discreteMeasure w id` (formerly `w.toMeasure`); most of them no longer need `[MeasurableSingletonClass α]`.
* Instances: `IsDiscreteMeasure` is closed under `dirac`, `0`, `•`, `+`, `sum` over any index type and `join` of discrete mixtures.
* If points are null measurable, `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite` needed): `eq_discreteMeasure`, `ext_iff`, `apply_eq_tsum`, `lintegral_eq_tsum`, `isProbabilityMeasure_iff`. This uses `dirac_apply₀` from #46444 and `lintegral_dirac''` from #46965.
* A general lemma in `NullMeasurable.lean`: `NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero`, a null measurable singleton of positive mass is measurable.

`map` and `bind` of discrete measures follow in a separate PR.

- [ ] depends on: #46444
- [ ] depends on: #46965

Discussion thread on [zulip](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/PMF.20Refactor.3A.20FunLike.20vs.20Definition.20Change)

---

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
