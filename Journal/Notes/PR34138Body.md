Following the review discussion, discrete measures are no longer a new type, but ordinary measures:

* `Measure.discreteMeasure (p : ι → ℝ≥0∞) (x : ι → α) : Measure α := sum fun i ↦ p i • dirac (x i)`
* `class IsDiscreteMeasure (μ : Measure α) : Prop`, stating `∃ p, μ = discreteMeasure p id`

This is the spelling of discrete measures suggested in #42821 (deprecating `PMF`): a sum of weighted `dirac`s.

The class is unbundled: it implies neither `SFinite μ` nor measurability of points. Later results assume `[SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` where needed.

This PR contains:
* `discreteMeasure` (and hence the class `IsDiscreteMeasure`) is closed under `smul`, `add`, `tsum`, `sum`, and `join`. 
* `discreteMeasure_iUnion`: Additivity for arbitrary (not only countable) disjoint unions.
* All results of the previous version of this PR are kept, but changed to `discreteMeasure w id` (instead of `w.toMeasure`); most of them no longer need `[MeasurableSingletonClass α]`.
* If points are null measurable, `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite` needed): `eq_discreteMeasure`, `ext_iff`, `apply_eq_tsum`, `lintegral_eq_tsum`, `isProbabilityMeasure_iff`. This uses `dirac_apply₀` from #46444 and `lintegral_dirac''` from #46965.
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable set `C` of measurable points with `μ Cᶜ = 0`. Under these assumptions, every set is null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable (`IsDiscreteMeasure.aemeasurable`).
* A general lemma in `NullMeasurable.lean`: `NullMeasurableSet.measurableSet_singleton_of_measure_ne_zero`, a null measurable singleton of positive mass is measurable.

`map` and `bind` of discrete measures follow in a separate PR.

- [ ] depends on: #46444
- [ ] depends on: #46965

Discussion thread on [zulip](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/PMF.20Refactor.3A.20FunLike.20vs.20Definition.20Change)

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
