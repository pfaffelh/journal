Title: feat(MeasureTheory): basic properties of discrete measures

---

This PR builds on #34138 (`Measure.discreteMeasure` and `Measure.IsDiscrete`) and adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Basic.lean`:
* `discreteMeasure_apply_eq_tsum_subtype₀`, `discreteMeasure_apply_eq_tsum_indicator₀`, `discreteMeasure_apply_univ`; `tsum_subtype_le_discreteMeasure_apply` for arbitrary sets.
* `discreteMeasure_iUnion_le₀`, `discreteMeasure_iUnion₀` (and versions for measurable sets), `Measure.IsDiscrete.measure_iUnion`: subadditivity for arbitrary, not only countable, unions, and additivity for disjoint such unions.
* The results of the previous version of #34138, now stated for `discreteMeasure w id` (instead of `w.toMeasure`); most of them no longer need `[MeasurableSingletonClass α]`: `discreteMeasure_id_apply₀`, `discreteMeasure_id_apply`, `_apply_singleton`, `_apply_eq_tsum_subtype`, `_apply_eq_zero_iff`, `_apply_inter`, `_apply_eq_of_inter_eq`, `_mono`, `restrict_discreteMeasure_id`, `_apply_finset`, `_apply_fintype`, `_injective`, `_inj`.
* If points are null measurable, `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite` needed): `Measure.IsDiscrete.eq_discreteMeasure`, `.ext_iff`, `.apply_eq_tsum₀`, `.apply_eq_tsum`, `.isProbabilityMeasure_iff`.

- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
