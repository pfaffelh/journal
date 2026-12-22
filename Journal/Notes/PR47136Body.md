Title: feat(MeasureTheory): basic properties of discrete measures

---

This PR builds on #34138 (`Measure.discrete` and `Measure.IsDiscrete`) and adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Basic.lean`:
* `discrete_apply_eq_tsum_subtype₀`, `discrete_apply_eq_tsum_indicator₀`, `discrete_apply_univ`; `tsum_subtype_le_discrete_apply` for arbitrary sets.
* `discrete_iUnion_le₀`, `discrete_iUnion₀`, `Measure.IsDiscrete.measure_iUnion₀`: subadditivity for arbitrary, not only countable, unions of null measurable sets, and additivity for disjoint such unions.
* The results of the previous version of #34138, now stated for `discrete w id` (instead of `w.toMeasure`); most of them no longer need `[MeasurableSingletonClass α]`: `discrete_id_apply₀`, `discrete_id_apply`, `_apply_singleton`, `_apply_eq_tsum_subtype`, `_apply_eq_zero_iff`, `_apply_inter`, `_apply_eq_of_inter_eq`, `_mono`, `restrict_discrete_id`, `_apply_finset`, `_apply_fintype`, `_injective`, `_inj`. Following review of #34138, `_apply_singleton`, `_apply_finset` and `_apply_fintype` come in two versions: a `₀` version assuming only the relevant set to be null measurable, and a version assuming `[MeasurableSingletonClass (NullMeasurableSpace α (discrete w id))]`, deduced from it.
* If points are null measurable, `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite` needed): `Measure.IsDiscrete.eq_discrete`, `.ext_iff`, `.apply_eq_tsum₀`, `.isProbabilityMeasure_iff`. Versions without measurability assumptions (`Measure.IsDiscrete.apply_eq_tsum`, `.measure_iUnion`) follow in #47137, where additionally `SFinite μ` makes every set null measurable.
* An implementation note explains why results assume `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` rather than `[MeasurableSingletonClass α]`: this is exactly what is needed for a discrete measure to be determined by the masses of its points, and it is inferred from `[MeasurableSingletonClass α]`.

- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
