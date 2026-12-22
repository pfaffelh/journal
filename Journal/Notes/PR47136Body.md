Title: feat(MeasureTheory): basic properties of discrete measures

---

This PR builds on #34138 (`Measure.discrete` and `Measure.IsDiscrete`) and adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Basic.lean`:
* `discrete_apply_eq_tsum_indicator₀`, `discrete_apply_univ`; `tsum_indicator_le_discrete_apply` for arbitrary sets.
* `discrete_iUnion_le₀`, `discrete_iUnion₀`, `Measure.IsDiscrete.measure_iUnion₀`: subadditivity for arbitrary, not only countable, unions of null measurable sets, and additivity for disjoint such unions.
* If points are null measurable, `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` (no `SFinite` needed): `Measure.IsDiscrete.eq_discrete`, `.ext_iff`, `.apply_eq_tsum₀`, `.isProbabilityMeasure_iff`. Versions without measurability assumptions (`Measure.IsDiscrete.apply_eq_tsum`, `.measure_iUnion`) follow in #47137, where additionally `SFinite μ` makes every set null measurable.
* An implementation note explains why results assume `[MeasurableSingletonClass (NullMeasurableSpace α μ)]` rather than `[MeasurableSingletonClass α]`: it is weaker, and inferred from the latter by instance resolution.

- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
