Title: feat(MeasureTheory): `map`, `bind`, `join` and products of discrete measures

---

This PR builds on #47137 (discrete measures on countably many measurable points). It adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Monad.lean`. It computes `map`, `bind` and `join` of discrete measures and shows that the monad laws for `dirac` and `Measure.bind` hold for arbitrary, not necessarily measurable, functions and kernels, provided the measures involved are discrete, s-finite and have null measurable points. This is what makes `do`-notation on `Measure` usable for discrete probability.

* `map_discrete₀`, `discrete_bind₀`: `map` and `bind` of `discrete p x` along maps that are a.e.-measurable with respect to `discrete p x`.
* `map_discrete`, `discrete_bind`: the same along arbitrary maps, assuming `[SFinite (discrete p x)] [MeasurableSingletonClass (NullMeasurableSpace α (discrete p x))]` (both inferred e.g. for a countable index type and `[MeasurableSingletonClass α]`).
* `join_discrete`: `join` of a discrete mixture of measures, without any assumption (moved out of #34138, following review).
* `Measure.isDiscrete_map`, `Measure.isDiscrete_bind`, `Measure.isDiscrete_join`: `Measure.IsDiscrete` is preserved by `map` along any map, by `bind` along an a.e.-measurable kernel of discrete measures, and by `join` of a discrete mixture of discrete measures.
* Inheritance under `bind` and `map` (instances `Measure.IsDiscrete.bind`, `Measure.IsDiscrete.sFinite_bind`, `Measure.IsDiscrete.measurableSingletonClass_bind`, `Measure.IsDiscrete.sFinite_map`, `Measure.IsDiscrete.isProbabilityMeasure_bind`): for `μ` with `[μ.IsDiscrete] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` (characterized by `Measure.isDiscrete_sFinite_nullMeasurable_iff`), these three assumptions are inherited by `bind`, and `map` inherits `Measure.IsDiscrete` and `SFinite`. `bind` of probability measures is a probability measure, for arbitrary kernels (for `map`, this is already an instance in Mathlib).
* Monad laws for arbitrary (not necessarily measurable) `f` and `g`, provided the measures involved are discrete, s-finite and have null measurable points: `Measure.IsDiscrete.dirac_bind`, `Measure.IsDiscrete.bind_bind`, `Measure.IsDiscrete.bind_dirac_eq_map`.
* Products: `Measure.isDiscrete_prod` (assuming `[SFinite ν]` for the second factor) and `Measure.isDiscrete_pi` (assuming `σ`-finite factors, as usual for `Measure.pi`). Hence also convolutions `Measure.isDiscrete_mconv`, `Measure.isDiscrete_conv`.

This uses `map_dirac₀` from #46444 and `dirac_bind₀` from #46965.

- [ ] depends on: #47137

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
