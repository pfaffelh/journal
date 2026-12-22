Title: feat(MeasureTheory): discrete measures on countably many measurable points

---

`Measure.IsDiscrete μ` only says that `μ` is a sum of weighted Dirac measures. To work with such measures in measure theory, one typically also needs `SFinite μ` and null measurable points, `MeasurableSingletonClass (NullMeasurableSpace α μ)`. This PR shows that these three conditions together are equivalent to `μ` living on countably many measurable points. Under them, every set is null measurable and every function is a.e.-measurable, so no measurability assumptions on functions or kernels are needed for `map`, `bind` (#47029) or integrals. The three conditions are independent (counting measure on `ℝ`; `dirac a` for the trivial σ-algebra), so results assume exactly the ones they need instead of a bundled class.

This PR builds on #47136. It adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Countable.lean` (importing `WithDensity`, for `SFinite (c • μ)`):
* `Measure.isDiscrete_sFinite_nullMeasurable_iff`: `[μ.IsDiscrete] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable set `C` of measurable points with `μ Cᶜ = 0`.
* Under these assumptions, every set is null measurable (`Measure.IsDiscrete.nullMeasurableSet`) and every function is a.e.-measurable (`Measure.IsDiscrete.aemeasurable`). Hence `Measure.IsDiscrete.apply_eq_tsum` and `Measure.IsDiscrete.measure_iUnion` (additivity for arbitrary disjoint unions) hold for arbitrary sets, without measurability assumptions.
* For a measure living on a countable set of measurable points: `measurableSet_of_countable_of_singleton`, `aemeasurable_of_countable`, `nullMeasurableSet_of_countable`, `eq_discrete_of_countable`, `Measure.isDiscrete_of_measure_compl_eq_zero`, `sFinite_of_countable`, `measurableSingletonClass_nullMeasurableSpace_of_countable`.
* `Measure.sFinite_discrete`: `discrete p x` is s-finite for a countable index type.

In `Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean` (moved out of #34138, following review):
* `lintegral_discrete₀`, assuming `AEMeasurable f (discrete p x)`, and `lintegral_discrete`, `Measure.IsDiscrete.lintegral_eq_tsum`, assuming null measurable points (and no measurability of `f`). This uses `lintegral_dirac₀` from #46965.

In `DiscreteMeasure/Defs.lean`, an implementation note on `MeasurableSingletonClass (NullMeasurableSpace α μ)`.

- [ ] depends on: #47136

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
