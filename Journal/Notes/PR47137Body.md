Title: feat(MeasureTheory): discrete measures on countably many measurable points

---

This PR builds on #47136. It adds `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Countable.lean` (importing `WithDensity`, for `SFinite (c • μ)`):
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable set `C` of measurable points with `μ Cᶜ = 0`.
* Under these assumptions, every set is null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable (`IsDiscreteMeasure.aemeasurable`).
* For a measure living on a countable set of measurable points: `measurableSet_of_countable_of_singleton`, `aemeasurable_of_countable`, `nullMeasurableSet_of_countable`, `eq_discreteMeasure_of_countable`, `isDiscreteMeasure_of_measure_compl_eq_zero`, `sFinite_of_countable`, `measurableSingletonClass_nullMeasurableSpace_of_countable`.

In `Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean` (moved out of #34138, following review):
* `lintegral_discreteMeasure`, `IsDiscreteMeasure.lintegral_eq_tsum`, assuming null measurable points. This uses `lintegral_dirac₀` from #46965.

In `DiscreteMeasure/Defs.lean`, an implementation note on `MeasurableSingletonClass (NullMeasurableSpace α μ)`.

- [ ] depends on: #47136

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
