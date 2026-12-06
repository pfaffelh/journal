Title: feat(MeasureTheory): `map` and `bind` of discrete measures

---

This PR builds on #34138 (`Measure.discreteMeasure` and `IsDiscreteMeasure`). It extends `Mathlib/MeasureTheory/Measure/DiscreteMeasure.lean` and adds a new file `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Bind.lean`. It computes `map` and `bind` of discrete measures and shows that the monad laws for `dirac` and `Measure.bind` hold for arbitrary, not necessarily measurable, functions and kernels, provided the measures involved are discrete, s-finite and have null measurable points. This is what makes `do`-notation on `Measure` usable for discrete probability.

In `DiscreteMeasure.lean`:
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable set `C` of measurable points with `μ Cᶜ = 0`. Under these assumptions, every set is null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable (`IsDiscreteMeasure.aemeasurable`).
* `smul_dirac_le_discreteMeasure`, `le_discreteMeasure_apply_singleton`: the weight of a point is at most its mass.
* The file now imports `WithDensity` instead of `GiryMonad` (for `SFinite (c • μ)`).

In `Bind.lean`:
* `map_discreteMeasure`, `discreteMeasure_bind`: `map` and `bind` of `discreteMeasure p x` along maps that are a.e.-measurable with respect to `discreteMeasure p x`.
* `isDiscreteMeasure_map`, `isDiscreteMeasure_bind`: `IsDiscreteMeasure` is preserved by `map` along any map and by `bind` along an a.e.-measurable kernel of discrete measures.
* Inheritance under `bind` and `map` (instances `IsDiscreteMeasure.bind`, `IsDiscreteMeasure.sFinite_bind`, `IsDiscreteMeasure.measurableSingletonClass_bind`, `IsDiscreteMeasure.sFinite_map`, `IsDiscreteMeasure.isProbabilityMeasure_bind`): for `μ` with `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` (characterized by `isDiscreteMeasure_sFinite_nullMeasurable_iff`), these three assumptions are inherited by `bind`, and `map` inherits `IsDiscreteMeasure` and `SFinite`. `bind` of probability measures is a probability measure, for arbitrary kernels (for `map`, this is already an instance in Mathlib).
* Monad laws for arbitrary (not necessarily measurable) `f` and `g`, provided the measures involved are discrete, s-finite and have null measurable points: `IsDiscreteMeasure.dirac_bind`, `IsDiscreteMeasure.bind_bind`, `IsDiscreteMeasure.bind_dirac_eq_map`.

This uses `map_dirac₀` from #46444 and `dirac_bind₀` from #46965.

- [ ] depends on: #46444
- [ ] depends on: #46965
- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
