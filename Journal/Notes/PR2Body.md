Title: feat(MeasureTheory): `map` and `bind` of discrete measures

---

This PR builds on #34138 (`Measure.discreteMeasure` and `IsDiscreteMeasure`) and adds a new file `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Bind.lean`. It computes `map` and `bind` of discrete measures and shows that the monad laws for `dirac` and `Measure.bind` hold for arbitrary, not necessarily measurable, functions and kernels, provided the measures involved are discrete, s-finite and have null measurable points. This is what makes `do`-notation on `Measure` usable for discrete probability.

This PR contains:
* `map_discreteMeasure`, `discreteMeasure_bind`: `map` and `bind` of `discreteMeasure p x` along maps that are a.e.-measurable with respect to `discreteMeasure p x`. In general this assumption cannot be dropped, since `discreteMeasure p x` need not be s-finite.
* `isDiscreteMeasure_map`, `isDiscreteMeasure_bind`: `IsDiscreteMeasure` is preserved by `map` along any map and by `bind` along an a.e.-measurable kernel of discrete measures.
* Under `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` (characterized in #34138 by `isDiscreteMeasure_sFinite_nullMeasurable_iff`), these three assumptions are inherited by `bind`; `map` inherits `IsDiscreteMeasure` and `SFinite` (instances).
* Monad laws for arbitrary (not necessarily measurable) `f` and `g`, provided the measures involved are discrete, s-finite and have null measurable points: `IsDiscreteMeasure.dirac_bind`, `IsDiscreteMeasure.bind_bind`, `IsDiscreteMeasure.bind_dirac_eq_map`; `bind` of probability measures is a probability measure.

This uses `map_dirac₀` from #46444 and `dirac_bind₀` from #46965.

- [ ] depends on: #46444
- [ ] depends on: #46965
- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
