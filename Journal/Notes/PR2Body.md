Title: feat(MeasureTheory): `map` and `bind` of discrete measures

---

This PR builds on #34138 (`Measure.discreteMeasure` and `IsDiscreteMeasure`) and adds a new file `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Bind.lean`. It computes `map` and `bind` of discrete measures and shows that the monad laws for `dirac` and `Measure.bind` hold for discrete measures without measurability side conditions. This is what makes `do`-notation on `Measure` usable for discrete probability.

This PR contains:
* `map_discreteMeasure`, `discreteMeasure_bind`: `map` and `bind` of `discreteMeasure p x` along a.e.-measurable maps.
* `isDiscreteMeasure_map`, `isDiscreteMeasure_bind`: `IsDiscreteMeasure` is preserved by `map` along any map and by `bind` along an a.e.-measurable kernel of discrete measures.
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]` holds if and only if there is a countable set `C` of measurable points with `μ Cᶜ = 0`.
* Under these three assumptions, every set is null measurable (`IsDiscreteMeasure.nullMeasurableSet`) and every function is a.e.-measurable (`IsDiscreteMeasure.aemeasurable`). The three assumptions are inherited by `bind`; `map` inherits `IsDiscreteMeasure` and `SFinite` (instances).
* Monad laws without measurability assumptions: `IsDiscreteMeasure.dirac_bind`, `IsDiscreteMeasure.bind_bind`, `IsDiscreteMeasure.bind_dirac_eq_map`; `bind` of probability measures is a probability measure.

This uses `map_dirac₀` from #46444 and `dirac_bind₀` from #46965.

- [ ] depends on: #46444
- [ ] depends on: #46965
- [ ] depends on: #34138

---

🤖 Generated with the help of [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_019Y1CeXLoPSSaqjoRaMR22X
