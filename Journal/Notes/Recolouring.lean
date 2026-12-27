/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Journal.Notes.RandDoUnbundled

/-!
# Recolouring an iid sample

Material for step 7 of `DiscreteProbabilityRoadmap.md`: if every ball of an iid sample from `μ` is
recoloured independently, a ball of colour `a` by a draw from `K a`, the result is an iid sample
from `μ.bind K`. Thinning is the case `K a = (coin q).map (a && ·)` on `Bool`.
-/

open scoped DiscreteFallback
open MeasureTheory ProbabilityTheory Measure Function unitInterval
open scoped ENNReal NNReal
namespace MeasureTheory.Measure
variable {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

/-- recolour every ball of an iid sample, a ball of colour `a` by a draw from `K a` -/
theorem iidSequence_recolour (μ : Measure α) [IsProbabilityMeasure μ] (K : α → Measure β)
    [∀ a, IsProbabilityMeasure (K a)] (n : ℕ) :
    (do_rand let l ← iidSequence n μ; sequence (l.map K)) =
      iidSequence n (do_rand let a ← μ; K a) := by
  induction n with
  | zero => simp [iidSequence]
  | succ n ih =>
    rw [iidSequence_succ, iidSequence_succ, ← ih]
    rand_norm
    refine bind_congr_fun fun a ↦ ?_
    simp only [List.map_cons, sequence_cons]
    rw [bind_comm']

theorem multinom_recolour [Finite α] [Finite β] [DecidableEq β] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : α → Measure β) [∀ a, IsProbabilityMeasure (K a)] (n : ℕ) :
    (do_rand
      let l ← iidSequence n μ
      let l' ← sequence (l.map K)
      return fun b ↦ l'.count b) = multinom (do_rand let a ← μ; K a) n := by
  rw [multinom_eq_count, ← iidSequence_recolour]
  rand_norm

/-- One ball: thinning is the case `Bool → Bool → Bool`, `(· && ·)`. -/
lemma coin_bind_map_and (p q : I) :
    (do_rand let x ← coin p; (coin q).map (x && ·)) = coin (p * q) := by
  rw [← twoCoins_and_eq_coin]; rand_norm

/-- Merging colours along `g`. -/
theorem multinom_merge [Finite α] [Finite β] [DecidableEq β] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → β) (n : ℕ) :
    (iidSequence n μ).map (fun l b ↦ (l.map g).count b) = multinom (μ.map g) n := by
  have h (l : List α) : sequence (l.map fun a ↦ dirac (g a)) = dirac (l.map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, sequence_cons, ih]; rand_norm; rfl
  have := multinom_recolour μ (fun a ↦ dirac (g a)) n
  simp only [h, dirac_bind'] at this
  rw [← bind_dirac', ← bind_dirac', this]

end MeasureTheory.Measure
