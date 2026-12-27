/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Journal.Notes.RandDoUnbundled

/-!
# Mathlib's binomial distribution as an experiment

Material for step 7 of `DiscreteProbabilityRoadmap.md`. Mathlib defines `Bin(n, p)` as the
cardinality of a random set. It agrees with the recursively defined `binom p n`
(`binomial_eq_binom`), so the recursion, sums and thinning hold for `Bin(n, p)`.
-/

open MeasureTheory ProbabilityTheory Measure unitInterval
open scoped ENNReal NNReal DiscreteFallback

namespace ProbabilityTheory

theorem binomial_eq_binom (n : ℕ) (p : I) : Bin(n, p) = binom p n := by
  rw [ext_iff_singleton]
  intro k
  have hp : (0 : ℝ) ≤ p := p.2.1
  have hp' : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  rw [binomial_singleton, binom_formula, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp, ENNReal.ofReal_pow hp',
    ENNReal.ofReal_natCast, unitInterval.coe_symm_eq]
  ring

/-- One more trial. -/
theorem binomial_succ (n : ℕ) (p : I) :
    Bin(n + 1, p) = do_rand let X ← coin p; let Y ← Bin(n, p); return X.toNat + Y := by
  simp_rw [binomial_eq_binom]; exact binom_succ p n

/-- `Bin(n, p)` counts the successes in `n` independent trials. -/
theorem binomial_eq_count_true (n : ℕ) (p : I) :
    Bin(n, p) = (iidSequence n (coin p)).map (List.count true) := by
  rw [binomial_eq_binom, binom_eq_count_true]

/-- The sum of independent binomial random variables with the same `p` is binomial. -/
theorem binomial_add (n m : ℕ) (p : I) :
    (do_rand let X ← Bin(n, p); let Y ← Bin(m, p); return X + Y) = Bin(n + m, p) := by
  simp_rw [binomial_eq_binom]; exact binom_add p n m

/-- Thinning: of the successes in `n` trials, each is kept with probability `q`. -/
theorem binomial_thin (n : ℕ) (p q : I) :
    (do_rand let X ← Bin(n, p); Bin(X, q) : Measure ℕ) = Bin(n, p * q) := by
  simp_rw [binomial_eq_binom]; exact binom_thin p q n

end ProbabilityTheory
