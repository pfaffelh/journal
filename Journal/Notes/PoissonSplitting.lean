/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Journal.Notes.RandDoUnbundled

/-!
# Splitting, thinning and sums of Poisson distributions

Material for step 7 of `DiscreteProbabilityRoadmap.md`. Colour each of `N ~ Po(r)` balls `true` with
probability `q`. Then the numbers of `true` and `false` balls are independent, with distributions
`Po(r * q)` and `Po(r * (1 - q))` (`poisson_split`). Thinning (`poisson_thin`) is the first
coordinate, and the sum of independent Poisson random variables (`poisson_add`) is the total number
of balls. No characteristic functions are used.
-/

open MeasureTheory ProbabilityTheory Measure unitInterval
open scoped ENNReal NNReal Nat

namespace MeasureTheory.Measure

/-- The masses in `poisson_split`. -/
lemma poisson_mul_binom_mass (r : ℝ≥0) (q : I) (j k : ℕ) :
    poissonMeasure r {j + k} * binom q (j + k) {j} =
      poissonMeasure (r * toNNReal q) {j} * poissonMeasure (r * toNNReal (σ q)) {k} := by
  have hq : (0 : ℝ) ≤ q := q.2.1
  have hq' : (0 : ℝ) ≤ σ q := (σ q).2.1
  have hc : ((j + k).choose j : ℝ≥0∞) = ENNReal.ofReal ((j + k).choose j : ℝ) := by simp
  rw [binom_formula, Nat.add_sub_cancel_left, poissonMeasure_singleton, poissonMeasure_singleton,
    poissonMeasure_singleton, hc, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_pow hq',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : ((r * toNNReal q : ℝ≥0) : ℝ) = r * q := rfl
  have h2 : ((r * toNNReal (σ q) : ℝ≥0) : ℝ) = r * σ q := rfl
  have he : Real.exp (-r) = Real.exp (-(r * q)) * Real.exp (-(r * σ q)) := by
    rw [← Real.exp_add, unitInterval.coe_symm_eq]; congr 1; ring
  have hf : ((j + k)! : ℝ) = (j + k).choose j * j ! * k ! := by
    rw [Nat.choose_symm_add]; exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j k).symm
  have hne : ((j + k).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right j k)).ne'
  rw [h1, h2, he, hf]
  field_simp
  ring

/-- Colour each of `N ~ Po(r)` balls `true` with probability `q`: the numbers of `true` and `false`
balls are independent and Poisson. -/
theorem poisson_split (r : ℝ≥0) (q : I) :
    (do_rand
      let N ← poissonMeasure r
      let X ← binom q N
      return (X, N - X) : Measure (ℕ × ℕ)) =
    (do_rand
      let X ← poissonMeasure (r * toNNReal q)
      let Y ← poissonMeasure (r * toNNReal (σ q))
      return (X, Y) : Measure (ℕ × ℕ)) := by
  rw [ext_iff_singleton]
  rintro ⟨j, k⟩
  have h (N : ℕ) : ((binom q N).bind fun X ↦ dirac (X, N - X)) {(j, k)} =
      if N - j = k then binom q N {j} else 0 := by
    rw [bind_apply_singleton, tsum_eq_single j]
    · by_cases hN : N - j = k <;> simp [hN]
    · intro x hx; simp [hx]
  have h' (X : ℕ) : ((poissonMeasure (r * toNNReal (σ q))).bind fun Y ↦ dirac (X, Y)) {(j, k)} =
      if X = j then poissonMeasure (r * toNNReal (σ q)) {k} else 0 := by
    rw [bind_apply_singleton, tsum_eq_single k]
    · by_cases hX : X = j <;> simp [hX]
    · intro y hy; simp [hy]
  rw [bind_apply_singleton, bind_apply_singleton]
  simp_rw [h, h']
  rw [tsum_eq_single (j + k), tsum_eq_single j]
  · simpa using poisson_mul_binom_mass r q j k
  · intro x hx; simp [hx]
  · intro N hN
    by_cases hk : N - j = k
    · have : N < j := by omega
      simp [hk, binom_eq_zero_of_gt q this]
    · simp [hk]

/-- The numbers of successes and failures add up to the number of trials. -/
lemma binom_bind_total (q : I) (N : ℕ) :
    ((binom q N).bind fun X ↦ dirac (X + (N - X))) = dirac N := by
  rw [← bind_const' (binom q N) (dirac N), ext_iff_singleton]
  intro m
  rw [bind_apply_singleton, bind_apply_singleton]
  refine tsum_congr fun x ↦ ?_
  rcases le_or_gt x N with hx | hx
  · rw [Nat.add_sub_cancel' hx]
  · simp [binom_eq_zero_of_gt q hx]

/-- Thinning: of `N ~ Po(r)` balls, each is kept with probability `q`. -/
theorem poisson_thin (r : ℝ≥0) (q : I) :
    (do_rand let N ← poissonMeasure r; binom q N : Measure ℕ) =
      poissonMeasure (r * toNNReal q) := by
  have h := congrArg (map Prod.fst) (poisson_split r q)
  simpa only [map_eq_bind, bind_bind', dirac_bind', bind_dirac, bind_const'] using h

/-- The sum of independent Poisson random variables is Poisson: colour the balls of `Po(a + b)`. -/
theorem poisson_add (a b : ℝ≥0) :
    (do_rand let X ← poissonMeasure a; let Y ← poissonMeasure b; return X + Y) =
      poissonMeasure (a + b) := by
  rcases eq_or_ne (a + b) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h0
    have hz : poissonMeasure 0 = dirac 0 := by
      rw [ext_iff_singleton]; intro n
      rw [poissonMeasure_singleton]
      cases n <;> simp
    simp [hz]
  · let q : I := ⟨(a / (a + b) : ℝ≥0), NNReal.coe_nonneg _,
      by exact_mod_cast div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le⟩
    have ha : (a + b) * toNNReal q = a := by
      have : toNNReal q = a / (a + b) := rfl
      rw [this, mul_div_cancel₀ _ h0]
    have hb : (a + b) * toNNReal (σ q) = b := by
      have h1 : toNNReal q + toNNReal (σ q) = 1 := by
        ext; simp
      have h2 := congrArg ((a + b) * ·) h1
      simp only [mul_add, mul_one, ha] at h2
      exact add_left_cancel h2
    have h := poisson_split (a + b) q
    rw [ha, hb] at h
    have h := congrArg (map fun z : ℕ × ℕ ↦ z.1 + z.2) h
    simp only [map_eq_bind, bind_bind', dirac_bind'] at h
    rw [← h]
    simp_rw [binom_bind_total, bind_dirac]

end MeasureTheory.Measure
