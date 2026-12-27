/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Journal.Notes.RandDoUnbundled

/-!
# The negative binomial distribution

Material for step 7 of `DiscreteProbabilityRoadmap.md`: the number of failures before the `r`-th
success is a sum of `r` independent geometric random variables. The formula for the masses is
`negBinom_formula`.
-/

open MeasureTheory ProbabilityTheory Measure Function unitInterval
open scoped ENNReal NNReal
namespace MeasureTheory.Measure

/-- The first success: perform one trial, and on failure start again. -/
theorem geometricMeasure_eq_bind_coin {p : I} (hp : p ≠ 0) : geometricMeasure p =
    (coin p).bind fun x ↦ bif x then dirac 0 else (geometricMeasure p).map (1 + ·) := by
  have hg (n : ℕ) : geometricMeasure p {n} = ENNReal.ofReal (σ p) ^ n * ENNReal.ofReal p := by
    rw [geometricMeasure_singleton hp, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 p.2.2) _),
      ENNReal.ofReal_pow (sub_nonneg.2 p.2.2)]; rfl
  rw [Measure.ext_iff_singleton]
  intro n
  rw [Measure.bind_apply_singleton, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, Measure.coin_apply_true,
    Measure.coin_apply_false, map_apply .of_discrete (measurableSet_singleton _)]
  cases n with
  | zero =>
    have : (fun x : ℕ ↦ 1 + x) ⁻¹' {0} = ∅ := by ext x; simp
    simp [hg, this]
  | succ n =>
    have : (fun x : ℕ ↦ 1 + x) ⁻¹' {n + 1} = {n} := by ext x; simp; omega
    rw [this, hg, hg]; simp [pow_succ]; ring

/-- Failures before the `r`-th success in independent trials with success probability `p`. -/
noncomputable def negBinom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | r + 1 => do_rand
    let X ← geometricMeasure p
    let Y ← negBinom p r
    return X + Y

instance (p : I) (r : ℕ) : IsProbabilityMeasure (negBinom p r) := by
  induction r with
  | zero => rw [negBinom]; infer_instance
  | succ r ih => rw [negBinom]; infer_instance

theorem negBinom_add (p : I) (r s : ℕ) :
    (do_rand let X ← negBinom p r; let Y ← negBinom p s; return X + Y) = negBinom p (r + s) := by
  induction r with
  | zero => simp [negBinom]
  | succ r ih =>
    rw [Nat.add_right_comm, negBinom, negBinom, ← ih]
    rand_norm
    simp only [add_assoc]

lemma add_apply_singleton (μ ν : Measure ℕ) (k : ℕ) :
    (do_rand let X ← μ; let Y ← ν; return X + Y : Measure ℕ) {k} =
      ∑ x ∈ Finset.range (k + 1), μ {x} * ν {k - x} := by
  rw [bind_apply_singleton, tsum_eq_sum (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx : x ≤ k := by simpa [Nat.lt_succ_iff] using hx
    rw [bind_apply_singleton, tsum_eq_single (k - x)]
    · simp [Nat.add_sub_cancel' hx]
    · intro y hy
      have : x + y ≠ k := by omega
      simp [this]
  · intro x hx
    have hx : k < x := by simpa [Nat.lt_succ_iff] using hx
    rw [bind_apply_singleton]
    have (y : ℕ) : x + y ≠ k := by omega
    simp [this]

theorem negBinom_formula {p : I} (hp : p ≠ 0) (r k : ℕ) :
    negBinom p (r + 1) {k} =
      (k + r).choose r * ENNReal.ofReal p ^ (r + 1) * ENNReal.ofReal (σ p) ^ k := by
  have hg (n : ℕ) : geometricMeasure p {n} = ENNReal.ofReal p * ENNReal.ofReal (σ p) ^ n := by
    rw [geometricMeasure_singleton hp, mul_comm, ENNReal.ofReal_mul p.2.1,
      ENNReal.ofReal_pow (sub_nonneg.2 p.2.2)]
    rfl
  induction r generalizing k with
  | zero =>
    have : negBinom p 1 = geometricMeasure p := by simp [negBinom]
    rw [zero_add, this, hg]; simp
  | succ r ih =>
    rw [negBinom, add_apply_singleton]
    have h : ∀ x ∈ Finset.range (k + 1), geometricMeasure p {x} * negBinom p (r + 1) {k - x} =
        ((k - x + r).choose r : ℝ≥0∞) *
          (ENNReal.ofReal p ^ (r + 2) * ENNReal.ofReal (σ p) ^ k) := by
      intro x hx
      have hx : x ≤ k := by simpa [Nat.lt_succ_iff] using hx
      rw [hg, ih]
      have hk : ENNReal.ofReal (σ p) ^ k =
          ENNReal.ofReal (σ p) ^ x * ENNReal.ofReal (σ p) ^ (k - x) := by
        rw [← pow_add, Nat.add_sub_cancel' hx]
      rw [hk]; ring
    have hs : ∑ x ∈ Finset.range (k + 1), (k - x + r).choose r = (k + r + 1).choose (r + 1) := by
      rw [← Nat.sum_range_add_choose, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx : x ≤ k := by simpa [Nat.lt_succ_iff] using hx
      congr 2
      omega
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Nat.cast_sum, hs, ← add_assoc k r 1]
    ring
/-! ### Counting trials instead of failures

`geometricMeasure p` and `negBinom p r` count the failures before the first and the `r`-th success.
The number of trials up to and including this success is larger by `1` and by `r`. -/

/-- The number of trials up to and including the first success. -/
noncomputable def geometricTrials (p : I) : Measure ℕ := (geometricMeasure p).map (· + 1)

instance (p : I) : IsProbabilityMeasure (geometricTrials p) := by
  rw [geometricTrials]; infer_instance

lemma geometricTrials_apply_zero (p : I) : geometricTrials p {0} = 0 := by
  rw [geometricTrials, map_apply .of_discrete (measurableSet_singleton _)]
  have : (fun x : ℕ ↦ x + 1) ⁻¹' {0} = ∅ := by ext x; simp
  simp [this]

lemma geometricTrials_apply_succ {p : I} (hp : p ≠ 0) (k : ℕ) :
    geometricTrials p {k + 1} = ENNReal.ofReal ((1 - p) ^ k * p) := by
  rw [geometricTrials, map_apply .of_discrete (measurableSet_singleton _)]
  have : (fun x : ℕ ↦ x + 1) ⁻¹' {k + 1} = {k} := by ext x; simp
  rw [this, geometricMeasure_singleton hp]

/-- Perform one trial, stop on success, and on failure start again. -/
theorem geometricTrials_eq_bind_coin {p : I} (hp : p ≠ 0) : geometricTrials p =
    (coin p).bind fun x ↦ bif x then dirac 1 else (geometricTrials p).map (1 + ·) := by
  conv_lhs => rw [geometricTrials, geometricMeasure_eq_bind_coin hp]
  rw [geometricTrials, map_bind']
  refine bind_congr_fun fun x ↦ ?_
  cases x
  · simp only [Bool.cond_false]
    rw [map_map .of_discrete .of_discrete, map_map .of_discrete .of_discrete]
    rfl
  · simp

/-- The number of trials up to and including the `r`-th success. -/
noncomputable def negBinomTrials (p : I) (r : ℕ) : Measure ℕ := (negBinom p r).map (· + r)

lemma negBinomTrials_zero (p : I) : negBinomTrials p 0 = dirac 0 := by
  simp [negBinomTrials, negBinom]

theorem negBinomTrials_succ (p : I) (r : ℕ) :
    negBinomTrials p (r + 1) =
      do_rand let X ← geometricTrials p; let Y ← negBinomTrials p r; return X + Y := by
  rw [negBinomTrials, negBinomTrials, geometricTrials, negBinom]
  rand_norm
  refine bind_congr_fun fun X ↦ bind_congr_fun fun Y ↦ ?_
  congr 1
  omega

end MeasureTheory.Measure
