/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/

import Journal.Notes.DiscreteMeasure.Binomial

/-!
# DiscreteMeasure: sums and thinning of binomial distributions

* `binom_add`: the sum of independent `binom p n` and `binom p m` is `binom p (n + m)`.
* `binom_thin`: thinning, i.e. keeping each of `X ~ binom p n` successes with probability `q`,
  gives `binom (p * q) n`.

On the way: `bind_const_of_hasSum` (an experiment of mass `1` whose result is thrown away changes
nothing), `binom_one` and `coin_bind_binom` (a coin `p`, then on heads a coin `q`, is a coin
`p * q`). The proofs are monadic: induction on `n`, `monad_norm`, and `bind_comm` to swap two
independent draws.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace MeasureTheory

namespace DiscreteMeasure

/-- The sum of independent binomials with the same `p` is binomial. -/
lemma binom_add (p : unitInterval) (n m : ℕ) :
    (do let X ← binom p n; let Y ← binom p m; return X + Y) = binom p (n + m) := by
  induction n with
  | zero =>
    simp only [monad_norm, binom_zero]
    simp only [show (HAdd.hAdd 0 : ℕ → ℕ) = id from funext Nat.zero_add, id_eq]
    exact _root_.bind_pure _
  | succ n ih =>
    rw [Nat.add_right_comm, binom_succ, binom_succ, ← ih]
    simp only [monad_norm, add_assoc]

/-- An experiment of mass `1` whose result is thrown away changes nothing. -/
lemma bind_const_of_hasSum {α β : Type*} {μ : DiscreteMeasure α} (hμ : HasSum μ 1) (ν : DiscreteMeasure β) :
    μ.bind (fun _ => ν) = ν := by
  ext x
  rw [bind_apply, ENNReal.tsum_mul_right, hμ.tsum_eq, one_mul]

/-- One flip, as a number. -/
lemma binom_one (q : unitInterval) : binom q 1 = (do let D ← coin q; return D.toNat) := by
  simp [binom_succ, monad_norm]

/-- A coin `p`, and then on heads a coin `q`: a coin `p * q`. -/
lemma coin_bind_binom (p q : unitInterval) :
    (do let C ← coin p; binom q C.toNat) = (do let B ← coin (p * q); return B.toNat) := by
  rw [← twoCoins_and_eq_coin]
  simp only [monad_norm]
  congr 1
  funext C
  cases C
  · simp only [Function.comp_apply, monad_norm, Bool.false_and, Bool.toNat_false, binom_zero]
    exact (bind_const_of_hasSum (hasSum_coin q) _).symm
  · simp [binom_one, monad_norm]

/-- Thinning: of `X ~ binom p n` successes each is kept with probability `q`; what is kept is
`binom (p * q) n`. -/
theorem binom_thin (p q : unitInterval) (n : ℕ) :
    (do let X ← binom p n; binom q X) = binom (p * q) n := by
  induction n with
  | zero => simp [monad_norm]
  | succ n ih =>
    rw [binom_succ (p * q), ← ih, binom_succ p]
    have h1 : (do let X ← coin (p * q); let Y ← (do let X ← binom p n; binom q X); DiscreteMeasure.pure (X.toNat + Y))
        = (do let U ← (do let B ← coin (p * q); return B.toNat); let Y ← (do let X ← binom p n; binom q X); return U + Y) := by
      simp only [monad_norm]
    rw [h1, ← coin_bind_binom]
    simp only [monad_norm]
    congr 1
    funext C
    -- the two independent draws in the other order, then the sum of two binomials
    rw [show (do let U ← binom q C.toNat; let x ← binom p n; let Y ← binom q x; Pure.pure (U + Y) : DiscreteMeasure ℕ)
        = (do let x ← binom p n; let U ← binom q C.toNat; let Y ← binom q x; Pure.pure (U + Y)) from bind_comm _ _ _]
    congr 1
    funext x
    exact (binom_add q C.toNat x).symm

end DiscreteMeasure

end MeasureTheory
