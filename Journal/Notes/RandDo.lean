/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
import Mathlib

/-!
# `do_rand`: do-notation directly on `Measure`

This file ports `Journal/Notes/DiscreteMeasure/` from the type `DiscreteMeasure α` to plain
`Measure α`. Since lean4#13801, `Lean.Elab.Do.elabDoWith` takes custom `DoOps`, so we get
`do`-notation for `Measure` without a `Monad` instance (which `Measure` cannot have because of its
`[MeasurableSpace α]` argument):

* `do_rand` elaborates `return x` to `Measure.dirac x` and `let x ← μ; k x` to `μ.bind k`.
* On spaces with `DiscreteMeasurableSpace`, the Giry monad laws (`dirac_bind`, `bind_bind`, ...)
  hold without measurability side conditions; `rand_norm` uses them to normalise `do_rand` blocks.
* `bind_apply_singleton` (countable spaces) and `bind_comm'` replace the weight computations of
  `DiscreteMeasure`.

## Contents

* Monad laws; `discreteMeasure w := sum fun a => w a • dirac a`; the general form
  `sum fun i => w i • dirac (x i)` is the pushforward `(discreteMeasure w).map x`
  (`map_discreteMeasure`, `discreteMeasure_bind_dirac`); `IsDiscreteMeasure`; bridges to
  Mathlib's `poissonMeasure`, `geometricMeasure`, `uniformOfFinset`.
* Bernoulli: `coin p := bernoulliMeasure true false p` (Mathlib), `coin_not`,
  `twoCoins_and_eq_coin`, `twoCoins_or_eq_coin`, `sequence_coin`.
* `sequence`, `iidSequence` and their point masses. `List α` has no `MeasurableSpace` instance in
  Mathlib; the scoped fallback `DiscreteFallback.instMeasurableSpace` gives it `⊤`.
* `binom` (by `do_rand`), `binom_eq_count_true`, `binom_formula`.
* `binom_add`, `coin_bind_binom`, `binom_thin`.
* `multinom` and `multinom_eq_count`.
* Mathlib's `Measure.uniformOfFinset`, and `hypergeometric` by `do_rand` with `hypergeometric_apply`.
-/

section DoRandNotation

open Lean Lean.Parser Lean.Meta Lean.Elab Lean.Elab.Do Lean.Elab.Term

set_option backward.do.legacy false

/-- The `DoOps` for `do_rand`: `pure := Measure.dirac`, `bind := Measure.bind`. -/
meta def MeasureTheory.Measure.randOps : DoOps := { DoOps.default with
  mkPureApp _ e := do
    let eStx ← Term.exprToSyntax e
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.dirac $eStx)) none
  mkBindApp _ _ e k := do
    let eStx ← Term.exprToSyntax e
    let kStx ← Term.exprToSyntax k
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.bind $eStx $kStx)) none
  isPureApp? e :=
    if e.isAppOfArity ``MeasureTheory.Measure.dirac 3 then some e.appArg! else none
  splitMonadApp? type := do
    let type ← whnfR type.consumeMData
    unless type.isAppOfArity ``MeasureTheory.Measure 2 do return none
    let resultType := type.getAppArgs[0]!
    let u ← getDecLevel resultType
    return some ({ m := type.getAppFn, u := u.normalize, v := u.normalize }, resultType)
  mkMonadApp α := do
    let m ← Term.exprToSyntax (← read).monadInfo.m
    Term.elabTermEnsuringType (← `($m $(← Term.exprToSyntax α))) none }

/-- `do_rand` is `do`-notation for `Measure`, with `return = dirac` and `← = Measure.bind`. -/
syntax (name := doRand) "do_rand " doSeq : term

@[term_elab doRand] meta def elabDoRand : Term.TermElab := fun stx et? => do
  let `(do_rand $doSeq) := stx | throwUnsupportedSyntax
  elabDoWith MeasureTheory.Measure.randOps doSeq et?

end DoRandNotation

namespace DiscreteFallback

/-- Fallback: a type without any `MeasurableSpace` instance gets the discrete σ-algebra `⊤`
(and then `DiscreteMeasurableSpace` from Mathlib). Types with an instance (`ℝ`, `α → ℕ`, ...)
keep theirs. Activate with `open scoped DiscreteFallback`. -/
scoped instance (priority := 10) instMeasurableSpace {α : Type*} : MeasurableSpace α := ⊤

end DiscreteFallback

open scoped DiscreteFallback

open MeasureTheory ProbabilityTheory Measure Function unitInterval
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-! ## Monad laws on discrete spaces -/

section laws

variable [DiscreteMeasurableSpace α]

@[simp]
lemma dirac_bind' (a : α) (f : α → Measure β) : (dirac a).bind f = f a :=
  dirac_bind .of_discrete a

lemma bind_bind' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → Measure β) (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g :=
  bind_bind .of_discrete .of_discrete

lemma bind_dirac' (μ : Measure α) (f : α → β) : μ.bind (fun a => dirac (f a)) = μ.map f :=
  bind_dirac_eq_map μ .of_discrete

lemma map_eq_bind (μ : Measure α) (f : α → β) : μ.map f = μ.bind (fun a => dirac (f a)) :=
  (bind_dirac' μ f).symm

lemma map_bind' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → Measure β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g :=
  map_bind .of_discrete .of_discrete

lemma bind_map' [DiscreteMeasurableSpace β] (μ : Measure α) (f : α → β) (g : β → Measure γ) :
    (μ.map f).bind g = μ.bind fun a => g (f a) :=
  bind_map .of_discrete .of_discrete

@[simp]
lemma map_dirac'' (a : α) (f : α → β) : (dirac a).map f = dirac (f a) :=
  map_dirac' .of_discrete a

omit [DiscreteMeasurableSpace α] in
/-- An experiment of mass `1` whose result is thrown away changes nothing. -/
@[simp]
lemma bind_const' (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) :
    μ.bind (fun _ => ν) = ν := by
  simp [bind_const]

instance isProbabilityMeasure_bind' (μ : Measure α) [IsProbabilityMeasure μ] (f : α → Measure β)
    [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  isProbabilityMeasure_bind .of_discrete (ae_of_all _ inferInstance)

end laws

lemma bind_congr_fun {μ : Measure α} {f g : α → Measure β} (h : ∀ a, f a = g a) :
    μ.bind f = μ.bind g :=
  congrArg _ (funext h)

/-- Normal form for `do_rand`-blocks: re-associate binds, eliminate `dirac`s. -/
macro "rand_norm" : tactic =>
  `(tactic| simp only [bind_bind', dirac_bind', bind_dirac, map_eq_bind])

section apply

variable [Countable α] [MeasurableSingletonClass α]

/-- The fundamental formula: evaluating a `bind` at a point is a countable sum. -/
lemma bind_apply_singleton [MeasurableSingletonClass β] (μ : Measure α) (f : α → Measure β) (b : β) :
    μ.bind f {b} = ∑' a, μ {a} * f a {b} := by
  rw [bind_apply (measurableSet_singleton b) .of_discrete, lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _

lemma bind_apply_eq_tsum (μ : Measure α) (f : α → Measure β) {s : Set β}
    (hs : MeasurableSet s) : μ.bind f s = ∑' a, μ {a} * f a s := by
  rw [bind_apply hs .of_discrete, lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _

variable [Countable β] [MeasurableSingletonClass β]

/-- Two independent draws can be swapped. -/
lemma bind_comm' [MeasurableSingletonClass γ] [Countable γ] (μ : Measure α) (ν : Measure β)
    (f : α → β → Measure γ) :
    (μ.bind fun a => ν.bind (f a)) = ν.bind fun b => μ.bind fun a => f a b := by
  rw [ext_iff_singleton]
  intro c
  simp_rw [bind_apply_singleton, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

end apply

/-! ## Discrete measures -/

section discreteMeasure

/-- The discrete measure with weights `weight`. The general form `sum fun i ↦ w i • dirac (x i)`
is the pushforward `(discreteMeasure w).map x`, see `map_discreteMeasure`. -/
noncomputable def discreteMeasure (weight : α → ℝ≥0∞) : Measure α :=
  sum fun a => weight a • dirac a

lemma discreteMeasure_apply (w : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    discreteMeasure w s = ∑' a, s.indicator w a := by
  rw [discreteMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun a => ?_
  simp only [smul_apply, dirac_apply' _ hs, smul_eq_mul]
  by_cases h : a ∈ s <;> simp [h]

lemma discreteMeasure_univ (w : α → ℝ≥0∞) : discreteMeasure w Set.univ = ∑' a, w a := by
  simp [discreteMeasure_apply _ .univ]

lemma isProbabilityMeasure_discreteMeasure_iff (w : α → ℝ≥0∞) :
    IsProbabilityMeasure (discreteMeasure w) ↔ ∑' a, w a = 1 := by
  rw [isProbabilityMeasure_iff, discreteMeasure_univ]

/-- The general form `sum fun i ↦ w i • dirac (x i)` is a pushforward. -/
lemma map_discreteMeasure {ι : Type*} [MeasurableSpace ι] (w : ι → ℝ≥0∞) {x : ι → α}
    (hx : Measurable x) : (discreteMeasure w).map x = sum fun i => w i • dirac (x i) := by
  rw [discreteMeasure, map_sum hx.aemeasurable]
  refine congrArg _ (funext fun i => ?_)
  rw [Measure.map_smul _ hx.aemeasurable, map_dirac' hx]

/-- ... and monadically: draw `i`, return `x i`. (`do_rand` needs `ι` and `α` in the same
universe, like `do` for a `Monad`; hence the explicit `bind` here.) -/
lemma discreteMeasure_bind_dirac {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (w : ι → ℝ≥0∞) (x : ι → α) :
    (discreteMeasure w).bind (fun i => dirac (x i)) = sum fun i => w i • dirac (x i) := by
  rw [bind_dirac', map_discreteMeasure _ .of_discrete]

lemma bind_discreteMeasure [DiscreteMeasurableSpace α] (w : α → ℝ≥0∞) (f : α → Measure β) :
    (discreteMeasure w).bind f = sum fun a => w a • f a := by
  rw [discreteMeasure, bind_sum _ _ .of_discrete]
  refine congrArg _ (funext fun a => ?_)
  rw [bind_smul _ _ .of_discrete, dirac_bind']

/-- A `Finset`-sum of diracs is a discrete measure. -/
lemma finset_sum_smul_dirac (s : Finset α) (w : α → ℝ≥0∞) :
    ∑ a ∈ s, w a • dirac a = discreteMeasure ((s : Set α).indicator w) := by
  classical
  ext t ht
  rw [discreteMeasure_apply _ ht, FunLike.coe_sum, Finset.sum_apply, Set.indicator_indicator,
    tsum_eq_sum (s := s) (fun b hb => by simp [hb])]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : a ∈ t <;> simp [dirac_apply' _ ht, h, ha]

variable [MeasurableSingletonClass α]

@[simp]
lemma discreteMeasure_apply_singleton (w : α → ℝ≥0∞) (a : α) : discreteMeasure w {a} = w a :=
  sum_smul_dirac_singleton

/-- The weights are determined by the measure. Without `MeasurableSingletonClass` this fails
(e.g. `dirac true = dirac false` for `⊥` on `Bool`). -/
lemma discreteMeasure_inj {w v : α → ℝ≥0∞} : discreteMeasure w = discreteMeasure v ↔ w = v := by
  refine ⟨fun h => funext fun a => ?_, fun h => h ▸ rfl⟩
  simpa using congrArg (· {a}) h

/-- On a countable space, every measure is discrete. -/
@[simp]
lemma discreteMeasure_self [Countable α] (μ : Measure α) : discreteMeasure (fun a => μ {a}) = μ :=
  sum_smul_dirac μ

lemma lintegral_discreteMeasure (w : α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂discreteMeasure w = ∑' a, w a * f a := by
  simp [discreteMeasure, lintegral_sum_measure]

/-- David Ledvinka's class. With `MeasurableSingletonClass`, the weights are `μ {a}`. -/
class IsDiscreteMeasure (μ : Measure α) : Prop where
  exists_eq_discreteMeasure : ∃ w : α → ℝ≥0∞, μ = discreteMeasure w

lemma IsDiscreteMeasure.eq {μ : Measure α} [IsDiscreteMeasure μ] :
    discreteMeasure (fun a => μ {a}) = μ := by
  obtain ⟨w, rfl⟩ := IsDiscreteMeasure.exists_eq_discreteMeasure (μ := μ)
  simp

instance (w : α → ℝ≥0∞) : IsDiscreteMeasure (discreteMeasure w) := ⟨⟨w, rfl⟩⟩

instance [Countable α] (μ : Measure α) : IsDiscreteMeasure μ := ⟨⟨_, (discreteMeasure_self μ).symm⟩⟩

end discreteMeasure

/-! ### Mathlib's distributions as `discreteMeasure` -/

section bridges

lemma _root_.ProbabilityTheory.poissonMeasure_eq_discreteMeasure (r : ℝ≥0) :
    poissonMeasure r =
      discreteMeasure fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) := rfl

lemma _root_.ProbabilityTheory.geometricMeasure_eq_discreteMeasure {p : I} (hp : p ≠ 0) :
    geometricMeasure p = discreteMeasure fun n => ENNReal.ofReal ((1 - p) ^ n * p) :=
  geometricMeasure_eq hp

lemma uniformOfFinset_eq_discreteMeasure (s : Finset α) :
    uniformOfFinset s = discreteMeasure ((s : Set α).indicator fun _ => (s.card : ℝ≥0∞)⁻¹) :=
  finset_sum_smul_dirac s _

end bridges


end MeasureTheory.Measure

/-! ## Bernoulli -/

namespace MeasureTheory.Measure

section coin

/-- A coin with success probability `p`; this is Mathlib's `Ber(true, false, p)`. -/
noncomputable def coin (p : I) : Measure Bool := bernoulliMeasure true false p

instance (p : I) : IsProbabilityMeasure (coin p) := by
  unfold coin; infer_instance

lemma _root_.unitInterval.ofReal_eq_toNNReal (p : I) : ENNReal.ofReal p = toNNReal p := by
  rw [ENNReal.ofReal]; congr 1; ext; simp [p.2.1]

@[simp]
lemma coin_apply_true (p : I) : coin p {true} = ENNReal.ofReal p := by
  classical
  rw [coin, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp [ofReal_eq_toNNReal]

@[simp]
lemma coin_apply_false (p : I) : coin p {false} = ENNReal.ofReal (σ p) := by
  classical
  rw [ofReal_eq_toNNReal, coin, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp

/-- Two probability measures on `Bool` agree if they agree at one point. -/
lemma Bool_ext {μ ν : Measure Bool} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : Bool)
    (h : μ {b} = ν {b}) : μ = ν := by
  have key (ρ : Measure Bool) [IsProbabilityMeasure ρ] : ρ {!b} = 1 - ρ {b} := by
    have : ρ {b} + ρ {!b} = 1 := by
      rw [← measure_univ (μ := ρ), ← measure_union (by cases b <;> simp) (measurableSet_singleton _)]
      congr 1; ext c; cases b <;> cases c <;> simp
    rw [← this, ENNReal.add_sub_cancel_left (measure_ne_top ρ _)]
  rw [ext_iff_singleton]
  intro c
  by_cases hc : c = b
  · rw [hc, h]
  · have : c = !b := by cases b <;> cases c <;> simp_all
    rw [this, key μ, key ν, h]

lemma coin_not (p : I) : (coin p).map not = coin (σ p) := by
  refine Bool_ext true ?_
  rw [map_apply .of_discrete (measurableSet_singleton _)]
  simp [show not ⁻¹' {true} = {false} by ext b; simp]

lemma lintegral_coin (p : I) (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂coin p = ENNReal.ofReal (σ p) * g false + ENNReal.ofReal p * g true := by
  rw [lintegral_fintype]
  simp [mul_comm, add_comm]

lemma twoCoins_and_eq_coin (p q : I) :
    (do_rand let X ← coin p; let Y ← coin q; return X && Y) = coin (p * q) := by
  refine Bool_ext true ?_
  simp [bind_apply_singleton, ENNReal.ofReal_mul p.2.1]

lemma twoCoins_or_eq_coin (p q : I) :
    (do_rand let X ← coin p; let Y ← coin q; return X || Y) = coin (σ (σ p * σ q)) := by
  refine Bool_ext false ?_
  simp [bind_apply_singleton, ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]

end coin

end MeasureTheory.Measure

/-! ## Sequences -/

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

section sequence

/-- Independent draws from a list of measures. -/
noncomputable def sequence : List (Measure α) → Measure (List α)
  | [] => dirac []
  | μ :: μs => do_rand
    let X ← μ
    let L ← sequence μs
    return X :: L

@[simp] lemma sequence_nil : sequence ([] : List (Measure α)) = dirac [] := rfl

lemma sequence_cons (μ : Measure α) (μs : List (Measure α)) :
    sequence (μ :: μs) = do_rand let X ← μ; let L ← sequence μs; return X :: L := rfl

lemma isProbabilityMeasure_sequence [DiscreteMeasurableSpace α] (μs : List (Measure α))
    (h : ∀ μ ∈ μs, IsProbabilityMeasure μ) : IsProbabilityMeasure (sequence μs) := by
  induction μs with
  | nil => rw [sequence_nil]; infer_instance
  | cons μ μs ih =>
    have := h μ (by simp)
    have := ih (fun ν hν => h ν (by simp [hν]))
    rw [sequence_cons]; infer_instance

variable [Countable α] [MeasurableSingletonClass α]

lemma sequence_cons_apply_cons (μ : Measure α) (μs : List (Measure α)) (a : α) (l : List α) :
    sequence (μ :: μs) {a :: l} = μ {a} * sequence μs {l} := by
  rw [sequence_cons, bind_apply_singleton, tsum_eq_single a]
  · rw [bind_apply_singleton, tsum_eq_single l]
    · simp
    · intro l' hl'; simp [hl']
  · intro a' ha'
    simp [bind_apply_singleton, ha']

lemma sequence_cons_apply_nil (μ : Measure α) (μs : List (Measure α)) :
    sequence (μ :: μs) {[]} = 0 := by
  simp [sequence_cons, bind_apply_singleton]

omit [Countable α] [MeasurableSingletonClass α] in
lemma sequence_nil_apply_cons (a : α) (l : List α) :
    sequence ([] : List (Measure α)) {a :: l} = 0 := by
  simp

lemma sequence_apply (μs : List (Measure α)) (l : List α) :
    sequence μs {l} =
      if l.length = μs.length then (List.zipWith (fun μ a => μ {a}) μs l).prod else 0 := by
  induction μs generalizing l with
  | nil => cases l <;> simp
  | cons μ μs ih =>
    cases l with
    | nil => simp [sequence_cons_apply_nil]
    | cons a l => simp [sequence_cons_apply_cons, ih]

lemma sequence_apply_of_length_ne (μs : List (Measure α)) {l : List α}
    (h : l.length ≠ μs.length) : sequence μs {l} = 0 := by
  simp [sequence_apply, h]

end sequence

section iidSequence

/-- `n` independent draws from `μ`. -/
noncomputable def iidSequence (n : ℕ) (μ : Measure α) : Measure (List α) :=
  sequence (List.replicate n μ)

@[simp] lemma iidSequence_zero (μ : Measure α) : iidSequence 0 μ = dirac [] := rfl

lemma iidSequence_succ (n : ℕ) (μ : Measure α) :
    iidSequence (n + 1) μ = do_rand let X ← μ; let L ← iidSequence n μ; return X :: L := rfl

instance [DiscreteMeasurableSpace α] (n : ℕ) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSequence n μ) := by
  induction n with
  | zero => rw [iidSequence_zero]; infer_instance
  | succ n ih => rw [iidSequence_succ]; infer_instance

variable [Countable α] [MeasurableSingletonClass α]

lemma iidSequence_apply_self (μ : Measure α) (l : List α) :
    iidSequence l.length μ {l} = (l.map fun a => μ {a}).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, iidSequence, List.replicate_succ, sequence_cons_apply_cons,
      ← iidSequence, ih]
    simp

lemma iidSequence_apply (n : ℕ) (μ : Measure α) (l : List α) :
    iidSequence n μ {l} = if l.length = n then (l.map fun a => μ {a}).prod else 0 := by
  split_ifs with h
  · rw [← h, iidSequence_apply_self]
  · exact sequence_apply_of_length_ne _ (by simpa using h)

end iidSequence

end MeasureTheory.Measure

namespace MeasureTheory.Measure

lemma sequence_coin (ps : List I) : (sequence (ps.map coin)).map List.and = coin ps.prod := by
  induction ps with
  | nil => simp [coin]
  | cons q ps ih =>
    rw [List.prod_cons, ← twoCoins_and_eq_coin, ← ih, List.map_cons, sequence_cons]
    rand_norm
    simp

end MeasureTheory.Measure

/-! ## Binomial -/

namespace MeasureTheory.Measure

section combinatorics

open Finset

-- #34702
lemma List.card_idxsOf_toFinset_eq_count {α : Type*} [BEq α] (l : List α) (a : α) :
    (l.idxsOf a).toFinset.card = l.count a := by
  rw [List.card_toFinset, List.Nodup.dedup List.nodup_idxsOf, List.length_idxsOf]

-- #34702
lemma List.count_ofFn_eq_card {α : Type*} [DecidableEq α] (n : ℕ) (f : Fin n → α) (a : α)
    [DecidablePred fun i ↦ f i = a] :
    List.count a (List.ofFn f) = Finset.card {i | f i = a} := by
  rw [← List.card_idxsOf_toFinset_eq_count]
  refine card_bij (fun b hb ↦ ⟨b, ?_⟩) (fun c hc ↦ ?_) (fun d hd1 hd2 hd3 ↦ ?_) (fun e he ↦ ?_)
  · aesop
  · simp only [List.mem_toFinset, List.mem_idxsOf_iff_getElem_sub_pos, Nat.zero_le, Nat.sub_zero,
    List.getElem_ofFn, beq_iff_eq, List.length_ofFn, true_and] at hc
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact Exists.elim hc fun a_1 a ↦ a
  · simp
  · aesop

-- #34702
/-- Maps `ι → Bool` are the same as `Finset ι`. -/
def Equiv.fnBool_finset {ι : Type*} [DecidableEq ι] [Fintype ι] : (ι → Bool) ≃ (Finset ι) where
  toFun := fun f ↦ Finset.univ.filter (f · = true)
  invFun := fun s i ↦ decide (i ∈ s)
  left_inv := fun l ↦ by simp
  right_inv := fun l ↦ by simp

-- #34702
lemma card_fnBool {ι : Type*} [DecidableEq ι] [Fintype ι] {k : ℕ} :
    #{ f : ι → Bool | #{i | f i} = k } = (univ : Finset ι).card.choose k := by
  rw [← card_powersetCard k (univ : Finset ι)]
  apply card_equiv (Equiv.fnBool_finset) (fun i ↦ ?_)
  simp [Equiv.fnBool_finset]

-- #34702
lemma card_listVector_card {k n : ℕ} :
    #{v : List.Vector Bool n | v.toList.count true = k} = n.choose k := by
  rw [← card_fin n, ← card_fnBool, card_fin n]
  apply card_equiv (Equiv.vectorEquivFin _ n) (fun v ↦ ?_)
  simp only [mem_filter, mem_univ, true_and, Equiv.vectorEquivFin, Equiv.coe_fn_mk]
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩ <;> rw [← h, ← List.count_ofFn_eq_card _ _ true] <;> congr <;>
  rw [← List.ofFn_get (l :=  v.toList)] <;> aesop

/-- The number of boolean lists of length `n` with exactly `k` trues is `n.choose k`. -/
lemma card_boolList_count {k n : ℕ} :
    ENat.card ↑({l : List Bool | l.length = n} ∩ {l | List.count true l = k}) = n.choose k := by
  have e1 : ↑({l : List Bool | l.length = n} ∩ {l | List.count true l = k}) ≃
      {v : List.Vector Bool n | v.toList.count true = k} :=
    { toFun := fun ⟨l, hl, hk⟩ => ⟨⟨l, hl⟩, hk⟩
      invFun := fun ⟨⟨l, hl⟩, hk⟩ => ⟨l, hl, hk⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  simp_rw [ENat.card_congr e1, ENat.card_eq_coe_fintype_card, Fintype.card_subtype,
    Set.mem_ofPred_eq, ← card_listVector_card]

lemma count_true_add_count_false (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

end combinatorics

section binom

/-- The binomial distribution, defined by `do_rand`. -/
noncomputable def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_rand
    let X ← coin p
    let Y ← binom p n
    return X.toNat + Y

@[simp] lemma binom_zero (p : I) : binom p 0 = dirac 0 := rfl

lemma binom_succ (p : I) (n : ℕ) :
    binom p (n + 1) = do_rand let X ← coin p; let Y ← binom p n; return X.toNat + Y := rfl

instance (p : I) (n : ℕ) : IsProbabilityMeasure (binom p n) := by
  induction n with
  | zero => rw [binom_zero]; infer_instance
  | succ n ih => rw [binom_succ]; infer_instance

theorem binom_eq_count_true (p : I) (n : ℕ) :
    binom p n = (iidSequence n (coin p)).map (List.count true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binom_succ, ih, iidSequence_succ]
    rand_norm
    refine bind_congr_fun fun X => bind_congr_fun fun L => ?_
    cases X <;> simp [add_comm]

lemma coin_list_prod (p : I) (l : List Bool) :
    (l.map fun a => coin p {a}).prod =
      ENNReal.ofReal p ^ l.count true * ENNReal.ofReal (σ p) ^ l.count false := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih, pow_succ] <;> ring

/-- The binomial formula. -/
theorem binom_formula (p : I) (n k : ℕ) :
    binom p n {k} = ENNReal.ofReal p ^ k * ENNReal.ofReal (σ p) ^ (n - k) * n.choose k := by
  rw [binom_eq_count_true, map_apply .of_discrete (measurableSet_singleton _),
    ← tsum_indicator_apply_singleton _ _ .of_discrete]
  have h (l : List Bool) : (List.count true ⁻¹' {k}).indicator
      (fun l => iidSequence n (coin p) {l}) l =
      ({l : List Bool | l.length = n} ∩ {l | List.count true l = k}).indicator
      (fun _ => ENNReal.ofReal p ^ k * ENNReal.ofReal (σ p) ^ (n - k)) l := by
    by_cases hk : l.count true = k <;> by_cases hn : l.length = n <;>
      simp [hk, hn, iidSequence_apply, coin_list_prod]
    subst hk hn
    rw [← count_true_add_count_false l, Nat.add_sub_cancel_left]
  simp_rw [h, ← tsum_subtype, ENNReal.tsum_const, card_boolList_count, mul_comm]
  rfl

lemma binom_eq_zero_of_gt (p : I) {n k : ℕ} (hk : n < k) : binom p n {k} = 0 := by
  simp [binom_formula, Nat.choose_eq_zero_of_lt hk]

end binom

/-! ## Sums and thinning of binomials -/

section thinning

/-- The sum of independent binomials with the same `p` is binomial. -/
lemma binom_add (p : I) (n m : ℕ) :
    (do_rand let X ← binom p n; let Y ← binom p m; return X + Y) = binom p (n + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_right_comm, binom_succ, binom_succ, ← ih]
    rand_norm
    simp only [add_assoc]

/-- One flip, as a number. -/
lemma binom_one (q : I) : binom q 1 = do_rand let D ← coin q; return D.toNat := by
  rw [binom_succ, binom_zero]; rand_norm; simp

/-- A coin `p`, and then on heads a coin `q`: a coin `p * q`. -/
lemma coin_bind_binom (p q : I) :
    (do_rand let C ← coin p; binom q C.toNat : Measure ℕ) = do_rand let B ← coin (p * q); return B.toNat := by
  rw [← twoCoins_and_eq_coin]
  rand_norm
  refine bind_congr_fun fun C => ?_
  cases C
  · simp only [Bool.toNat_false, binom_zero, Bool.false_and]
    rw [bind_const']
  · simp [binom_one]

/-- Thinning: of `X ~ binom p n` successes each is kept with probability `q`; what is kept is
`binom (p * q) n`. -/
theorem binom_thin (p q : I) (n : ℕ) :
    (do_rand let X : ℕ ← binom p n; binom q X) = binom (p * q) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : binom (p * q) (n + 1) = do_rand
        let U ← (do_rand let B ← coin (p * q); return B.toNat)
        let Y ← (do_rand let X : ℕ ← binom p n; binom q X)
        return U + Y := by
      rw [binom_succ, ← ih]; rand_norm
    rw [h1, ← coin_bind_binom, binom_succ]
    rand_norm
    refine bind_congr_fun fun C => ?_
    conv_rhs => rw [bind_comm']
    refine bind_congr_fun fun X => ?_
    exact (binom_add q C.toNat X).symm

end thinning

end MeasureTheory.Measure

/-! ## Multinomial -/

namespace MeasureTheory.Measure

section multinom

variable {α : Type*} [MeasurableSpace α] [DecidableEq α]

/-- The multinomial distribution: the counts of `n` independent draws from `μ`. -/
noncomputable def multinom (μ : Measure α) : ℕ → Measure (α → ℕ)
  | 0 => dirac 0
  | n + 1 => do_rand
    let X ← μ
    let Y ← multinom μ n
    return Y + Pi.single X 1

@[simp] lemma multinom_zero (μ : Measure α) : multinom μ 0 = dirac 0 := rfl

lemma multinom_succ (μ : Measure α) (n : ℕ) :
    multinom μ (n + 1) = do_rand let X ← μ; let Y ← multinom μ n; return Y + Pi.single X 1 := rfl

omit [MeasurableSpace α] in
private lemma count_cons_eq_add_single (X : α) (L : List α) :
    (fun a => (X :: L).count a) = (fun a => L.count a) + Pi.single X 1 := by
  funext a
  rw [Pi.add_apply, Pi.single_apply, List.count_cons]
  by_cases h : a = X
  · subst h; simp
  · simp [h, Ne.symm h]

variable [Finite α] [MeasurableSingletonClass α]

instance (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (multinom μ n) := by
  induction n with
  | zero => rw [multinom_zero]; infer_instance
  | succ n ih => rw [multinom_succ]; infer_instance

/-- The multinomial distribution is the law of the counts of an iid sample. -/
theorem multinom_eq_count (μ : Measure α) (n : ℕ) :
    multinom μ n = (iidSequence n μ).map (fun l a => l.count a) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [multinom_succ, ih, iidSequence_succ]
    rand_norm
    refine bind_congr_fun fun X => bind_congr_fun fun L => ?_
    rw [count_cons_eq_add_single]

end multinom

/-! ## Uniform distribution -/

section uniform

open Finset

variable {ι : Type*} [MeasurableSpace ι]

variable [MeasurableSingletonClass ι]

/-- Mathlib now has `Measure.uniformOfFinset`; we only add that it is a probability measure. -/
lemma isProbabilityMeasure_uniformOfFinset (s : Finset ι) (hs : s.Nonempty) :
    IsProbabilityMeasure (uniformOfFinset s) := by
  classical
  rw [isProbabilityMeasure_iff, uniformOfFinset_apply]
  simp [ENNReal.div_self, card_ne_zero.mpr hs]

end uniform

end MeasureTheory.Measure

/-! ## Hypergeometric distribution -/

section urn

open Finset

/-- An urn is a finite collection of balls of various colors. The colors are from a finite
type `ι`, and `card i` gives the number of balls of color `i`. -/
structure urn (ι : Type*) [Fintype ι] where
  card : ι → ℕ

variable {ι : Type*} [Fintype ι]

/-- Each ball in the urn is given by the pair `⟨color, index⟩` where `color : ι` is the
color and `index : Fin (u.card color)` identifies the ball within that color. -/
@[reducible] def urn.toSet (u : urn ι) : Type _ := Σ i : ι, Fin (u.card i)

instance (u : urn ι) : Fintype u.toSet := Sigma.instFintype

/-- The color of a ball. -/
def color {u : urn ι} (x : u.toSet) : ι := x.1

/-- The total number of balls equals the sum over all colors. -/
lemma card_toSet (u : urn ι) : Fintype.card u.toSet = ∑ i, u.card i := by
  unfold urn.toSet
  rw [Fintype.card_sigma]
  simp

/-- The set of `n`-element subsets of the urn (drawing `n` balls without replacement). -/
def urn.draw (u : urn ι) (n : ℕ) : Finset (Finset u.toSet) :=
  Finset.powersetCard n Finset.univ

lemma urn.draw_mem (u : urn ι) (n : ℕ) (s : Finset u.toSet) : s ∈ u.draw n ↔ #s = n := by simp [urn.draw]

/-- The number of `n`-element draws from an urn with `N` balls is `N.choose n`. -/
lemma draw_card (u : urn ι) (n : ℕ) :
    (u.draw n).card = (∑ i, u.card i).choose n := by
  rw [urn.draw, Finset.card_powersetCard, Finset.card_univ, card_toSet]

/-- The set of draws is nonempty when `n` does not exceed the total number of balls. -/
lemma draw_nonempty (u : urn ι) (n : ℕ) (hn : n ≤ ∑ i, u.card i) :
    (u.draw n).Nonempty := by
  rw [← Finset.card_pos, draw_card]
  exact Nat.choose_pos hn

instance (priority := low) draw_nonempty_subtype (u : urn ι) (n : ℕ)
    [h : Fact (n ≤ ∑ i, u.card i)] :
    Nonempty ↥(u.draw n) :=
  (draw_nonempty u n h.out).to_subtype

/-- For each color `i`, the set of `n i`-element subsets of balls of color `i`. -/
def urn.colResult [DecidableEq ι] (u : urn ι) (n : ι → ℕ) (i : ι) : Finset (Finset (Fin (u.card i))) :=
  Finset.powersetCard (n i) Finset.univ

lemma urn.colResult_mem [DecidableEq ι] (u : urn ι) (n : ι → ℕ) (i : ι) (s :  (Finset (Fin (u.card i)))) : s ∈ urn.colResult u n i ↔ s.card = n i := by
  simp [urn.colResult]

/-- A colored draw: independently choose `n i` balls of each color `i`.
This is a `piFinset` of per-color draws. -/
def urn.result [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    Finset (∀ i, Finset (Fin (u.card i))) :=
  Fintype.piFinset (u.colResult n)

lemma urn.result_mem [DecidableEq ι] (u : urn ι) (n : ι → ℕ) (s : (i : ι) → Finset (Fin (u.card i))) : s ∈ urn.result u n ↔ ∀ i, #(s i) = n i := by
  simp_rw [result, Fintype.mem_piFinset, urn.colResult_mem]

-- Helper: extract balls of a given color from a draw
noncomputable def extractColor [DecidableEq ι] {u : urn ι} (d : Finset u.toSet) (i : ι) :
    Finset (Fin (u.card i)) :=
      { j | ⟨i, j⟩ ∈ d}
  --d.preimage (fun j => (⟨i, j⟩ : u.toSet)) (by intro a _ b _ h; cases h; rfl)

-- Helper: reassemble per-color choices into a single draw
private noncomputable def assembleDraw [DecidableEq ι] {u : urn ι} (f : ∀ i, Finset (Fin (u.card i))) :
    Finset u.toSet :=
  (Finset.univ (α := ι)).sigma f

private lemma assembleDraw_mem [DecidableEq ι] {u : urn ι} {f : ∀ i, Finset (Fin (u.card i))}
    {x : u.toSet} : x ∈ assembleDraw f ↔ x.2 ∈ f x.1 := by
  simp [assembleDraw]

private lemma extractColor_mem [DecidableEq ι] {u : urn ι} {d : Finset u.toSet}
    {i : ι} {j : Fin (u.card i)} : j ∈ extractColor d i ↔ (⟨i, j⟩ : u.toSet) ∈ d := by
  simp [extractColor]

private lemma assembleDraw_extractColor [DecidableEq ι] {u : urn ι} (d : Finset u.toSet) :
    assembleDraw (extractColor d) = d := by
  ext ⟨i, j⟩
  rw [assembleDraw_mem, extractColor_mem]

private lemma extractColor_assembleDraw [DecidableEq ι] {u : urn ι}
    (f : ∀ i, Finset (Fin (u.card i))) :
    extractColor (assembleDraw f) = f := by
  ext i j
  rw [extractColor_mem, assembleDraw_mem]

lemma extractColor_mem_result [ DecidableEq ι] (u : urn ι) (n : ι → ℕ) (d : Finset u.toSet) (h : ∀ (i : ι), (extractColor d i).card = n i) : extractColor d ∈ urn.result u n := by
  simp [urn.result, urn.colResult, h]

noncomputable def urn.result' [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    Finset (Finset u.toSet) :=
  {d : Finset u.toSet | ∀ i, #(extractColor d i) = n i}

lemma urn.result'_mem [DecidableEq ι] (u : urn ι) (n : ι → ℕ) (d : Finset u.toSet) : d ∈ u.result' n ↔ ∀ i, #(extractColor d i) = n i := by
  simp [urn.result']

lemma urn.result'_mem_draw [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    u.result' n ⊆ u.draw (∑ i, n i) := by
  intro d hd
  rw [urn.draw_mem, ← assembleDraw_extractColor d, assembleDraw, Finset.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => (urn.result'_mem u n d).mp hd i)

/-
private lemma count_eq_extractColor_card' [DecidableEq ι] {u : urn ι} (d : Finset u.toSet) (i : ι) :
    (d.val.map color).count i = (extractColor d i).card := by
  rw [Multiset.count_map]
  calc
    _ = (d.filter (fun x => x.1 = i)).card := by simp_rw [Finset.card, Finset.filter_val, color, eq_comm]
    _ = ((extractColor d i).map
      ⟨fun j => (⟨i, j⟩ : u.toSet), fun _ _ h => by simpa using h⟩).card := by
          congr; ext ⟨i', j'⟩; rw [extractColor]; aesop
    _ = (extractColor d i).card := by
      rw [Finset.card_map]
-/

/-- Bijection between draws with fixed color counts and `result` (the piFinset of per-color choices). -/
noncomputable def equiv_filter_draw_result [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    u.result' n ≃ u.result n where
  toFun := fun ⟨d, hd⟩ =>
    ⟨extractColor d, extractColor_mem_result u n d ((u.result'_mem n d).mp hd)⟩
  invFun := fun ⟨f, hf⟩ =>
    ⟨assembleDraw f, (urn.result'_mem u n _).mpr (fun i => by
      rw [extractColor_assembleDraw]
      exact (urn.result_mem u n f).mp hf i)⟩
  left_inv := fun ⟨d, _⟩ => Subtype.ext (assembleDraw_extractColor d)
  right_inv := fun ⟨f, _⟩ => Subtype.ext (extractColor_assembleDraw _)

/-- The cardinality version of the bijection. -/
lemma result'_card_result [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    #(u.result' n) = #(u.result n) := by
  rw [← Fintype.card_coe, Fintype.card_congr (equiv_filter_draw_result u n),
    Fintype.card_coe]

/-- The cardinality of result as given by `(n : ι → ℕ)` is `∏ i, (u.card i).choose (n i)` — immediate from piFinset. -/
lemma result_card [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    #(u.result n) = ∏ i, (u.card i).choose (n i) := by
  simp [urn.result, urn.colResult, Fintype.card_piFinset, Finset.card_powersetCard]

/-
private lemma assembleDraw_card [DecidableEq ι] {u : urn ι}
    (f : ∀ i, Finset (Fin (u.card i))) :
    (assembleDraw f).card = ∑ i, (f i).card := by
  rw [assembleDraw, Finset.card_sigma]
-/

/-- The number of draws with fixed color counts equals `∏ i, (u.card i).choose (n i)`. -/
lemma result'_card [DecidableEq ι] (u : urn ι) (n : ι → ℕ) :
    #(u.result' n) =
    ∏ i, (u.card i).choose (n i) := by
  rw [result'_card_result, result_card]

end urn

namespace MeasureTheory.Measure

section hypergeometric

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Draw `n` balls without replacement from the urn `u`, and count the balls of each color. -/
noncomputable def hypergeometric (u : urn ι) (n : ℕ) : Measure (ι → ℕ) := do_rand
  let X ← uniformOfFinset (u.draw n)
  return fun i => #(extractColor X i)

theorem hypergeometric_apply (u : urn ι) (m : ι → ℕ) :
    hypergeometric u (∑ i, m i) {m} =
      (((∑ i, u.card i).choose (∑ i, m i) : ℝ≥0∞))⁻¹ * ∏ i, ((u.card i).choose (m i) : ℝ≥0∞) := by
  classical
  rw [hypergeometric, bind_dirac', map_apply .of_discrete (measurableSet_singleton _),
    uniformOfFinset_apply]
  have h : {x ∈ u.draw (∑ i, m i) | x ∈ (fun X (i : ι) => #(extractColor X i)) ⁻¹' {m}} =
      u.result' m := by
    ext x
    simp only [mem_filter, Set.mem_preimage, Set.mem_singleton_iff, urn.result'_mem, funext_iff]
    exact ⟨fun h => h.2, fun h => ⟨u.result'_mem_draw m ((u.result'_mem m x).mpr h), h⟩⟩
  rw [h, result'_card, draw_card, div_eq_mul_inv, mul_comm]
  push_cast
  rfl

theorem hypergeometricBool_apply (u : urn Bool) (k l : ℕ) :
    hypergeometric u (k + l) {fun b => cond b k l} =
      (((u.card true + u.card false).choose (k + l) : ℝ≥0∞))⁻¹ *
        ((u.card true).choose k * (u.card false).choose l) := by
  have hm : k + l = ∑ i, (fun b : Bool => cond b k l) i := by simp
  rw [hm, hypergeometric_apply]
  simp

end hypergeometric

end MeasureTheory.Measure

/-! ## Examples -/

namespace MeasureTheory.Measure

/-- `if` and early `return` work inside `do_rand`. -/
noncomputable example (p : I) : Measure ℕ := do_rand
  let X ← coin p
  if X then return 0
  let Y ← binom p 3
  return Y + 1

/-- Elaborates to `(coin p).bind fun X => (coin q).bind fun Y => dirac (X && Y)`. -/
example (p q : I) : (do_rand let X ← coin p; let Y ← coin q; return X && Y) =
    (coin p).bind fun X => (coin q).bind fun Y => dirac (X && Y) := rfl

end MeasureTheory.Measure
