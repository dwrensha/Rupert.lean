module

public import Nopert.Chiral.DPoly
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/- Adapted from NopertTriakisTetrahedron, Noperts/Triakis/FD/DPolySound.lean (Apache-2.0). -/
@[expose] public section

/-!
# Semantics of `DP`

`eval n p x` evaluates `p` at `x 0, x 1, …`. Every operation of `DPoly` is a ring operation
on values.
-/

namespace Chiral.DP

open Finset

/-- `x` without its first variable. -/
def tail (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (i + 1)

noncomputable def eval : (n : ℕ) → DP n → (ℕ → ℝ) → ℝ
  | 0, a, _ => ((toZ a : ℤ) : ℝ)
  | n + 1, a, x => (toL a).foldr (fun c acc => eval n c (tail x) + x 0 * acc) 0

/-- The first-variable expansion of a coefficient list. -/
noncomputable def evalL (n : ℕ) (l : List (DP n)) (x : ℕ → ℝ) : ℝ :=
  l.foldr (fun c acc => eval n c (tail x) + x 0 * acc) 0

@[simp] theorem evalL_nil (n : ℕ) (x : ℕ → ℝ) : evalL n [] x = 0 := rfl

@[simp] theorem evalL_cons (n : ℕ) (c : DP n) (l : List (DP n)) (x : ℕ → ℝ) :
    evalL n (c :: l) x = eval n c (tail x) + x 0 * evalL n l x := rfl

theorem eval_succ (n : ℕ) (a : DP (n + 1)) (x : ℕ → ℝ) :
    eval (n + 1) a x = evalL n (toL a) x := rfl

theorem eval_zero_vars (a : DP 0) (x : ℕ → ℝ) : eval 0 a x = ((toZ a : ℤ) : ℝ) := rfl

@[simp] theorem toL_ofL {n : ℕ} (l : List (DP n)) : toL (ofL l) = l := rfl
@[simp] theorem toZ_ofZ (q : ℤ) : toZ (ofZ q) = q := rfl

@[simp] theorem eval_zero : ∀ (n : ℕ) (x : ℕ → ℝ), eval n (zero n) x = 0
  | 0, _ => by simp [eval, zero]
  | _ + 1, _ => rfl

@[simp] theorem eval_const : ∀ (n : ℕ) (c : ℤ) (x : ℕ → ℝ), eval n (const n c) x = c
  | 0, c, _ => by simp [eval, const]
  | n + 1, c, x => by
    rw [eval_succ]; simp [const, eval_const n]

theorem evalL_addL (n : ℕ) (ih : ∀ (a b : DP n) (x : ℕ → ℝ),
    eval n (add n a b) x = eval n a x + eval n b x) :
    ∀ (l m : List (DP n)) (x : ℕ → ℝ), evalL n (addL n l m) x = evalL n l x + evalL n m x
  | [], m, x => by simp [addL, zipAdd]
  | a :: l, [], x => by simp [addL, zipAdd]
  | a :: l, b :: m, x => by
    have := evalL_addL n ih l m x
    simp only [addL] at this
    simp only [addL, zipAdd, evalL_cons, ih, this]; ring

@[simp] theorem eval_add : ∀ (n : ℕ) (a b : DP n) (x : ℕ → ℝ),
    eval n (add n a b) x = eval n a x + eval n b x
  | 0, a, b, _ => by simp [eval, add]
  | n + 1, a, b, x => by
    rw [eval_succ, eval_succ, eval_succ]
    simp only [add, toL_ofL]
    exact evalL_addL n (eval_add n) (toL a) (toL b) x

@[simp] theorem eval_smul : ∀ (n : ℕ) (c : ℤ) (a : DP n) (x : ℕ → ℝ),
    eval n (smul n c a) x = c * eval n a x
  | 0, c, a, _ => by simp [eval, smul]
  | n + 1, c, a, x => by
    rw [eval_succ, eval_succ]
    simp only [smul, toL_ofL]
    induction toL a with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, evalL_cons, ih, eval_smul n]; ring

theorem evalL_map_mul (n : ℕ) (a : DP n) (ih : ∀ (b : DP n) (x : ℕ → ℝ),
    eval n (mul n a b) x = eval n a x * eval n b x) (x : ℕ → ℝ) :
    ∀ m : List (DP n), evalL n (m.map (mul n a)) x = eval n a (tail x) * evalL n m x
  | [] => by simp
  | b :: m => by
    simp only [List.map_cons, evalL_cons, ih, evalL_map_mul n a ih x m]; ring

@[simp] theorem eval_mul : ∀ (n : ℕ) (a b : DP n) (x : ℕ → ℝ),
    eval n (mul n a b) x = eval n a x * eval n b x
  | 0, a, b, _ => by simp [eval, mul]
  | n + 1, a, b, x => by
    rw [eval_succ, eval_succ, eval_succ]
    simp only [mul, toL_ofL]
    induction toL a with
    | nil => simp [convMul]
    | cons c l ih =>
      have h := evalL_addL n (eval_add n) ((toL b).map (mul n c)) (zero n :: mulL n l (toL b)) x
      simp only [addL, mulL] at h ih
      simp only [convMul, h, evalL_map_mul n c (eval_mul n c), evalL_cons, eval_zero, ih]
      ring

@[simp] theorem eval_sub (n : ℕ) (a b : DP n) (x : ℕ → ℝ) :
    eval n (sub n a b) x = eval n a x - eval n b x := by
  simp [sub]; ring

theorem eval_X : ∀ (n i : ℕ), i < n → ∀ x : ℕ → ℝ, eval n (X n i) x = x i
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _, x => by rw [eval_succ]; simp [X]
  | n + 1, i + 1, h, x => by
    rw [eval_succ]; simp [X, eval_X n i (by omega), tail]

theorem eval_affine (n i : ℕ) (h : i < n) (lo w : ℤ) (x : ℕ → ℝ) :
    eval n (affine n i lo w) x = lo + w * x i := by
  simp [affine, eval_X n i h]

theorem evalL_eq_sum (n : ℕ) (x : ℕ → ℝ) : ∀ l : List (DP n),
    evalL n l x = ∑ j ∈ range l.length, eval n (l.getD j (zero n)) (tail x) * x 0 ^ j
  | [] => by simp
  | c :: l => by
    rw [evalL_cons, evalL_eq_sum n x l, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; apply sum_congr rfl; intro j _; ring

end Chiral.DP
