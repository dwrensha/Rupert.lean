module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Choose.Basic

/- Adapted from NopertTriakisTetrahedron, Noperts/Triakis/FD/DPoly.lean (Apache-2.0). -/
@[expose] public section

/-!
# Dense nested integer polynomials

A polynomial in `n` variables is `DP n`: an integer for `n = 0`, and otherwise the list of its
coefficients in the first variable (`t₀⁰, t₀¹, …`), each a polynomial in the remaining `n - 1`.
Degrees are not fixed in advance: a list of length `m` has degree `< m` in its variable.

They are used only in the soundness proof of the packed sign tests (`Kron`).
-/

namespace Chiral

/-- Polynomials in `n` variables. -/
def DP : ℕ → Type
  | 0 => ℤ
  | n + 1 => List (DP n)

namespace DP

/-- The views of `DP 0` and `DP (n+1)` as `ℤ` and lists. -/
@[inline] def toZ (a : DP 0) : ℤ := a
@[inline] def ofZ (q : ℤ) : DP 0 := q
@[inline] def toL {n : ℕ} (a : DP (n + 1)) : List (DP n) := a
@[inline] def ofL {n : ℕ} (l : List (DP n)) : DP (n + 1) := l

def zero : (n : ℕ) → DP n
  | 0 => ofZ 0
  | _ + 1 => ofL []

def const : (n : ℕ) → ℤ → DP n
  | 0, c => ofZ c
  | n + 1, c => ofL [const n c]

/-- Coefficientwise sum of two coefficient lists. -/
def zipAdd {α : Type} (f : α → α → α) : List α → List α → List α
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => f a b :: zipAdd f l m

def add : (n : ℕ) → DP n → DP n → DP n
  | 0, a, b => ofZ (toZ a + toZ b)
  | n + 1, a, b => ofL (zipAdd (add n) (toL a) (toL b))

abbrev addL (n : ℕ) (l m : List (DP n)) : List (DP n) := zipAdd (add n) l m

def smul : (n : ℕ) → ℤ → DP n → DP n
  | 0, c, a => ofZ (c * toZ a)
  | n + 1, c, a => ofL ((toL a).map (smul n c))

/-- Product of coefficient lists: `(a₀ + t·l) · m = a₀·m + t·(l·m)`. -/
def convMul {α : Type} (z : α) (fa fm : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: l, m => zipAdd fa (m.map (fm a)) (z :: convMul z fa fm l m)

def mul : (n : ℕ) → DP n → DP n → DP n
  | 0, a, b => ofZ (toZ a * toZ b)
  | n + 1, a, b => ofL (convMul (zero n) (add n) (mul n) (toL a) (toL b))

abbrev mulL (n : ℕ) (l m : List (DP n)) : List (DP n) := convMul (zero n) (add n) (mul n) l m

def sub (n : ℕ) (a b : DP n) : DP n := add n a (smul n (-1) b)

/-- The variable `tᵢ` (`i < n`). -/
def X : (n : ℕ) → ℕ → DP n
  | 0, _ => ofZ 0
  | n + 1, 0 => ofL [zero n, const n 1]
  | n + 1, i + 1 => ofL [X n i]

/-- `lo + w · tᵢ` -/
def affine (n i : ℕ) (lo w : ℤ) : DP n := add n (const n lo) (smul n w (X n i))

end DP

end Chiral
