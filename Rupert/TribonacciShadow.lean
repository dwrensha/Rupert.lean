module

public import Rupert.Tribonacci
public import Rupert.RationalShadow
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace TribonacciShadow

open SnubCube RationalShadow

/-- Rational coefficients of a + bt + ct², with t the tribonacci constant. -/
@[ext] structure K where
  a : ℚ
  b : ℚ
  c : ℚ

@[simps] instance : Zero K := ⟨⟨0, 0, 0⟩⟩
@[simps] instance : One K := ⟨⟨1, 0, 0⟩⟩
@[simps] instance : Add K := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
@[simps] instance : Neg K := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c⟩⟩

/-- Reduce the cubic and quartic terms using t³ = 1 + t + t² and t⁴ = 1 + 2t + 2t². -/
@[simps] instance : Mul K where
  mul x y :=
    let u := x.b * y.c + x.c * y.b
    let v := x.c * y.c
    ⟨x.a * y.a + u + v, x.a * y.b + x.b * y.a + u + 2 * v,
      x.a * y.c + x.b * y.b + x.c * y.a + u + 2 * v⟩

instance : CommRing K where
  npow := npowRec
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp [add_assoc]
  add_comm := by intros; ext <;> simp [add_comm]
  add_zero := by intros; ext <;> simp
  zero_add := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  mul_assoc := by intros; ext <;> simp <;> ring
  mul_comm := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring

def constRat : ℚ →+* K where
  toFun a := ⟨a, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp

instance : Algebra ℚ K := constRat.toAlgebra

noncomputable def eval : K →ₐ[ℚ] ℝ where
  toFun x := x.a + x.b * tribonacci + x.c * tribonacci ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp; ring
  map_mul' := by
    intro x y
    simp
    have ht := tribonacci_root
    unfold tribonacciPolynomial at ht
    linear_combination
      -(x.b * (y.c : ℝ) + x.c * (y.b : ℝ) + (tribonacci + 1) * x.c * y.c) * ht
  commutes' := by
    intro r
    change (r : ℝ) + ((0 : ℚ) : ℝ) * tribonacci + ((0 : ℚ) : ℝ) * tribonacci ^ 2 = _
    simp

/-- Bound the linear and quadratic terms separately using rational enclosures
of t and t². A positive sum certifies the sign of the exact area. -/
abbrev positive (x : K) : Prop :=
  0 < x.a + lowerBound x.b 1.83928675 1.83928676 + lowerBound x.c 3.38297576 3.38297577

theorem eval_pos (x : K) (h : positive x) : 0 < eval x := by
  obtain ⟨l, u⟩ := tribonacci_enclosure
  have hp := (Rat.cast_pos (K := ℝ)).mpr h
  push_cast at hp
  apply hp.trans_le
  refine add_le_add (add_le_add le_rfl (lowerBound_le _ _ _ ?_ ?_)) (lowerBound_le _ _ _ ?_ ?_)
  all_goals
    norm_num
    nlinarith [tribonacci_pos]

end TribonacciShadow
