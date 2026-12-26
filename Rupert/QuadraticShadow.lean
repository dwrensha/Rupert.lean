module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-! # Exact signs for shadows with quadratic coordinates

Every signed area reduces to a linear expression in the generator. To certify
positivity we only need its value at the minimizing endpoint of a rational
interval containing the generator.
-/

namespace QuadraticShadow

variable {a b : ℚ}

abbrev positive (lo hi : ℚ) (x : QuadraticAlgebra ℚ a b) : Prop :=
  0 < x.re + x.im * (if 0 ≤ x.im then lo else hi)

theorem eval_pos (u : {t : ℝ // t * t = a • (1 : ℝ) + b • t})
    {lo hi : ℚ} (hl : (lo : ℝ) ≤ u.val) (hh : u.val ≤ (hi : ℝ))
    (x : QuadraticAlgebra ℚ a b) (h : positive lo hi x) :
    0 < QuadraticAlgebra.lift u x := by
  simp only [QuadraticAlgebra.lift_apply_apply, Rat.smul_def, mul_one]
  have hp := (Rat.cast_pos (K := ℝ)).mpr h
  push_cast at hp
  apply hp.trans_le
  apply add_le_add le_rfl
  split
  · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast ‹0 ≤ x.im›)
  · exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast le_of_not_ge ‹¬ 0 ≤ x.im›)

end QuadraticShadow

namespace GoldenShadow

open scoped goldenRatio

abbrev K := QuadraticAlgebra ℚ 1 1

noncomputable def eval : K →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨φ, by simp [← sq, add_comm]⟩

@[simp] lemma eval_omega : eval QuadraticAlgebra.omega = φ := by simp [eval]

abbrev positive (x : K) := QuadraticShadow.positive 1.61803398 1.61803399 x

lemma eval_pos (x : K) (h : positive x) : 0 < eval x := by
  apply QuadraticShadow.eval_pos _ _ _ x h
  · norm_num
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  · norm_num
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

end GoldenShadow

namespace SqrtTwoShadow

abbrev K := QuadraticAlgebra ℚ 2 0

noncomputable def eval : K →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨√2, by simp [← sq]⟩

@[simp] lemma eval_omega : eval QuadraticAlgebra.omega = √2 := by simp [eval]

abbrev positive (x : K) := QuadraticShadow.positive 1.41421356 1.41421357 x

lemma eval_pos (x : K) (h : positive x) : 0 < eval x := by
  apply QuadraticShadow.eval_pos _ _ _ x h
  · norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end SqrtTwoShadow
