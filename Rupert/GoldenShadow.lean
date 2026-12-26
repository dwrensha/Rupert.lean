module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-! # Exact signs for shadows with golden-ratio coordinates -/

namespace GoldenShadow

open scoped goldenRatio

/- Work in ℚ[φ]. The relation φ² = φ + 1 reduces every signed area to a + bφ. -/
abbrev K := QuadraticAlgebra ℚ 1 1

noncomputable def eval : K →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨φ, by simp [← sq, add_comm]⟩

@[simp] lemma eval_omega : eval QuadraticAlgebra.omega = φ := by simp [eval]

/-- It suffices to check the linear expression at both ends of an interval containing φ. -/
abbrev positive (x : K) : Prop :=
  0 < x.re + x.im * (8/5) ∧ 0 < x.re + x.im * (13/8)

lemma eval_pos (x : K) (h : positive x) : 0 < eval x := by
  have lo : 8/5 < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hi : φ < 13/8 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  simp only [eval, QuadraticAlgebra.lift_apply_apply, Rat.smul_def, mul_one]
  rcases le_total 0 (x.im : ℝ) with hp | hn
  · have : 0 < (x.re : ℝ) + x.im * (8/5) := by
      simpa using (Rat.cast_pos (K := ℝ)).mpr h.1
    exact this.trans_le (by gcongr)
  · have : 0 < (x.re : ℝ) + x.im * (13/8) := by
      simpa using (Rat.cast_pos (K := ℝ)).mpr h.2
    exact this.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hi.le hn) _)

end GoldenShadow
