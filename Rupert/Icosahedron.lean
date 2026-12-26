module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Rupert.RationalShadow

@[expose] public section

namespace Icosahedron

open scoped goldenRatio
open RationalShadow

def vertices {R : Type} [Ring R] (t : R) : Fin 12 → Fin 3 → R := ![
  ![ 1,  t,  0],
  ![ 1, -t,  0],
  ![-1,  t,  0],
  ![-1, -t,  0],
  ![ t,  0,  1],
  ![ t,  0, -1],
  ![-t,  0,  1],
  ![-t,  0, -1],
  ![ 0,  1,  t],
  ![ 0,  1, -t],
  ![ 0, -1,  t],
  ![ 0, -1, -t]]

noncomputable def icosahedron (i : Fin 12) : ℝ³ := WithLp.toLp 2 (vertices φ i)

/- Work in ℚ[φ]. The relation φ² = φ + 1 reduces every signed area to a + bφ. -/
private abbrev K := QuadraticAlgebra ℚ 1 1

private noncomputable def eval : K →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨φ, by simp [← sq, add_comm]⟩

/-- It suffices to check the linear expression at both ends of an interval containing φ. -/
private abbrev positive (x : K) : Prop :=
  0 < x.re + x.im * (8/5) ∧ 0 < x.re + x.im * (13/8)

private lemma eval_pos (x : K) (h : positive x) : 0 < eval x := by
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

private lemma vertices_eval :
    icosahedron = fun i ↦ mapPoint eval (vertices QuadraticAlgebra.omega i) := by
  have hφ : eval QuadraticAlgebra.omega = φ := by simp [eval]
  funext i
  ext j
  fin_cases i, j <;> simp [icosahedron, vertices, mapPoint, hφ]

/- Tilt the inner copy about the x-axis and the outer copy about the y-axis.
   The two shadows have coordinates (x, (12y + 5z)/13) and ((35x - 12z)/37, y).
   The outer hexagon splits into two side triangles and a central rectangle. -/
theorem rupert : IsRupert icosahedron := by
  rw [vertices_eval]
  apply rupert_of_triangles_map eval eval_pos (vertices QuadraticAlgebra.omega) 0
    (rotation_mem_SO3 ⟨5, -1, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨6, 0, -1, 0⟩ (by decide +kernel))
    [(0, 1, 5), (2, 6, 3), (0, 2, 3), (0, 3, 1)]
  decide +kernel

end Icosahedron
