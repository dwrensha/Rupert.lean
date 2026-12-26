module
public import Nopert.Icosahedral.ChamberOrbit
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section

namespace Icosahedral
open Noperthedron Real
open Cayley (outerRot cayV hp Hmat ZR RxPi)
open scoped Matrix

theorem maximal_trace_cayley (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ SO3)
    (hmax : ∀ k, Matrix.trace (Q * rot k) ≤ Matrix.trace Q) :
    ∃ r : Fin 3 → ℝ, Q = cayV r ∧ ∀ i, |r i| ≤ 1 := by
  have hx := hmax 5
  have hy := hmax 59
  have hz := hmax 54
  have hsum : Matrix.trace Q + Matrix.trace (Q * rot 5) +
      Matrix.trace (Q * rot 59) + Matrix.trace (Q * rot 54) = 0 := by
    simp [rot_x, rot_y, rot_z, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hn : 0 ≤ Matrix.trace Q := by linarith
  obtain ⟨x, y, z, _, he⟩ := Cayley.exists_cayleyMatrix_of_trace_nonneg Q hQ hn
  let r : Fin 3 → ℝ := ![x, y, z]
  refine ⟨r, he, ?_⟩
  rw [he, Matrix.trace_mul_comm, rot_x, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hx
  rw [he, Matrix.trace_mul_comm, rot_y, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hy
  rw [he, Matrix.trace_mul_comm, rot_z, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hz
  have hd := Cayley.cayleyDenom_pos x y z
  rw [div_le_div_iff_of_pos_right hd] at hx hy hz
  intro i
  rw [abs_le]
  fin_cases i <;> simp [r] <;> constructor <;> nlinarith

end Icosahedral

end
