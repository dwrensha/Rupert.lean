module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Nopert.Cayley.Soundness.Shadow

@[expose] public section

/-!
# Screen-preserving orthogonal transformations
-/

namespace Cayley

open scoped Matrix

/-- An orthogonal matrix whose third row is `±e_z` acts on the screen by an isometry. -/
theorem exists_screen_isometry {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h20 : L 2 0 = 0) (h21 : L 2 1 = 0) :
    ∃ e : ℝ² ≃ₗᵢ[ℝ] ℝ², ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³),
      screen (L * R) x = e (screen R x) := by
  have hrow := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hL
  have hcol := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hL
  have r22 := congrFun (congrFun hrow 2) 2
  have c22 := congrFun (congrFun hcol 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, h20, h21,
    Matrix.one_apply_eq, mul_zero, zero_add] at r22 c22
  obtain ⟨h02, h12⟩ : L 0 2 = 0 ∧ L 1 2 = 0 :=
    mul_self_add_mul_self_eq_zero.mp (by linarith)
  have hB : !![L 0 0, L 0 1; L 1 0, L 1 1] ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hij := congrFun (congrFun hrow (Fin.castSucc i)) (Fin.castSucc j)
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, h02, h12] using hij
  let e : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    Unitary.linearIsometryEquiv ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) _, Unitary.map_mem _ hB⟩
  refine ⟨e, fun R x => ?_⟩
  rw [screen_mul, screen_apply, screen_apply]
  ext i
  fin_cases i <;>
    (simp [e, Unitary.linearIsometryEquiv, Matrix.toEuclideanCLM,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h12]; ring)

/-- The half-turn about the x-axis. -/
def RxPi : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem RxPi_mem_SO3 : RxPi ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [RxPi, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [RxPi, Matrix.det_fin_three]

/-- The screen half-turn `Rz(π)`. -/
def ZR : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

end Cayley
