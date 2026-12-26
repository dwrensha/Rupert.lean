module

public import Nopert.Cayley.Soundness.Moves
public import Nopert.Cayley.Soundness.CayleyMatrix

@[expose] public section

/-!
# Outer view rotations, Cayley vectors, and half-turns
-/

namespace Cayley

open scoped Matrix

/-- The outer rotation with stereographic view coordinates `(u, v)`. -/
noncomputable def outerRot (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := cayleyMatrix v (-u) 0

/-- The Cayley rotation of a vector. -/
noncomputable def cayV (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := cayleyMatrix (r 0) (r 1) (r 2)

/-- The half-turn about the outer view, `sᵀ Rz(π) s`. -/
noncomputable def Hmat (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (outerRot u v)ᵀ * ZR * outerRot u v

/-! ## Orthogonality -/

theorem mem_SO3_iff' (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ SO3 ↔ A * Aᵀ = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

theorem ZR_mem_SO3 : ZR ∈ SO3 := by
  rw [mem_SO3_iff']
  exact ⟨by ext a b; fin_cases a <;> fin_cases b <;>
      simp [ZR, Matrix.mul_apply, Fin.sum_univ_three],
    by simp [ZR, Matrix.det_fin_three]⟩

theorem outerRot_mem_SO3 (u v : ℝ) : outerRot u v ∈ SO3 :=
  cayleyMatrix_mem_SO3 _ _ _

theorem cayV_mem_SO3 (r : Fin 3 → ℝ) : cayV r ∈ SO3 :=
  cayleyMatrix_mem_SO3 _ _ _

theorem SO3_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A ∈ SO3) : A * Aᵀ = 1 :=
  ((mem_SO3_iff' A).1 h).1

theorem SO3_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A ∈ SO3) : Aᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1

theorem SO3_transpose_mem {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A ∈ SO3) : Aᵀ ∈ SO3 := by
  rw [mem_SO3_iff', Matrix.transpose_transpose, Matrix.det_transpose]
  exact ⟨SO3_transpose_mul h, ((mem_SO3_iff' A).1 h).2⟩

/-! ## Stereographic view and half-turns -/

theorem outerRot_row2 (u v : ℝ) :
    outerRot u v 2 0 = 2 * u / (1 + u ^ 2 + v ^ 2) ∧
    outerRot u v 2 1 = 2 * v / (1 + u ^ 2 + v ^ 2) ∧
    outerRot u v 2 2 = (1 - u ^ 2 - v ^ 2) / (1 + u ^ 2 + v ^ 2) := by
  simp only [outerRot, cayleyMatrix, cayleyDenom]
  simp
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf

/-- The viewing direction of a rotation is a unit vector. -/
theorem view_unit {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R ∈ SO3) :
    R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
  simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two] using
    congrFun (congrFun (SO3_mul_transpose h) 2) 2

/-- Stereographic coordinates recover the original view on the upper hemisphere. -/
theorem outerRot_stereographic (n : Fin 3 → ℝ)
    (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hz : 0 ≤ n 2) :
    outerRot (n 0 / (1 + n 2)) (n 1 / (1 + n 2)) 2 = n := by
  let u := n 0 / (1 + n 2)
  let v := n 1 / (1 + n 2)
  have hd : 0 < 1 + n 2 := by positivity
  have hD : 1 + u ^ 2 + v ^ 2 = 2 / (1 + n 2) := by
    simp only [u, v]; field_simp; nlinarith
  obtain ⟨r0, r1, r2⟩ := outerRot_row2 u v
  change outerRot u v 2 = n
  funext j
  fin_cases j <;> simp only [Fin.reduceFinMk]
  · rw [r0, hD]; simp only [u]; field_simp
  · rw [r1, hD]; simp only [v]; field_simp
  · rw [r2, hD]; simp only [u, v]; field_simp; nlinarith

theorem ZR_mul_self : ZR * ZR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ZR, Matrix.mul_apply, Fin.sum_univ_three]

theorem Hmat_mul_self (u v : ℝ) : Hmat u v * Hmat u v = 1 := by
  have hS := SO3_mul_transpose (outerRot_mem_SO3 u v)
  have hS' := SO3_transpose_mul (outerRot_mem_SO3 u v)
  simp only [Hmat]
  calc (outerRot u v)ᵀ * ZR * outerRot u v * ((outerRot u v)ᵀ * ZR * outerRot u v)
      = (outerRot u v)ᵀ * ZR * (outerRot u v * (outerRot u v)ᵀ) * ZR * outerRot u v := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, Matrix.mul_assoc (outerRot u v)ᵀ, ZR_mul_self,
          Matrix.mul_one, hS']

/-- `H^e`. -/
noncomputable def hp (u v : ℝ) (e : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  if e then Hmat u v else 1

theorem hp_mul (u v : ℝ) (e e' : Bool) : hp u v e' * hp u v e = hp u v (xor e e') := by
  cases e <;> cases e' <;> simp [hp, Hmat_mul_self]

theorem trace_diag_mul_cay (a b c x y z : ℝ) :
    Matrix.trace (!![a, 0, 0; 0, b, 0; 0, 0, c] * cayleyMatrix x y z) =
      (a * (1 + x ^ 2 - y ^ 2 - z ^ 2) + b * (1 - x ^ 2 + y ^ 2 - z ^ 2) +
        c * (1 - x ^ 2 - y ^ 2 + z ^ 2)) / cayleyDenom x y z := by
  simp [Matrix.trace, cayleyMatrix, Fin.sum_univ_three]
  ring

end Cayley
