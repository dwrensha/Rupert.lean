module

public import Rupert.Coordinates

@[expose] public section

/-!
# Screen projection and linear functionals
-/

namespace Cayley

open scoped Matrix

/-- `x ↦ π (R x)`, the projection to the screen after applying `R`. -/
noncomputable def screen (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ³ →L[ℝ] ℝ² :=
  proj_xyL ∘L R.toEuclideanLin.toContinuousLinearMap

theorem screen_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³) :
    screen R x = !₂[(R *ᵥ x.ofLp) 0, (R *ᵥ x.ofLp) 1] := rfl

theorem screen_mul (L R : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³) :
    screen (L * R) x = screen L (R.toEuclideanLin x) := by
  simp [screen, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The linear functional `x ↦ w₀ x₀ + w₁ x₁` on the first two coordinates. -/
def lin (w0 w1 : ℝ) (x : Fin 3 → ℝ) : ℝ := w0 * x 0 + w1 * x 1

end Cayley
