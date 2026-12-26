module
public import Nopert.Icosahedral.Separation.Geometry
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section
namespace Icosahedral.Sep
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

variable {c : Cell} {u v x y z r h : ℝ}

def outer (U u v h : ℝ) := outerRot (h*u/U^2) (h*v/U^2)

theorem sign (hp : Positive c) (hc : Inside c u v x y z r h) (hh : 0 < h)
    (a b d : ℤ) (ok : viewTest c a b d = true) :
    0 < outer c.U u v h 2 ⬝ᵥ normal c.U a b d h := by
  have hU := hp.U
  have hv := view_bound hp hc a b d ok
  let U : ℝ := c.U
  let D := 1+(h*u/U^2)^2+(h*v/U^2)^2
  have pos : 0 < D := by unfold D; positivity
  have id : D*U^4*(outer U u v h 2 ⬝ᵥ normal U a b d h) =
      h*(2*U^3*(a*u+b*v)+d*(U^4-h*h*(u*u+v*v))) := by
    obtain ⟨hx,hy,hz⟩ := outerRot_row2 (h*u/U^2) (h*v/U^2)
    simp [outer,normal,dotProduct,Fin.sum_univ_three,hx,hy,hz]
    unfold D
    have hU' : 0 < U := hU
    field_simp
    ring
  exact pos_of_mul_pos_right (id.symm ▸ mul_pos hh hv : 0 < D*U^4*(_ ⬝ᵥ _))
    (mul_nonneg pos.le (pow_nonneg hU.le 4))

theorem screen_score {R : Mat} (hR : R ∈ SO3) (w t : V) (hw : R 2 ⬝ᵥ w = 0) :
    lin ((R *ᵥ w) 0) ((R *ᵥ w) 1) (R *ᵥ t) = w ⬝ᵥ t := by
  have hz : (R *ᵥ w) 2 = 0 := hw
  calc
    _ = (R *ᵥ w) ⬝ᵥ (R *ᵥ t) := by simp [lin, dotProduct, Fin.sum_univ_three, hz]
    _ = _ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, SO3_transpose_mul hR, one_mulVec]

end
end Icosahedral.Sep
end
