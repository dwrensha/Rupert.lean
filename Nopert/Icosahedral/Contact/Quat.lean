module
public import Nopert.Icosahedral.Contact.Forms

@[expose] public section
namespace Icosahedral.Contact
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

/-- Homogeneous coordinates allow us to compose Cayley rotations and half-turns. -/
def num (w : ℝ) (p : V) : Sep.Mat :=
  let x := p 0
  let y := p 1
  let z := p 2
  !![w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y);
     2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x);
     2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]

def Q (w : ℝ) (p : V) := (w^2 + p ⬝ᵥ p)⁻¹ • num w p

theorem norm_mul (u v : ℝ) (p q : V) :
    let d := u • q + v • p + cp p q
    (u*v - p ⬝ᵥ q)^2 + d ⬝ᵥ d = (u^2+p ⬝ᵥ p)*(v^2+q ⬝ᵥ q) := by
  simp [cp,dotProduct,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1600000 in
theorem Q_mul (u v : ℝ) (p q : V) :
    Q u p * Q v q = Q (u*v - p ⬝ᵥ q) (u • q + v • p + cp p q) := by
  unfold Q
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,norm_mul,mul_inv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [num,cp,dotProduct,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem Q_one (p : V) : Q 1 p = cayV p := by
  have h : num 1 p = cayleyNumeratorMatrix (p 0) (p 1) (p 2) := by simp [num,cayleyNumeratorMatrix]
  unfold Q
  rw [h,cayleyNumeratorMatrix_eq_denom_smul,smul_smul,
    show 1^2 + p ⬝ᵥ p = cayleyDenom (p 0) (p 1) (p 2) by
      simp [dotProduct,Fin.sum_univ_three,cayleyDenom]; ring,
    inv_mul_cancel₀ (cayleyDenom_ne _ _ _), one_smul]
  rfl

theorem Q_scale (w c : ℝ) (p : V) (hc : c ≠ 0) : Q (c*w) (c • p) = Q w p := by
  have h : num (c*w) (c • p) = c^2 • num w p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [num] <;> ring
  unfold Q
  rw [h,smul_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    show (c*w)^2 + c*(c*(p ⬝ᵥ p)) = c^2*(w^2 + p ⬝ᵥ p) by ring, mul_inv]
  congr 1
  field_simp

theorem Q_cay (w : ℝ) (p : V) (hw : w ≠ 0) : Q w p = cayV (w⁻¹ • p) := by
  rw [← Q_scale w w⁻¹ p (inv_ne_zero hw),inv_mul_cancel₀ hw,Q_one]

theorem Q_half (n : V) : Q 0 n =
    (n ⬝ᵥ n)⁻¹ • (Matrix.of fun i j => 2*n i*n j - (n ⬝ᵥ n)*(1 : Sep.Mat) i j) := by
  simp only [Q,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num,dotProduct,Fin.sum_univ_three] <;> ring

theorem dot_pos (p : V) : 0 ≤ p ⬝ᵥ p := by
  simp [dotProduct,Fin.sum_univ_three,← sq]; positivity

end
end Icosahedral.Contact
end
