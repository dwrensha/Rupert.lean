module
public import Nopert.Chiral.Support

/-! A coordinate perturbation of one unit changes the displacement of
a vertex by at most 12 times the Cayley radius after clearing the
denominator. This estimate applies even for arbitrarily small rotations. -/
@[expose] public section
namespace Chiral.Packed
open Cayley Matrix
noncomputable section
set_option maxHeartbeats 2500000

private theorem coord {ρ a b c u v w : ℝ} (hρ : ρ ≤ 1)
    (ha : |a| ≤ ρ) (hb : |b| ≤ ρ) (hc : |c| ≤ ρ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |2*((a*b-c)*v + (a*c+b)*w - (b^2+c^2)*u)| ≤ 12*ρ := by
  have h (x y z : ℝ) (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) (hz : |z| ≤ 1) :
      |x*y*z| ≤ ρ := by
    rw [abs_mul,abs_mul]
    simpa using mul_le_mul (mul_le_mul hx (hy.trans hρ) (abs_nonneg _)
      ((abs_nonneg _).trans hx)) hz (abs_nonneg _) (by have := (abs_nonneg _).trans hx; positivity)
  have h1 := abs_le.mp (h a b v ha hb hv)
  have h2 := abs_le.mp (h a c w ha hc hw)
  have h3 := abs_le.mp (h b b u hb hb hu)
  have h4 := abs_le.mp (h c c u hc hc hu)
  have h5 := abs_le.mp (show |c*v| ≤ ρ by
    rw [abs_mul]; simpa using mul_le_mul hc hv (abs_nonneg _) ((abs_nonneg _).trans hc))
  have h6 := abs_le.mp (show |b*w| ≤ ρ by
    rw [abs_mul]; simpa using mul_le_mul hb hw (abs_nonneg _) ((abs_nonneg _).trans hb))
  rw [abs_le]; constructor <;> linarith

theorem rotate_error {ρ x y z : ℝ} (hρ : ρ ≤ 1) (hx : |x| ≤ ρ) (hy : |y| ≤ ρ)
    (hz : |z| ≤ ρ) (X : ℝ³) (hX : ∀ i, |X i| ≤ 1) (i : Fin 3) :
    |(cayleyDenom x y z • ((cayleyMatrix x y z).toEuclideanLin X - X)) i| ≤ 12*ρ := by
  have hd := cayleyDenom_pos x y z
  fin_cases i
  · apply le_trans (le_of_eq _) (coord hρ hx hy hz (hX 0) (hX 1) (hX 2))
    congr 1
    simp [cayleyMatrix,toLpLin_apply,dotProduct,Fin.sum_univ_three]
    field_simp
    unfold cayleyDenom
    ring
  · apply le_trans (le_of_eq _) (coord hρ hy hz hx (hX 1) (hX 2) (hX 0))
    congr 1
    simp [cayleyMatrix,toLpLin_apply,dotProduct,Fin.sum_univ_three]
    field_simp
    unfold cayleyDenom
    ring
  · apply le_trans (le_of_eq _) (coord hρ hz hx hy (hX 2) (hX 0) (hX 1))
    congr 1
    simp [cayleyMatrix,toLpLin_apply,dotProduct,Fin.sum_univ_three]
    field_simp
    unfold cayleyDenom
    ring

theorem displacement {ρ p q x y z : ℝ} (hρ : ρ ≤ 1) (hx : |x| ≤ ρ) (hy : |y| ≤ ρ)
    (hz : |z| ≤ ρ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) (t : Term)
    (X : ℝ³) (hX : ∀ i, |X i| ≤ 1) :
    -32*mass t*ρ ≤ cayleyDenom x y z *
      (score p q t.w.1 t.w.2 ((cayleyMatrix x y z).toEuclideanLin X) - score p q t.w.1 t.w.2 X) := by
  have hr := (abs_nonneg _).trans hx
  have h := (abs_le.mp (project_bound t zero_le_one hp hq
    (show 0 ≤ 12*ρ by positivity) _ (rotate_error hρ hx hy hz X hX))).1
  have hm : (0:ℝ) ≤ mass t := by rw [mass_eq]; positivity
  simp only [project,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply] at h
  unfold score
  linarith only [h,mul_nonneg hm hr]

end
end Chiral.Packed
end
