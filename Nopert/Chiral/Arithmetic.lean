module
public import Nopert.Chiral.Check
public import Nopert.Chiral.Models

/-! Interpretation of the integer gap with a rounding margin. -/
@[expose] public section
namespace Chiral.Packed
open Finset
noncomputable section
set_option maxHeartbeats 3000000

def ceiling (rs : List Row) (t : ℕ → ℝ) : ℝ :=
  mix (rs.map Row.h00).sum (rs.map Row.h10).sum (rs.map Row.h01).sum (rs.map Row.h11).sum (t 0) (t 1)

theorem real_outer {b : Box} {t : ℕ → ℝ} (ht : ∀ i < 5, t i < 1) (rs : List Row) :
    (outer rs).real (zOf t) * (∏ i ∈ range 5, (1 - t i) ^ b.vdeg i) = ceiling rs t := by
  have a0 : (1 - t 0) ≠ 0 := by linarith [ht 0 (by norm_num)]
  have a1 : (1 - t 1) ≠ 0 := by linarith [ht 1 (by norm_num)]
  simp only [outer,ceiling,mix,Box.vdeg,Ex.real,prod_range_succ,prod_range_zero]
  simp [zOf]
  field_simp

theorem real_radius {b : Box} {x t : ℕ → ℝ} (ht : ∀ i < 5, t i < 1) :
    (radius b).real (zOf t) * (∏ i ∈ range 5, (1 - t i) ^ b.ldeg i) =
      (b.den:ℝ)^2 * b.pt x t 4 := by
  have a2 : (1 - t 2) ≠ 0 := by linarith [ht 2 (by norm_num)]
  have a3 : (1 - t 3) ≠ 0 := by linarith [ht 3 (by norm_num)]
  have a4 : (1 - t 4) ≠ 0 := by linarith [ht 4 (by norm_num)]
  have h4 := real_hom (b := b) (x := x) (i := 4) (by norm_num) (ht 4 (by norm_num))
  have o2 := real_one1 (ht 2 (by norm_num))
  have o3 := real_one1 (ht 3 (by norm_num))
  simp only [radius,Box.ldeg,Ex.real,h4,o2,o3,prod_range_succ,prod_range_zero]
  simp
  field_simp

theorem eval_gap (g : Grid) (b : Box) (rs : List Row) (z : ℕ → ℝ) :
    (gap g b rs).real z =
      gform (b.viewH.1.real z) (b.viewH.2.1.real z) (b.viewH.2.2.real z) (b.liftH.1.real z)
        (b.liftH.2.1.real z) (b.liftH.2.2.1.real z) (b.liftH.2.2.2.real z)
        (castV (wsum ((rs.map Row.term).map (·.w.1)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0))))
        (castV (wsum ((rs.map Row.term).map (·.w.2)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0))))
        ((outer rs).real z) -
      32*((((rs.map Row.term).map mass).sum : ℤ):ℝ) *
        (b.viewH.2.2.real z * (b.liftH.1.real z * (radius b).real z)) := by
  simp only [gap, Ex.real, Ex.sub, real_gapPolynomial]
  push_cast
  ring

theorem deg_gap (g : Grid) (b : Box) (rs : List Row) (i : ℕ) :
    (gap g b rs).deg i = b.vdeg i + 2 * b.ldeg i := by
  have v3 := (deg_viewH b i).2.2
  have l0 := (deg_liftH b i).1
  have hh : (outer rs).deg i = b.vdeg i := by
    simp only [outer, Ex.deg, Box.vdeg]
    split_ifs <;> omega
  have hr : (radius b).deg i = b.ldeg i := by
    simp only [radius,Ex.deg,Box.hom,one1,Box.ldeg]
    split_ifs <;> omega
  simp only [gap, Ex.deg, Ex.sub, deg_gapPolynomial b (rs.map Row.term) g.vs i hh, v3, l0, hr]
  omega

theorem gap_nonneg {g : Grid} {b : Box} {rs : List Row}
    (hok : (gap g b rs).nonneg = true) {x : ℕ → ℝ} (hx : b.InBox x) :
    0 ≤ gform (b.den*x 0) (b.den*x 1) b.den 1 (b.rR x 0) (b.rR x 1) (b.rR x 2)
      (castV (wsum ((rs.map Row.term).map (·.w.1)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0))))
      (castV (wsum ((rs.map Row.term).map (·.w.2)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0))))
      (ceiling rs (b.unit x)) -
      32*((((rs.map Row.term).map mass).sum : ℤ):ℝ)*b.den*x 4 := by
  let M := ((((rs.map Row.term).map mass).sum : ℤ):ℝ)
  set α := castV (wsum ((rs.map Row.term).map (·.w.1)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0)))
  set β := castV (wsum ((rs.map Row.term).map (·.w.2)) ((rs.map Row.term).map fun t => g.vs.getD t.s (0,0,0)))
  let F : (ℕ → ℝ) → ℝ := fun t =>
    let y := b.pt x t
    (b.den : ℝ)^4 * (gform (b.den*y 0) (b.den*y 1) b.den 1 (b.rR y 0)
      (b.rR y 1) (b.rR y 2) α β (ceiling rs t) - 32*M*b.den*y 4)
  have hF : Continuous F := by
    have hp := continuous_pt b x 0
    have hq := continuous_pt b x 1
    have h0 := continuous_rR b x 0
    have h1 := continuous_rR b x 1
    have h2 := continuous_rR b x 2
    have hr := continuous_pt b x 4
    simp only [F,ceiling,mix,gform]
    fun_prop
  have hint : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ range 5, (1 - t i) ^ (gap g b rs).deg i) *
        (gap g b rs).real (fun i => t i / (1 - t i)) := by
    intro t ht
    have ht' : ∀ i < 5, t i < 1 := fun i hi => (ht i hi).2
    obtain ⟨v1, v2, v3⟩ := real_viewH (b := b) (x := x) ht'
    have v4 := real_outer (b := b) ht' rs
    have hr := real_radius (b := b) (x := x) ht'
    obtain ⟨l0, l1, l2, l3⟩ := real_liftH (b := b) (x := x) ht'
    have hprod : (∏ i ∈ range 5, (1 - t i) ^ (gap g b rs).deg i) =
        (∏ i ∈ range 5, (1 - t i) ^ b.vdeg i) * (∏ i ∈ range 5, (1 - t i) ^ b.ldeg i) ^ 2 := by
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [deg_gap, pow_add, pow_mul']
    have hz : (fun i => t i / (1 - t i)) = zOf t := rfl
    rw [hprod, hz, eval_gap]
    simp only [F]
    set PV := ∏ i ∈ range 5, (1 - t i) ^ b.vdeg i
    set PL := ∏ i ∈ range 5, (1 - t i) ^ b.ldeg i
    have err (k a r : ℝ) : PV * PL ^ 2 * (32*M*(k*(a*r))) =
        32*M*((k*PV)*((a*PL)*(r*PL))) := by ring
    change _ = PV * PL ^ 2 * (_ - 32*M*_)
    rw [mul_sub (PV*PL^2), scale_gform, err, v1, v2, v3, v4, l0, l1, l2, l3,hr]
    simp only [gform]
    ring
  have h5 : ∀ i, 5 ≤ i → (gap g b rs).deg i = 0 := fun i hi => by
    simp only [deg_gap, Box.vdeg, Box.ldeg]
    split_ifs <;> omega
  have h := Ex.nonneg_sound hok h5 F hF hint (b.unit x) (fun i hi => Box.unit_mem hx i hi)
  simp only [F, Box.pt_unit hx] at h
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  exact (mul_nonneg_iff_of_pos_left (pow_pos hd _)).mp h

end
end Chiral.Packed
end
