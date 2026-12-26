module
public import Nopert.Icosahedral.PackedDomain
public import Nopert.Icosahedral.Endpoint
public import Nopert.Icosahedral.Chamber
public import Nopert.Cayley.Soundness.KBoxes
public import Nopert.Cayley.Soundness.KDomPoly
@[expose] public section
namespace Icosahedral.Packed
open Cayley Cayley.K Cayley.Pack
open scoped Matrix

theorem chamber_polynomial (u v : ℝ) (h : InChamber (fun k => outerRot u v 2 k)) :
    (3 + Real.sqrt 5)*u + (1 + Real.sqrt 5)*v + u*u + v*v - 1 ≤ 0 := by
  have hh := h.2.2
  obtain ⟨h0,h1,h2⟩ := outerRot_row2 u v
  dsimp only at hh
  rw [h0,h1,h2] at hh
  have hd : (0 : ℝ) < 1+u^2+v^2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have he : phi^2 * (2*u/(1+u^2+v^2)) + phi*(2*v/(1+u^2+v^2)) =
      ((3+Real.sqrt 5)*u+(1+Real.sqrt 5)*v)/(1+u^2+v^2) := by
    unfold phi
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*u) hs]
  rw [he, div_le_div_iff_of_pos_right hd] at hh
  nlinarith

theorem endpointChamber_excludes (b : KBox)
    (hh : ∀ i : Fin 5, 0 ≤ b.h.getD i 0)
    (hok : endpointChamber false b = true) (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1) :
    ¬ InChamber (fun k => outerRot (kpt b t 0) (kpt b t 1) 2 k) := by
  intro hc
  have hP := chamber_polynomial _ _ hc
  simp only [endpointChamber, Bool.false_eq_true, ite_false, add_zero,
    Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hu0,hv0⟩,hpoly⟩ := hok
  let u0 : ℝ := ((b.c.getD 0 0 - b.h.getD 0 0 : Int) : ℝ)
  let v0 : ℝ := ((b.c.getD 1 0 - b.h.getD 1 0 : Int) : ℝ)
  let U : ℝ := 2^b.K
  let u := kpt b t 0
  let v := kpt b t 1
  have hU : 0 < U := by dsimp [U]; positivity
  have hu0' : 0 ≤ u0 := by dsimp [u0]; exact_mod_cast hu0
  have hv0' : 0 ≤ v0 := by dsimp [v0]; exact_mod_cast hv0
  have hu : u0 ≤ U*u := by
    have h := (kpt_ge b t ht 0 (hh 0)).1
    exact (div_le_iff₀ hU).mp h |>.trans_eq (mul_comm _ _)
  have hv : v0 ≤ U*v := by
    have h := (kpt_ge b t ht 1 (hh 1)).1
    exact (div_le_iff₀ hU).mp h |>.trans_eq (mul_comm _ _)
  have hp : 0 < (3*(Endpoint.denominator:ℝ)+Endpoint.lower)*u0*U +
      (Endpoint.denominator+Endpoint.lower)*v0*U +
      Endpoint.denominator*(u0*u0+v0*v0-U*U) := by
    dsimp only [u0, v0, U]
    rw [← p2_cast]
    exact_mod_cast hpoly
  have hd : (0 : ℝ) < Endpoint.denominator := by norm_num [Endpoint.denominator]
  have hs := Endpoint.sqrt_bounds.1.le
  have hs0 := Real.sqrt_nonneg (5:ℝ)
  have hp' : 0 < (3+Real.sqrt 5)*u0*U + (1+Real.sqrt 5)*v0*U + u0*u0+v0*v0-U*U := by
    have h1 := mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hu0' hU.le)
    have h2 := mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hv0' hU.le)
    nlinarith
  have hm1 : u0*u0 ≤ (U*u)*(U*u) := mul_self_le_mul_self hu0' hu
  have hm2 : v0*v0 ≤ (U*v)*(U*v) := mul_self_le_mul_self hv0' hv
  have hl1 := mul_le_mul_of_nonneg_left hu (mul_nonneg (by linarith : 0 ≤ 3+Real.sqrt 5) hU.le)
  have hl2 := mul_le_mul_of_nonneg_left hv (mul_nonneg (by linarith : 0 ≤ 1+Real.sqrt 5) hU.le)
  have hscaled := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg U) hP
  dsimp only [u, v] at *
  nlinarith

end Icosahedral.Packed
end
