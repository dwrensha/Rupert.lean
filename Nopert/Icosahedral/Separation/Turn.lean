module
public import Nopert.Icosahedral.Separation.Gap
public import Nopert.Icosahedral.ChamberOrbit
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section
namespace Icosahedral.Sep
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

private theorem trace_identity (n : V) (x y z : ℝ) :
    let d := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
    let H : Mat := Matrix.of fun i j => 2*n i*n j - d*(1 : Mat) i j
    let Q := cayleyNumeratorMatrix x y z
    trace (H * Q * rot 54) - d * trace Q = 4*((n 2 + n 0*y - n 1*x)^2 - d) := by
  simp [rot_z,cayleyNumeratorMatrix,trace,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem turn_bound (u v : ℝ) (q : V)
    (hw : trace (hp u v true * cayV q * rot 54) ≤ trace (cayV q)) :
    u*q 1 - v*q 0 ≤ u^2+v^2 := by
  let R := outerRot u v
  let n := R 2
  have hR := outerRot_mem_SO3 u v
  have hn : n 0^2 + n 1^2 + n 2^2 = 1 := by
    have h := congrFun (congrFun (SO3_mul_transpose hR) 2) 2
    simpa [n,R,Matrix.mul_apply,Fin.sum_univ_three,pow_two] using h
  have he : (Matrix.of fun i j => 2*n i*n j - (1:ℝ)*(1 : Mat) i j) = hp u v true := by
    ext i j
    have h := congrFun (congrFun (SO3_transpose_mul hR) i) j
    change (Rᵀ * R) i j = _ at h
    change 2*n i*n j - 1*(1 : Mat) i j = (Rᵀ * ZR * R) i j
    rw [← h]
    simp [n,ZR,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  have ht := trace_identity n (q 0) (q 1) (q 2)
  dsimp only at ht
  rw [hn,he,cayleyNumeratorMatrix_eq_denom_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_smul] at ht
  have hle : (n 2 + n 0*q 1 - n 1*q 0)^2 ≤ 1 := by
    simp only [smul_eq_mul,one_mul] at ht
    have hq := mul_le_mul_of_nonneg_left hw (cayleyDenom_pos (q 0) (q 1) (q 2)).le
    unfold cayV at hq
    linarith only [ht,hq]
  have upper : n 2 + n 0*q 1 - n 1*q 0 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa only [one_pow] using hle
  obtain ⟨h0,h1,h2⟩ := outerRot_row2 u v
  simp only [n,R,h0,h1,h2] at upper
  field_simp at upper
  linarith only [upper]

theorem turn_sound {c : Cell} {u v x y z r h : ℝ} (hU : 0 < (c.U:ℝ))
    (hc : Inside c u v x y z r h) (hh : 0 < h) (ok : turn c = true) :
    let Q := cayV (radiusVec c.U x y z r h)
    trace (hp (h*u/(c.U:ℝ)^2) (h*v/(c.U:ℝ)^2) true * Q * rot 54) ≤ trace Q → False := by
  intro Q win
  let U : ℝ := c.U
  let F := fun a b p q t : ℝ => t*(a*q-b*p)-U*(a*a+b*b)
  obtain ⟨i,hi,hi'⟩ := extreme hc.hu (fun a => F a v x y r) U hU.le (by intros; unfold F; ring)
  obtain ⟨j,hj,hj'⟩ := extreme hc.hv (fun b => F i b x y r) U hU.le (by intros; unfold F; ring)
  obtain ⟨p,hp,hp'⟩ := affine hc.hx (fun a => F i j a y r) (by intros; unfold F; ring)
  obtain ⟨q,hq,hq'⟩ := affine hc.hy (fun a => F i j p a r) (by intros; unfold F; ring)
  obtain ⟨t,ht,ht'⟩ := affine hc.hr (F i j p q) (by intros; unfold F; ring)
  simp only [turn,ends_iff,decide_eq_true_eq] at ok
  have low : 0 < F i j p q t := sub_pos.mpr (by unfold U; exact_mod_cast ok i hi j hj p hp q hq t ht)
  have high := turn_bound _ _ (radiusVec c.U x y z r h) win
  have pos := low.trans_le (ht'.trans (hq'.trans (hp'.trans (hj'.trans hi'))))
  simp [radiusVec] at high
  field_simp at high
  unfold F U at pos
  linarith only [high,pos]

end
end Icosahedral.Sep
end
