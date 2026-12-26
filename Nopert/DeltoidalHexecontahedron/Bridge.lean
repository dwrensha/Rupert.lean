module
public import Nopert.Icosahedral.RootBoxes
public import Nopert.DeltoidalHexecontahedron.Tubes
public import Nopert.Icosahedral.Contact.Ranges

@[expose] public section
namespace Icosahedral.DH
open Cayley Cayley.K Cayley.Pack Icosahedral.Contact Local

theorem rotation_has {b : KBox} {p : Fin 5 → ℝ} (hp : p ∈ b.pts)
    (sc : p2 b.K * scale b = unit) :
    HasVec (rotationI b) (rOf true b.face p) := by
  have r := inside hp sc 4
  have x := r.mul (inside hp sc 2)
  have y := r.mul (inside hp sc 3)
  have sg : (if b.face % 2 = 0 then rangeI b 4 else -rangeI b 4).Has
      (p 4 * (if b.face % 2 = 0 then 1 else -1)) := by
    split <;> simp only [mul_one,mul_neg] <;> first | exact r | exact r.neg
  intro i
  simp only [rotationI,gFace,rOf,faceR,ite_true]
  generalize b.face / 2 = k
  match k with
  | 0 | 1 | _+2 =>
    fin_cases i <;> simp only [v3,ite_true,ite_false,Nat.succ_ne_zero,reduceCtorEq,
      Pi.smul_apply,smul_eq_mul] <;> first | exact x | exact y | exact sg

theorem redirect_sound (done : Checked) {b : KBox} {p : Fin 5 → ℝ} {code : Nat}
    (hp : p ∈ b.pts) (ok : redirect b code = true) : Polyhedron.GlobalExcluded vertex b.face p := by
  intro _ _ _ _ _ hc _
  simp only [redirect,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨sc,pos⟩,ok⟩ := ok
  have u := inside hp sc 0
  have v := inside hp sc 1
  have hd := (point 1).add (u.sq.add v.sq).neg
  rw [Int.cast_one,← sub_eq_add_neg] at hd
  have hpos := hd.pos pos
  have hs := outerRot_mem_SO3 (p 0) (p 1)
  obtain ⟨look,ch⟩ := view_slopes _ _ hpos hc
  let d := 1-(p 0*p 0+p 1*p 1)
  let n : V := ![2*p 0,2*p 1,d]
  let ni : IV := v3 (pt 2*rangeI b 0) (pt 2*rangeI b 1) (pt 1 + -((rangeI b 0).sq + (rangeI b 1).sq))
  have hn : HasVec ni n := by
    intro i
    fin_cases i
    · simpa [ni,v3,n] using (point 2).mul u
    · simpa [ni,v3,n] using (point 2).mul v
    · simpa [ni,v3,n,d] using hd
  have look' : Looks (outerRot (p 0) (p 1)) n := by
    obtain ⟨a,ha⟩ := look
    refine ⟨a/d,?_⟩
    have nz : d ≠ 0 := hpos.ne'
    rw [ha]
    change a • slopeV (2*p 0/d) (2*p 1/d) = _
    funext i; fin_cases i <;> simp [n,slopeV] <;> field_simp
  have r := rotation_has hp sc
  have small (h : 400*(normI (rotationI b)).hi ≤ unit) :
      rOf true b.face p ⬝ᵥ rOf true b.face p ≤ (1/20:ℝ)^2 := by
    have hh : 400*((normI (rotationI b)).hi:ℝ) ≤ unit := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ posUnit
    linarith only [hh,(has_norm r).2]
  split at ok <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  · exact axial done hs look (by simpa using slope_bound u hd hpos ok.1.1)
      (by simpa using slope_bound v hd hpos ok.1.2) (small ok.2)
  · exact Local.diagonal done hs look ch (by simpa using slope_bound u hd hpos ok.1.1)
      (by simpa using slope_bound v hd hpos ok.1.2) (small ok.2)
  · exact tube done 8 0 (by decide) (by decide) rfl rfl (by decide) hs look look'
      (slope_bound u hd hpos ok.1.1) (by simpa [limits] using slope_bound v hd hpos ok.1.2) hn r ok.2
  · exact tube done 9 1 (by decide) (by decide) rfl rfl (by decide) hs look look'
      (slope_bound u hd hpos ok.1.1) (by simpa [limits] using slope_bound v hd hpos ok.1.2) hn r ok.2
  · exact tube done 10 2 (by decide) (by decide) rfl rfl (by decide) hs look look'
      (slope_bound u hd hpos ok.1.1) (by simpa [limits] using slope_bound v hd hpos ok.1.2) hn r ok.2
  · exact tube done 11 0 (by decide) (by decide) rfl rfl (by decide) hs look look'
      (slope_bound u hd hpos ok.1.1) (by simpa [limits] using slope_bound v hd hpos ok.1.2) hn r ok.2

end Icosahedral.DH
end
