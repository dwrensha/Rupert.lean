module
public import Nopert.DeltoidalHexecontahedron.Flip
public import Nopert.Icosahedral.ChamberOrbit
@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact Cayley
noncomputable section

def Checked : Prop := ∀ m < 12, Complete m

variable {R : Sep.Mat} {d : V} {A B : ℝ}

private theorem cap (ok : Checked) (m : Nat) (hm : m < 5)
    (hr : R ∈ SO3) (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1/20) (hb : 0 ≤ b ∧ b ≤ 1/20)
    (look : Looks R (ray m a b)) (hd : d ⬝ᵥ d ≤ (1/20:ℝ)^2) :
    ¬ RupPair R (R * cayV d) := by
  intro fit
  have nz : ev (N m) ⬝ᵥ ev (N m) ≠ 0 := by
    unfold N
    split
    · exact pin_norm 0 (by decide)
    · norm_num [ev,applyVec,map_ofNat,dotProduct,Fin.sum_univ_three]
  obtain ⟨e,f,he,win⟩ := choose_center hr look nz fit
  have first : ¬ RupPair R (R * cayV e) := by
    obtain ⟨u,hu,eu⟩ := components m e (he.trans hd)
    have eq : base m = 1 := by
      rw [base,anchor,ite_eq_left hm,evalM_smul,map_one,map_ofNat,smul_smul]
      norm_num
    rw [← eu] at win ⊢
    simpa only [eq,mul_one] using cap_sound (by omega) (ok m (by omega)) hr a b ha hb look u hu win
  rcases f with f|f
  · exact first f
  by_cases small : m < 2
  · have eq : Q 0 (ev (N m)) = rot 54 := by
      rw [rot_z]
      ext i j
      have hw : wall m = false := by simp [wall,small.not_ge]
      fin_cases i <;> fin_cases j <;>
        norm_num [N,hw,ev,applyVec,Q,num,dotProduct,Fin.sum_univ_three,map_ofNat]
    rw [eq,← Matrix.mul_assoc] at f
    have ff := symmetries.rupPair_inner_rot (inverseIndex 54) f
    rw [rot_inverse,Matrix.mul_assoc,rot_orthogonal,mul_one] at ff
    exact first ff
  have nw : N (m+3) = N m := by interval_cases m <;> rfl
  have re : ray (m+3) a b = ray m a b := by interval_cases m <;> rfl
  have be : Q 0 (ev (N m)) = base (m+3) := by
    interval_cases m <;> exact pin_eq 0 (by decide)
  obtain ⟨u,hu,eu⟩ := components (m+3) e (he.trans hd)
  rw [← eu,be] at f
  rw [← re,← nw,← eu] at win
  rw [← re] at look
  exact cap_sound (by omega) (ok (m+3) (by omega)) hr a b ha hb look u hu win f

theorem axial (ok : Checked) (hr : R ∈ SO3) (look : Looks R (slopeV A B))
    (ha : 0 ≤ A ∧ A ≤ 50/1000) (hb : 0 ≤ B ∧ B ≤ 50/1000)
    (hd : d ⬝ᵥ d ≤ (1/20:ℝ)^2) : ¬ RupPair R (R * cayV d) := by
  let r := Real.sqrt 5
  let t := (5-r)/2
  have ht : 1 ≤ t := by unfold t r; linarith [sqrt_bounds.2]
  rcases le_total (t*A) B with h|h
  · refine cap ok 1 (by decide) hr A (B-t*A) ⟨ha.1,by linarith⟩
      ⟨by linarith, by nlinarith [ha.1]⟩ (ray_look look ?_) hd
    funext i
    fin_cases i <;> norm_num [ray,N,X,Y,wall,K,ev,applyVec,edge0,t,r,golden,slopeV,map_ofNat] <;> ring
  · let b := (5+r)*B/10
    have e : b*t = B := by
      unfold b t r; ring_nf; simp only [five]; ring
    have low : 0 ≤ b := by unfold b r; have := hb.1; positivity
    have le : b ≤ A := le_of_mul_le_mul_right (e.le.trans (by linarith)) (by linarith)
    refine cap ok 0 (by decide) hr (A-b) b ⟨sub_nonneg.mpr le,by linarith⟩
      ⟨low,by linarith⟩ (ray_look look ?_) hd
    funext i
    fin_cases i <;> norm_num [ray,N,X,Y,wall,J,ev,applyVec,edge0,b,r,golden,slopeV,map_ofNat] <;>
      ring_nf; simp only [five]; ring


/-- Three sectors meet on the chamber wall. Their boundary rays follow
the two changes of supporting edge through this view. -/
theorem diagonal (ok : Checked) (hr : R ∈ SO3) (look : Looks R (slopeV A B))
    (ch : phi^2*A + phi*B ≤ 1)
    (ha : 258/1000 ≤ A ∧ A ≤ 307/1000) (hb : 135/1000 ≤ B ∧ B ≤ 200/1000)
    (hd : d ⬝ᵥ d ≤ (1/20:ℝ)^2) : ¬ RupPair R (R * cayV d) := by
  let r := Real.sqrt 5
  let x := A-(5-r)/10
  let y := B-(-5+3*r)/10
  let u := (5+3*r)/10
  let t := (5-r)/10
  let w := -(u*x + (5+r)/10*y)
  let l := t*x+u*y
  let z := u*x-t*y
  have h5 : r^2 = 5 := five
  have hl : 2.236 ≤ r := sqrt_bounds.1
  have hu : r ≤ 2.237 := sqrt_bounds.2
  have hx : -0.0185 ≤ x ∧ x ≤ 0.031 := by unfold x; constructor <;> linarith
  have hy : -0.0361 ≤ y ∧ y ≤ 0.0293 := by unfold y; constructor <;> linarith
  have bounds (q a b : ℝ) (lo : a ≤ 0) (hi : 0 ≤ b) (h : a ≤ q ∧ q ≤ b) :
      2.237*a ≤ r*q ∧ r*q ≤ 2.237*b := by
    constructor
    · exact (mul_le_mul_of_nonpos_right hu lo).trans (mul_le_mul_of_nonneg_left h.1 (by linarith))
    · exact (mul_le_mul_of_nonneg_left h.2 (by linarith : 0 ≤ r)).trans
        (mul_le_mul_of_nonneg_right hu hi)
  have rx := bounds _ _ _ (by norm_num) (by norm_num) hx
  have ry := bounds _ _ _ (by norm_num) (by norm_num) hy
  have hw : 0 ≤ w ∧ w ≤ 1/20 := by
    constructor
    · have eq : w = r/5*(1-(phi^2*A+phi*B)) := by
        unfold w u x y phi r
        ring_nf; simp only [five,five3]; ring
      rw [eq]
      exact mul_nonneg (by linarith) (by linarith)
    · unfold w u; linarith
  by_cases left : 0 ≤ l
  · refine cap ok 2 (by decide) hr l w ⟨left,by unfold l u t; linarith [mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ 5-r)]⟩ hw (ray_look look ?_) hd
    funext i
    fin_cases i <;> norm_num [ray,N,X,Y,wall,K,Icosahedral.Contact.N,Icosahedral.Contact.K,Icosahedral.Contact.Y,ev,applyVec,edge1,l,w,u,t,x,y,r,golden,slopeV,
      map_ofNat] <;> ring_nf <;> simp only [five,five3] <;> ring
  by_cases right : 0 ≤ z
  · refine cap ok 4 (by decide) hr w z hw ⟨right,by unfold z u t; linarith [mul_le_mul_of_nonneg_left hy.1 (by linarith : 0 ≤ 5-r)]⟩ (ray_look look ?_) hd
    funext i
    fin_cases i <;> norm_num [ray,N,X,Y,wall,K,Icosahedral.Contact.N,Icosahedral.Contact.K,Icosahedral.Contact.Y,ev,applyVec,edge2,z,w,u,t,x,y,r,golden,slopeV,
      map_ofNat] <;> ring_nf; simp only [five]; ring
  let a := -((5+2*r)/10)*x+r/10*y
  let b := -(r/10)*x-(5+2*r)/10*y
  have ea : a = (1+r)/4*(-z) := by unfold a z u t; ring_nf; rw [h5]; ring
  have eb : b = (1+r)/4*(-l) := by unfold b l u t; ring_nf; rw [h5]; ring
  have pa : 0 ≤ a := ea.symm ▸ mul_nonneg (by linarith : 0 ≤ (1+r)/4) (by linarith : 0 ≤ -z)
  have pb : 0 ≤ b := eb.symm ▸ mul_nonneg (by linarith : 0 ≤ (1+r)/4) (by linarith : 0 ≤ -l)
  refine cap ok 3 (by decide) hr a b ⟨pa,by unfold a; linarith⟩ ⟨pb,by unfold b; linarith⟩
    (ray_look look ?_) hd
  funext i
  fin_cases i <;> norm_num [ray,N,X,Y,wall,Icosahedral.Contact.N,ev,applyVec,edge1,edge2,a,b,x,y,r,golden,slopeV,
    map_ofNat] <;> ring_nf <;> simp only [five,five3] <;> ring

end
end Icosahedral.DH.Local
end
