module
public import Nopert.Icosahedral.Contact.Switch
public import Nopert.Icosahedral.Chamber

@[expose] public section

/-! Coordinate frames for the contact charts. Both solids use the diagonal
frame at the chamber wall. The two tilted frames handle the RID contacts
near a fivefold axis. -/

namespace Icosahedral.Contact
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

abbrev Z := Vec Golden

def N : Chart → Z
  | .diagonal => ![⟨10,-2⟩,⟨-10,6⟩,20]
  | .lower => ![0,⟨-40,20⟩,20]
  | .upper => ![0,10,20]

def Y : Chart → Z
  | .diagonal => ![⟨10,-10⟩,20,0]
  | .lower => ![0,85,0]
  | .upper => ![0,30,0]

def J : Chart → Z
  | .diagonal => ![-20,⟨10,-10⟩,⟨30,-10⟩]
  | _ => ![20,0,0]

def K : Chart → Z
  | .diagonal => Y .diagonal
  | .lower => ![0,20,⟨40,-20⟩]
  | .upper => ![0,20,-10]

abbrev ev := applyVec Golden.valHom

def dir (m : Chart) (x y z : ℝ) := (1/20:ℝ) •
  (x • ev (J m) + y • ev (K m) + z • ev (N m))

theorem five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem five3 : Real.sqrt 5 ^ 3 = 5*Real.sqrt 5 := by rw [pow_succ,five]

theorem golden (a b : ℤ) :
    Golden.valHom ⟨a,b⟩ = (a:ℝ) + b * Real.sqrt 5 := rfl

theorem sqrt_bounds : 2.236 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2.237 := by
  constructor <;> nlinarith [five,Real.sqrt_nonneg 5]

theorem expand (m : Chart) (x y z : ℝ) :
    x^2+y^2+z^2 ≤ dir m x y z ⬝ᵥ dir m x y z := by
  have he : dir m x y z ⬝ᵥ dir m x y z = x^2+y^2+z^2 +
      match m with
      | .diagonal => (5-2*Real.sqrt 5)*x^2 + (3-Real.sqrt 5)/2*y^2 + (1-2*Real.sqrt 5/5)*z^2
      | .upper => (y^2+z^2)/4
      | .lower => (9-4*Real.sqrt 5)*(y^2+z^2) := by
    cases m <;> norm_num [dir,ev,applyVec,J,K,N,Y,golden,map_ofNat,dotProduct,Fin.sum_univ_three] <;>
      ring_nf <;> simp only [five] <;> ring
  rw [he]
  apply le_add_of_nonneg_right
  have h := sqrt_bounds.2
  have a : 0 ≤ 5-2*Real.sqrt 5 := by linarith
  have b : 0 ≤ 3-Real.sqrt 5 := by linarith
  have c : 0 ≤ 1-2*Real.sqrt 5/5 := by linarith
  have d : 0 ≤ 9-4*Real.sqrt 5 := by linarith
  cases m <;> dsimp <;> positivity

theorem frame (m : Chart) (d : V) : ∃ x y z, d = dir m x y z := by
  let r := Real.sqrt 5
  cases m
  · refine ⟨(-(3+r)*d 0-(1+r)*d 1+2*d 2)/8,(-2*r*d 0+(5+r)*d 1)/10,
      (2*d 0+(r-1)*d 1+(5+r)*d 2)/8,?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,Y,golden,map_ofNat,r] <;>
      ring_nf <;> simp only [five] <;> ring
  · refine ⟨d 0,(d 1-(r-2)*d 2)/(1+(r-2)^2),(d 2+(r-2)*d 1)/(1+(r-2)^2),?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,golden,map_ofNat,r] <;> field_simp <;> ring
  · refine ⟨d 0,(4*d 1-2*d 2)/5,(4*d 2+2*d 1)/5,?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,map_ofNat] <;> ring

def slopeV (a b : ℝ) : V := ![a,b,1]

theorem ray_look {R : Sep.Mat} {a b : ℝ} {n : V} (look : Looks R (slopeV a b))
    (eq : n = (20:ℝ) • slopeV a b) : Looks R n := by
  obtain ⟨c,hc⟩ := look
  exact ⟨c/20,by rw [eq,smul_smul,div_mul_cancel₀ _ (by norm_num),hc]⟩

theorem view_slopes (u v : ℝ) (hd : 0 < 1-(u*u+v*v))
    (hc : InChamber (outerRot u v 2)) :
    let d := 1-(u*u+v*v)
    Looks (outerRot u v) (slopeV (2*u/d) (2*v/d)) ∧
      phi^2*(2*u/d) + phi*(2*v/d) ≤ 1 := by
  obtain ⟨a,b,c⟩ := outerRot_row2 u v
  let t := (1-(u*u+v*v))/(1+u^2+v^2)
  have ht : 0 < t := div_pos hd (by positivity)
  have he : outerRot u v 2 = t • slopeV (2*u/(1-(u*u+v*v))) (2*v/(1-(u*u+v*v))) := by
    funext i
    have cancel (x : ℝ) : t*(x/(1-(u*u+v*v))) = x/(1+u^2+v^2) := by
      unfold t
      rw [div_mul_div_comm,mul_comm _ x,mul_div_mul_right _ _ hd.ne']
    fin_cases i <;> simp [a,b,c,slopeV,cancel]
    unfold t
    ring
  refine ⟨⟨t,he⟩,?_⟩
  have h := hc.2.2
  rw [he] at h
  simp [slopeV] at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

end
end Icosahedral.Contact
end
