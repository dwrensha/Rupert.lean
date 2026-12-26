module
public import Nopert.Rhombicosidodecahedron.Contact.Center
public import Nopert.Rhombicosidodecahedron.Contact.Ranges
public import Nopert.Rhombicosidodecahedron.Contact.Switch

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley Matrix
noncomputable section

theorem components (m : Chart) (d : V) (hd : d ⬝ᵥ d ≤ (cap m)^2) :
    ∃ x y z, d = dir m x y z ∧ |x| ≤ cap m ∧ |y| ≤ cap m ∧ |z| ≤ cap m := by
  obtain ⟨x,y,z,rfl⟩ := frame m d
  have h := (expand m x y z).trans hd
  have hp : 0 ≤ cap m := by unfold cap; split <;> norm_num
  refine ⟨x,y,z,rfl,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ hp <;> rw [sq_abs] <;> nlinarith

variable {R : Icosahedral.Sep.Mat} {p : V} {A B : ℝ}

theorem diagonal (ok : Complete .diagonal) (hr : R ∈ SO3) (look : Looks R (slopeV A B))
    (ch : phi^2*A + phi*B ≤ 1)
    (ha : 239/1000 ≤ A ∧ A ≤ 314/1000) (hb : 134/1000 ≤ B ∧ B ≤ 208/1000)
    (hp : p ⬝ᵥ p ≤ (1/16:ℝ)^2) : ¬ RupPair R (R * cayV p) := by
  let r := Real.sqrt 5
  let a := ((5-r)-(5+r)*A-2*r*B)/10
  let b := ((5+r)*B-2*r*A)/10
  obtain ⟨l,u⟩ := sqrt_bounds
  have low : 0 ≤ a := by
    have e : a = ((5-r)/10)*(1-(phi^2*A+phi*B)) := by
      unfold a r phi
      ring_nf
      simp only [five,five3]
      ring
    rw [e]
    exact mul_nonneg (by unfold r; linarith) (by linarith)
  have ma : 2.236*(239/1000) ≤ r*A ∧ r*A ≤ 2.237*(314/1000) :=
    ⟨mul_le_mul l ha.1 (by norm_num) (Real.sqrt_nonneg _),
      mul_le_mul u ha.2 (by linarith) (by norm_num)⟩
  have mb : 2.236*(134/1000) ≤ r*B ∧ r*B ≤ 2.237*(208/1000) :=
    ⟨mul_le_mul l hb.1 (by norm_num) (Real.sqrt_nonneg _),
      mul_le_mul u hb.2 (by linarith) (by norm_num)⟩
  have high : a ≤ 1/16 := by unfold a; change 2.236 ≤ r at l; linarith
  have bd : |b| ≤ 1/16 := by rw [abs_le]; unfold b; constructor <;> linarith
  have view : Looks R (ray .diagonal a b) := by
    apply ray_look look
    funext i
    fin_cases i <;> norm_num [ray,slopeV,a,b,r,ev,applyVec,N,X,Y,map_ofNat,golden] <;>
      ring_nf <;> simp only [five] <;> ring
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := components .diagonal p hp
  have h := covered ok R hr a b x y z low high bd hx hy hz (by simp) view
  have eq : base .diagonal = 1 := by
    rw [base,anchor,evalM_smul,map_one,map_ofNat,smul_smul]
    norm_num
  rwa [eq,mul_one] at h

theorem lower (ok : Complete .lower) (hr : R ∈ SO3) (look : Looks R (slopeV A B))
    (ha : 0 ≤ A ∧ A ≤ 41/1000) (hb : 61/1000 ≤ B ∧ B ≤ 413/1000)
    {f : ℕ} (hp : (p-signed f q0) ⬝ᵥ (p-signed f q0) ≤ (1/24:ℝ)^2) :
    ¬ RupPair R (R * cayV p) := by
  intro rp
  obtain ⟨d,rp,hd⟩ := recenter (hp.trans (by norm_num)) rp
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := components .lower d (hd.trans hp)
  let b := 4*(B-(Real.sqrt 5-2))/17
  have view : Looks R (ray .lower A b) := by
    apply ray_look look
    funext i
    fin_cases i <;> norm_num [ray,slopeV,b,ev,applyVec,N,X,Y,map_ofNat,golden] <;> ring
  have h : |b| ≤ 1/24 := by
    unfold b
    rw [abs_le]
    constructor <;> linarith [sqrt_bounds.1,sqrt_bounds.2]
  exact covered ok R hr A b x y z ha.1 (ha.2.trans (by norm_num [cap])) h hx hy hz
    (by simp) view rp

theorem upper (ok : Complete .upper) (hr : R ∈ SO3) (look : Looks R (slopeV A B))
    (ha : 0 ≤ A ∧ A ≤ 45/1000) (hb : 407/1000 ≤ B ∧ B ≤ 590/1000)
    {f : ℕ} (hp : (p-signed f q0) ⬝ᵥ (p-signed f q0) ≤ (1/16:ℝ)^2) :
    ¬ RupPair R (R * cayV p) := by
  intro rp
  obtain ⟨d,rp,hd⟩ := recenter hp rp
  obtain ⟨e,rp,he,hs⟩ := choose hr look anchor_sym rp
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := components .upper e (he.trans (hd.trans hp))
  let b := (2*B-1)/3
  have view : Looks R (ray .upper A b) := by
    apply ray_look look
    funext i
    fin_cases i <;> norm_num [ray,slopeV,b,ev,applyVec,N,X,Y,map_ofNat] <;> ring
  have h : |b| ≤ 1/16 := by unfold b; rw [abs_le]; constructor <;> linarith
  refine covered ok R hr A b x y z ha.1 (ha.2.trans (by norm_num [cap])) h hx hy hz ?_ view rp
  intro _
  norm_num [score,slopeV,pole,cp,dir,ev,applyVec,J,K,N,map_ofNat,dotProduct,Fin.sum_univ_three] at hs
  unfold b
  linear_combination 4*hs

end
end Icosahedral.RID
end
