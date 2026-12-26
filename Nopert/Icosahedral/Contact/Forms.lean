module
public import Nopert.Icosahedral.Contact.Eval
public import Nopert.Icosahedral.Separation.Gap

@[expose] public section
namespace Icosahedral.Contact
open Matrix Cayley
open scoped Matrix

abbrev Vec (R : Type) := Fin 3 → R

section
variable {R : Type} [CommRing R]

def cp (x y : Vec R) : Vec R :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

def form (i j k w p t : Vec R) : Form R :=
  let l (x : Vec R) := 40 * (w ⬝ᵥ cp x p)
  let q (x y : Vec R) := 2*(w ⬝ᵥ x)*(p ⬝ᵥ y) - (x ⬝ᵥ y)*(w ⬝ᵥ (p+t))
  ⟨400*(w ⬝ᵥ (p-t)),l i,l j,l k,q i i,q i j+q j i,q i k+q k i,
    q j j,q j k+q k j,q k k⟩

def applyVec {S : Type} (f : R → S) (v : Vec R) : Vec S := fun i => f (v i)

theorem cp_map {S : Type} [CommRing S] (f : R →+* S) (x y : Vec R) :
    applyVec f (cp x y) = cp (applyVec f x) (applyVec f y) := by
  funext a
  fin_cases a <;> simp [applyVec,cp]

theorem form_map {S : Type} [CommRing S] (f : R →+* S) (i j k w p t : Vec R) :
    (form i j k w p t).map f = form (applyVec f i) (applyVec f j) (applyVec f k)
      (applyVec f w) (applyVec f p) (applyVec f t) := by
  simp [form,Form.map,cp,applyVec,dotProduct,Fin.sum_univ_three,map_ofNat]

end

noncomputable section
abbrev V := Vec ℝ

def mix (i j k : V) (v : Params ℝ) : V := v.x • i + v.y • j + v.z • k

def denom (D : V) := cayleyDenom (D 0) (D 1) (D 2)

theorem form_eval (v : Params ℝ) (r : ℝ) (i j k w p t : V) :
    let D := (r/20) • mix i j k v
    (form i j k w p t).eval v r = 400 * denom D * (w ⬝ᵥ (cayV D *ᵥ p - t)) := by
  intro D
  let u := mix i j k v
  let L := w ⬝ᵥ cp u p
  let Q := 2*(w ⬝ᵥ u)*(p ⬝ᵥ u) - (u ⬝ᵥ u)*(w ⬝ᵥ (p+t))
  have line : (form i j k w p t).linear v = 40*L := by
    simp [form,Form.linear,L,u,mix,cp,dotProduct,Fin.sum_univ_three]
    ring
  have quad : (form i j k w p t).quadratic v = Q := by
    simp only [form,Form.quadratic,Q,u,mix,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul]
    ring
  rw [Form.eval,line,quad]
  change 400*(w ⬝ᵥ (p-t)) + r*(40*L+r*Q) =
    400*denom ((r/20) • u)*(w ⬝ᵥ (cayV ((r/20) • u) *ᵥ p - t))
  rw [dotProduct_sub, dotProduct_sub, mul_assoc 400 (denom _) _, mul_sub (denom _)]
  unfold denom cayV
  have clear (x y z : ℝ) : cayleyDenom x y z * (w ⬝ᵥ (cayleyMatrix x y z *ᵥ p)) =
      w ⬝ᵥ (cayleyNumeratorMatrix x y z *ᵥ p) := by
    rw [cayleyNumeratorMatrix_eq_denom_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [clear]
  simp [L,Q,cp,cayleyDenom,cayleyNumeratorMatrix,dotProduct,Fin.sum_univ_three]
  ring

theorem normal_eval (d n a b t : V) (x y : ℝ) :
    (cp d (n + x • a + y • b)) ⬝ᵥ t =
      cp d n ⬝ᵥ t + x*(cp d a ⬝ᵥ t) + y*(cp d b ⬝ᵥ t) := by
  simp [cp,dotProduct,Fin.sum_univ_three]
  ring

theorem cp_perp (d n : V) : n ⬝ᵥ cp d n = 0 := by
  simp [cp,dotProduct,Fin.sum_univ_three]
  ring

end
end Icosahedral.Contact
end
