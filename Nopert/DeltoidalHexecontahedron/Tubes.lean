module
public import Nopert.DeltoidalHexecontahedron.Caps
@[expose] public section

namespace Icosahedral.DH.Local
open Icosahedral.Contact Cayley Cayley.Pack
noncomputable section

def HasVec (a : IV) (x : V) := ∀ i, (a i).Has (x i)

variable {u v : IV} {x y : V}

theorem has_cross (a : HasVec u x) (b : HasVec v y) : HasVec (crossI u v) (cp x y) := by
  intro i
  fin_cases i <;> simp only [crossI,v3,cp,sub_eq_add_neg] <;>
    exact ((a _).mul (b _)).add ((a _).mul (b _)).neg

theorem has_dot (a : HasVec u x) (b : HasVec v y) : (dotI u v).Has (x ⬝ᵥ y) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

theorem has_norm (a : HasVec u x) : (normI u).Has (x ⬝ᵥ x) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact ((a 0).sq.add (a 1).sq).add (a 2).sq

theorem close_sound {n r : V} {i : Nat} {k : ℤ} (hi : i < 3) (hk : 0 < k)
    (hn : HasVec u n) (hr : HasVec v r) (ok : closeI u v i k = true) :
    let m := ev (pin i)
    let w := score n m r
    let d := w⁻¹ • alt n m r
    0 < w ∧ d ⬝ᵥ d ≤ (1/(k:ℝ))^2 := by
  intro m w d
  let mi := pinI i
  let t := fun j => mi j + crossI v mi j
  let a := fun j => dotI v mi * u j + -(crossI u t j)
  have hm : HasVec mi m := by
    intro j
    have he : pinI i j = enclose (pin i j) := by interval_cases i <;> fin_cases j <;> rfl
    rw [show mi j = enclose (pin i j) from he]
    exact enclose_has _
  have ht : HasVec t (m + cp r m) := fun j => (hm j).add (has_cross hr hm j)
  have hw : (dotI u t).Has w := has_dot hn ht
  have ha : HasVec a (alt n m r) := by
    intro j
    simp only [alt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
    exact ((has_dot hr hm).mul (hn j)).add (has_cross hn ht j).neg
  have cond : 0 < (dotI u t).lo ∧ k*k*(normI a).hi ≤ (dotI u t).sq.lo := of_decide_eq_true ok
  have pos := hw.pos cond.1
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have cmp : (k:ℝ)*k*(normI a).hi ≤ (dotI u t).sq.lo := by exact_mod_cast cond.2
  have bound : (k:ℝ)^2 * (alt n m r ⬝ᵥ alt n m r) ≤ w^2 := by
    apply le_of_mul_le_mul_right _ posUnit
    rw [pow_two,pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (has_norm ha).2 (mul_self_nonneg _)).trans
      (cmp.trans hw.sq.1)
  refine ⟨pos,?_⟩
  simp only [d,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,inv_pow,one_div]
  rw [inv_mul_le_iff₀ (sq_pos_of_pos pos),← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos pk),mul_comm]
  exact bound

theorem interval_has {l h k : ℤ} (hk : 0 < k) {z : ℝ} (hz : l/(k:ℝ) ≤ z ∧ z ≤ h/(k:ℝ)) :
    (interval l h k).Has z := by
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have floor (i : ℤ) : (↑(i/k) : ℝ)*k ≤ i := by
    exact_mod_cast Int.ediv_mul_le i hk.ne'
  have a := mul_le_mul_of_nonneg_right ((div_le_iff₀ pk).mp hz.1) posUnit.le
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ pk).mp hz.2) posUnit.le
  have lo := floor (l*unit)
  have hi := floor (-h*unit)
  rw [Int.cast_mul] at lo
  rw [Int.cast_mul,Int.cast_neg] at hi
  unfold I.Has interval
  dsimp only
  rw [Int.cast_neg]
  constructor <;> apply le_of_mul_le_mul_right _ pk <;> linarith only [lo,hi,a,b]

theorem tube (ok : Checked) (m i : Nat) (hm : 8 ≤ m ∧ m < 12) (hi : i < 3)
    (eq : anchor m = center i)
    {l h c k : ℤ} (lim : limits m = (l,h,c,k)) (hk : 0 < k)
    {R : Sep.Mat} {A B : ℝ} {n r : V} (hr : R ∈ SO3)
    (look : Looks R (slopeV A B)) (look' : Looks R n)
    (ha : l/1000 ≤ A ∧ A ≤ h/1000) (hb : 0 ≤ B ∧ B ≤ c/1000)
    (hn : HasVec u n) (hp : HasVec v r) (test : closeI u v i k = true) :
    ¬ RupPair R (R * cayV r) := by
  intro fit
  obtain ⟨pos,dist⟩ := close_sound hi hk hn hp test
  have f := flip hr look' (pin_norm i hi) pos.ne' fit
  rw [pin_eq i hi,← eq] at f
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨j,hj,s,x,y,hs,us,hx,hy,e⟩ := exists_face _ _ (coord_bound _ (by positivity) dist)
  rw [← e] at f
  let p := ratios s A B (faceR j x y)
  have init : initial m 0 = ⟨interval 0 1 k,interval l h 1000,interval 0 c 1000,
      ⟨-unit,unit⟩,⟨-unit,unit⟩,⟨-unit,unit⟩⟩ := by
    simp [initial,not_lt.mpr hm.1,lim]
  have mem : InBox (root m j 0) p := by
    apply face_mem m ⟨j,hj⟩ 0 s A B x y _ _ _ hx hy
    · simp only [Fin.val_zero,init]; apply interval_has hk; simpa using And.intro hs us
    · simp only [Fin.val_zero,init]; apply interval_has (by norm_num : (0:ℤ) < 1000); simpa using ha
    · simp only [Fin.val_zero,init]; apply interval_has (by norm_num : (0:ℤ) < 1000); simpa using hb
  have hw : wall m = false := by simp [wall,not_lt.mpr hm.1]
  have view_eq : view m p 1 = (20:ℝ) • slopeV A B := by
    have low := hm.1
    have high := hm.2
    have ex : X m = J m := by interval_cases m <;> rfl
    have ey : Y m = K m := by interval_cases m <;> rfl
    funext k
    fin_cases k <;> norm_num [view,p,ratios,slopeV,ev,applyVec,ex,ey,J,K,N,hw,map_ofNat] <;> ring
  have he : s • faceR j x y = shift m p 1 := by
    refine (cartesian m hw _).symm.trans ?_
    funext k; simp [shift,mix,p,ratios,dir]; ring
  rw [he] at f
  have height_ok : (height m).Has 1 := by simpa [height,not_lt.mpr hm.1] using point 1
  exact sound (ok m hm.2 ⟨j,hj⟩ 0) mem height_ok hs zero_le_one
    (by omega) hr (ray_look look view_eq) f

end
end Icosahedral.DH.Local
end
