module
public import Nopert.DeltoidalHexecontahedron.Roots
public import Nopert.DeltoidalHexecontahedron.LocalSound
public import Nopert.Cayley.Soundness.KBoxes

@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact Matrix Cayley Cayley.Pack Noperthedron
open scoped Matrix
noncomputable section

def ray (m : Nat) (a b : ℝ) := ev (N m) + a • ev (X m) + b • ev (Y m)
def dir (m : Nat) (x y z : ℝ) :=
  (1/20:ℝ) • (x • ev (J m) + y • ev (K m) + z • ev (N m))

def ratios (s a b : ℝ) (d : V) : Params ℝ := ⟨s,a,b,d 0,d 1,d 2⟩

theorem face_mem (m : Nat) (i : Fin 6) (j : Fin 3) (s a b x y : ℝ)
    (hs : (initial m j).s.Has s) (ha : (initial m j).a.Has a) (hb : (initial m j).b.Has b)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    InBox (root m i j) (ratios s a b (faceR i x y)) := by
  have full (z : ℝ) (hz : |z| ≤ 1) : I.Has ⟨-unit,unit⟩ z := by
    obtain ⟨l,h⟩ := abs_le.mp hz
    simpa [I.Has] using And.intro (mul_le_mul_of_nonneg_right l posUnit.le)
      (mul_le_mul_of_nonneg_right h posUnit.le)
  have hp : (pt 1).Has 1 := by simpa using point 1
  have hn : (pt (-1)).Has (-1) := by simpa using point (-1)
  have fixed : (initial m j).x = ⟨-unit,unit⟩ ∧ (initial m j).y = ⟨-unit,unit⟩ ∧
      (initial m j).z = ⟨-unit,unit⟩ := by
    fin_cases j <;> unfold initial <;> split <;> exact ⟨rfl,rfl,rfl⟩
  fin_cases i <;> refine ⟨hs,ha,hb,?_,?_,?_⟩ <;>
    simp only [root,Params.set,ratios,faceR,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    norm_num [fixed.1,fixed.2.1,fixed.2.2] <;> first | exact full x hx | exact full y hy | exact hp | exact hn

private theorem normalize (r a b : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmax : max (max r a) b ≤ 1/20) :
    ∃ h s u w : ℝ, 0 ≤ h ∧ h ≤ 1/20 ∧ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
      0 ≤ w ∧ w ≤ 1 ∧ (s = 1 ∨ u = 1 ∨ w = 1) ∧ r = h*s ∧ a = h*u ∧ b = h*w ∧
      (h = 0 → s = 0) := by
  let h := max (max r a) b
  have rh : r ≤ h := (le_max_left _ _).trans (le_max_left _ _)
  have ah : a ≤ h := (le_max_right _ _).trans (le_max_left _ _)
  have bh : b ≤ h := le_max_right _ _
  rcases (hr.trans rh).eq_or_lt with z|pos
  · refine ⟨0,0,1,0,?_⟩
    simp [show r = 0 by linarith, show a = 0 by linarith, show b = 0 by linarith]
  refine ⟨h,r/h,a/h,b/h,pos.le,hmax,div_nonneg hr pos.le,(div_le_one pos).mpr rh,
    div_nonneg ha pos.le,(div_le_one pos).mpr ah,div_nonneg hb pos.le,(div_le_one pos).mpr bh,
    ?_,by field_simp,by field_simp,by field_simp,fun e => (pos.ne' e).elim⟩
  simp only [div_eq_one_iff_eq pos.ne']
  rcases max_choice (max r a) b with e|e
  · rcases max_choice r a with f|f
    · exact .inl (e.trans f).symm
    · exact .inr (.inl (e.trans f).symm)
  · exact .inr (.inr e.symm)

theorem turn_eq (m : Nat) (v : Params ℝ) (h : ℝ) :
    let n := view m v h
    let w := ev (N m)
    h^2 * turnValue m v =
      20 * (2*score n w (shift m v h) - n ⬝ᵥ n - w ⬝ᵥ w) := by
  have lin (a b c : V) (x y z : ℝ) :
      cp ((x:ℝ) • a + y • b + z • c) c = x • cp a c + y • cp b c := by
    funext i; fin_cases i <;> simp [cp] <;> ring
  have sm (a c : V) (x : ℝ) : cp (x • a) c = x • cp a c := by
    funext i; fin_cases i <;> simp [cp] <;> ring
  have perp (a c : V) : c ⬝ᵥ cp a c = 0 := cp_perp a c
  have ed (a b : Z) : Golden.valHom (a ⬝ᵥ b) = ev a ⬝ᵥ ev b := by
    simp [ev,applyVec,dotProduct,Fin.sum_univ_three]
  simp only [turnValue,turnForm,Form.map,map_mul,map_neg,map_ofNat,ed,ev,cp_map,
    score,shift,view,mix,sm,lin,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,perp]
  simp only [dotProduct_comm (applyVec Golden.valHom (Y m)) (applyVec Golden.valHom (X m)),
    dotProduct_comm (applyVec Golden.valHom (N m)) (applyVec Golden.valHom (X m)),
    dotProduct_comm (applyVec Golden.valHom (N m)) (applyVec Golden.valHom (Y m))]
  ring


private theorem ratio_root {m : Nat} (hm : m < 8) (s a b : ℝ)
    (hs : 0 ≤ s) (us : s ≤ 1) (ha : 0 ≤ a) (ua : a ≤ 1) (hb : 0 ≤ b) (ub : b ≤ 1)
    (e : s = 1 ∨ a = 1 ∨ b = 1) :
    ∃ j : Fin 3, (initial m j).s.Has s ∧ (initial m j).a.Has a ∧ (initial m j).b.Has b := by
  have h (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1) : I.Has ⟨0,unit⟩ x := by
    simp only [I.Has,Int.cast_zero]
    exact ⟨mul_nonneg hl posUnit.le, mul_le_of_le_one_left posUnit.le hu⟩
  have hp : (pt 1).Has 1 := by simpa using point 1
  rcases e with e|e|e
  · refine ⟨0,?_⟩
    simp only [initial,hm,ite_true,e]
    exact ⟨hp,h a ha ua,h b hb ub⟩
  · refine ⟨1,?_⟩
    simp only [initial,hm,ite_true,e]
    exact ⟨h s hs us,hp,h b hb ub⟩
  · refine ⟨2,?_⟩
    simp only [initial,hm,ite_true,e]
    exact ⟨h s hs us,h a ha ua,hp⟩

theorem cap_sound {m : Nat} (hm : m < 8) (ok : Complete m) {R : Sep.Mat} (hr : R ∈ SO3)
    (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1/20) (hb : 0 ≤ b ∧ b ≤ 1/20)
    (look : Looks R (ray m a b)) (d : V) (hd : ∀ i, |d i| ≤ 1/20)
    (win : 2*score (ray m a b) (ev (N m)) (dir m (d 0) (d 1) (d 2)) ≤
      ray m a b ⬝ᵥ ray m a b + ev (N m) ⬝ᵥ ev (N m)) :
    ¬ RupPair R (R * (cayV (dir m (d 0) (d 1) (d 2)) * base m)) := by
  obtain ⟨i,hi,r,x,y,l,u,hx,hy,rfl⟩ := exists_face d _ hd
  obtain ⟨h,s,a',b',hn,hu,hs,us,la,ua,lb,ub,face,er,ea,eb,zero⟩ :=
    normalize r a b l ha.1 hb.1 (max_le (max_le u ha.2) hb.2)
  obtain ⟨j,js,ja,jb⟩ := ratio_root hm s a' b' hs us la ua lb ub face
  let v := ratios s a' b' (faceR i x y)
  have mem : InBox (root m i j) v := face_mem m ⟨i,hi⟩ j s a' b' x y js ja jb hx hy
  have height_ok : (height m).Has h := by
    norm_num [height,hm,I.Has,unit]; constructor <;> linarith
  have he : dir m ((r • faceR i x y) 0) ((r • faceR i x y) 1) ((r • faceR i x y) 2) =
      shift m v h := by
    funext k; simp [shift,mix,v,ratios,dir,er]; ring
  have ve : ray m a b = view m v h := by rw [ea,eb]; rfl
  rw [he,ve] at win
  rw [ve] at look
  rw [he]
  refine sound (ok ⟨i,hi⟩ j) mem height_ok hs hn (fun _ => ?_) hr look
  rcases hn.eq_or_lt with eq|pos
  · have sz : v.s = 0 := zero eq.symm
    have e := turn_eq m v 1
    have se : shift m v 1 = 0 := by simp [shift,sz]
    have sc : score (view m v 1) (ev (N m)) 0 = view m v 1 ⬝ᵥ ev (N m) := by
      simp [score,cp,Fin.sum_univ_three,dotProduct]
    have l' := dot_pos (view m v 1 - ev (N m))
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm (ev (N m)) (view m v 1)] at l'
    dsimp only at e
    rw [se,sc] at e
    linarith only [e,l']
  · apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos pos)
    rw [turn_eq]
    linarith only [win]

end
end Icosahedral.DH.Local
end
