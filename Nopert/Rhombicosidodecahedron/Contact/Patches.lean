module
public import Nopert.Rhombicosidodecahedron.Contact.Sound

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley

noncomputable section

def cap (m : Chart) : ℝ := if m = .lower then 1/24 else 1/16

def radius (m : Chart) (a x y z : ℝ) := max (max (max |x| |y|) |z|)
  (if m = .diagonal then 0 else a)

def Full (v : Params ℝ) : Prop :=
  (0 ≤ v.s ∧ v.s ≤ 1) ∧ (0 ≤ v.a ∧ v.a ≤ 1) ∧ |v.b| ≤ 1 ∧
  |v.x| ≤ 1 ∧ |v.y| ≤ 1 ∧ |v.z| ≤ 1

def Face (m : Chart) (v : Params ℝ) : Prop :=
  (v.x = 1 ∨ v.x = -1 ∨ v.y = 1 ∨ v.y = -1 ∨ v.z = 1 ∨ v.z = -1 ∨
    (m ≠ .diagonal ∧ v.a = 1)) ∧
  (v.s = 1 ∨ v.b = 1 ∨ v.b = -1 ∨ (m = .diagonal ∧ v.a = 1))

theorem normalize (m : Chart) (a b x y z : ℝ)
    (ha : 0 ≤ a) (hu : a ≤ cap m) (hb : |b| ≤ cap m)
    (hx : |x| ≤ cap m) (hy : |y| ≤ cap m) (hz : |z| ≤ cap m) :
    ∃ (v : Params ℝ) (h : ℝ), Full v ∧ Face m v ∧ 0 ≤ h ∧ h ≤ cap m ∧
      a = h*alpha m v ∧ b = h*v.b ∧ x = h*v.s*v.x ∧ y = h*v.s*v.y ∧ z = h*v.s*v.z ∧
      (h = 0 → v.s = 0) := by
  let r := radius m a x y z
  let h := max (max r a) |b|
  have hp : 0 < cap m := by unfold cap; split <;> norm_num
  have rx : |x| ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have ry : |y| ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have rz : |z| ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have rp := (abs_nonneg x).trans rx
  have rh : r ≤ h := le_trans (le_max_left _ _) (le_max_left _ _)
  have ah : a ≤ h := le_trans (le_max_right _ _) (le_max_left _ _)
  have bh : |b| ≤ h := le_max_right _ _
  have ra (hm : m ≠ .diagonal) : a ≤ r := by
    unfold r radius; rw [ite_eq_right hm]; exact le_max_right _ _
  have hcap : h ≤ cap m := by
    simp only [h,r,radius,max_le_iff]
    refine ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,?_⟩,hu⟩,hb⟩
    split <;> first | exact hp.le | exact hu
  rcases (rp.trans rh).eq_or_lt with eq|pos
  · have e := le_antisymm rh (eq ▸ rp : h ≤ r)
    have : a = 0 := le_antisymm (ah.trans_eq eq.symm) ha
    have eb := abs_nonpos_iff.mp (bh.trans_eq eq.symm)
    have ex := abs_nonpos_iff.mp (rx.trans_eq (e.trans eq.symm))
    have ey := abs_nonpos_iff.mp (ry.trans_eq (e.trans eq.symm))
    have ez := abs_nonpos_iff.mp (rz.trans_eq (e.trans eq.symm))
    refine ⟨⟨0,0,-1,1,0,0⟩,0,?_⟩
    simp [this,eb,ex,ey,ez,Full,Face,hp.le]
  have edge {q t : ℝ} (he : t = |q|) (ht : 0 < t) : q/t=1 ∨ q/t= -1 := by
    rcases le_total 0 q with hq|hq
    · rw [abs_of_nonneg hq] at he; left; exact (div_eq_one_iff_eq ht.ne').mpr he.symm
    · rw [abs_of_nonpos hq] at he; right; rw [div_eq_iff ht.ne']; linarith
  have outer (s u : ℝ) (hs : s = r/h) (hu' : m = .diagonal → u = a/h) :
      s=1 ∨ b/h=1 ∨ b/h= -1 ∨ (m = .diagonal ∧ u = 1) := by
    rcases max_choice (max r a) |b| with e|e
    · change h = max r a at e
      rcases max_choice r a with f|f
      · left; rw [hs,← e.trans f,div_self pos.ne']
      · by_cases hm : m = .diagonal
        · exact Or.inr (Or.inr (Or.inr ⟨hm,by rw [hu' hm,← e.trans f,div_self pos.ne']⟩))
        · have er := le_antisymm rh (le_trans (e.trans f).le (ra hm))
          left; rw [hs,er,div_self pos.ne']
    · exact Or.inr ((edge e pos).imp_right Or.inl)
  have sv : 0 ≤ r/h ∧ r/h ≤ 1 := ⟨div_nonneg rp pos.le,(div_le_one pos).mpr rh⟩
  have bv : |b/h| ≤ 1 := by rw [abs_div,abs_of_pos pos,div_le_one pos]; exact bh
  rcases rp.eq_or_lt with er|pr
  · have ex := abs_nonpos_iff.mp (rx.trans_eq er.symm)
    have ey := abs_nonpos_iff.mp (ry.trans_eq er.symm)
    have ez := abs_nonpos_iff.mp (rz.trans_eq er.symm)
    let v : Params ℝ := ⟨r/h,a/h,b/h,1,0,0⟩
    refine ⟨v,h,⟨sv,⟨div_nonneg ha pos.le,(div_le_one pos).mpr ah⟩,bv,by simp [v],
      by simp [v],by simp [v]⟩,⟨.inl rfl,outer _ _ rfl (fun _ => rfl)⟩,pos.le,hcap,?_,?_⟩
    · by_cases hm : m = .diagonal
      · simp [v,alpha,hm,show (Chart.diagonal == .diagonal) = true from rfl]; field_simp
      · have zero := le_antisymm ((ra hm).trans_eq er.symm) ha
        simp [v,alpha,zero]
    · simp [v,ex,ey,ez,← er,pos.ne']; field_simp
  let u := if m = .diagonal then a/h else a/r
  let v : Params ℝ := ⟨r/h,u,b/h,x/r,y/r,z/r⟩
  have uv : 0 ≤ u ∧ u ≤ 1 := by
    unfold u; split
    · exact ⟨div_nonneg ha pos.le,(div_le_one pos).mpr ah⟩
    · exact ⟨div_nonneg ha pr.le,(div_le_one pr).mpr (ra ‹_›)⟩
  have av (q : ℝ) (hq : |q| ≤ r) : |q/r| ≤ 1 := by
    rw [abs_div,abs_of_pos pr,div_le_one pr]; exact hq
  refine ⟨v,h,⟨sv,uv,bv,av x rx,av y ry,av z rz⟩,
    ⟨?_,outer _ _ rfl (fun hm => ite_eq_left hm)⟩,pos.le,hcap,?_,?_⟩
  · rcases max_choice (max (max |x| |y|) |z|) (if m = .diagonal then 0 else a) with e|e
    · change r = _ at e
      rcases max_choice (max |x| |y|) |z| with f|f
      · rcases max_choice |x| |y| with g|g
        · have := edge (e.trans (f.trans g)) pr; dsimp [v]; tauto
        · have := edge (e.trans (f.trans g)) pr; dsimp [v]; tauto
      · have := edge (e.trans f) pr; dsimp [v]; tauto
    · change r = _ at e
      split at e
      · exact False.elim (pr.ne' e)
      · next hm =>
        have : u = 1 := by unfold u; rw [ite_eq_right hm,← e,div_self pr.ne']
        dsimp [v]; tauto
  · by_cases hm : m = .diagonal
    · simp [v,u,alpha,hm,show (Chart.diagonal == .diagonal) = true from rfl]; field_simp
    · have he : (m == .diagonal) = false := by cases m <;> first | rfl | contradiction
      simp [v,u,alpha,hm,he]; field_simp
  · simp [v,pos.ne']; field_simp; simp

end
end Icosahedral.RID
end
