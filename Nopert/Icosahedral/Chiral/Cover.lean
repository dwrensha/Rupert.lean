module
public import Nopert.Chiral.Leaf
public import Nopert.Icosahedral.Chiral.Check

/-! Cover the view chamber and the rotation cell selected by the
icosahedral symmetries. Both are enlarged slightly to rational bounds. -/
@[expose] public section
namespace IcoChiral
open Chiral Chiral.Packed
noncomputable section
set_option maxHeartbeats 1600000

def Chamber (p q : ℝ) : Prop := 0 ≤ p ∧ 0 ≤ q ∧ 261803*p+161803*q ≤ 100000

def Cell (r : Fin 3 → ℝ) : Prop :=
  ∀ i, 161803*|r i| + 100000*|r (i+2)| ≤ 61804

variable {b : Box} {X : ℕ → ℝ}

theorem lengths_le (hx : b.InBox X) (i : Fin 3) :
    0 ≤ (lengths b i : ℝ) ∧ (lengths b i : ℝ) ≤ |b.cR X i| := by
  have aux (k : ℕ) (hk : k < 5) : 0 ≤ (lower b k:ℝ) ∧ (lower b k:ℝ) ≤ |X k| := by
    unfold lower
    push_cast
    exact ⟨le_max_left _ _,max_le (abs_nonneg _) (max_le ((hx k hk).1.trans (le_abs_self _))
      ((neg_le_neg (hx k hk).2).trans (neg_le_abs _)))⟩
  have hs : |Box.faceSgn b.face| = 1 := by unfold Box.faceSgn; split <;> simp
  unfold lengths Box.cR
  rcases b.face / 2 with _|_|_ <;> fin_cases i <;> norm_num [hs] <;>
    first | simpa using aux 2 (by decide) | simpa using aux 3 (by decide)

theorem rot_inside (hx : b.InBox X) (hc : Cell (b.rR X)) (i : Fin 3)
    (h : outRot b i = true) : False := by
  simp only [outRot,decide_eq_true_eq] at h
  have h0 : 0 ≤ (b.l 4:ℝ) := by exact_mod_cast h.1
  have hd : (61804:ℝ) < (161803*lengths b i+100000*lengths b (i+2))*b.l 4 := by
    exact_mod_cast h.2
  have hr (k : Fin 3) : (lengths b k:ℝ)*b.l 4 ≤ |b.rR X k| := by
    rw [Box.rR,abs_mul,mul_comm |X 4|]
    exact mul_le_mul (lengths_le hx k).2 ((hx 4 (by decide)).1.trans (le_abs_self _)) h0
      (abs_nonneg _)
  linarith only [hd,hr i,hr (i+2),hc i]

theorem Tree.sound {g : Grid} {W : Cloud} (hg : Valid g) (hc : Close g W)
    {t : Tree} (ht : t.ok g b = true) (hx : b.InBox X) (hu : UnitBox b)
    (hρ : 0 ≤ X 4) (hp : Chamber (X 0) (X 1)) (hr : Cell (b.rR X)) :
    ¬ Passage g.n W (X 0) (X 1) (b.rR X 0) (b.rR X 1) (b.rR X 2) := by
  induction t generalizing b with
  | dom =>
    simp only [Tree.ok,outView,decide_eq_true_eq] at ht
    have h : (100000:ℝ) < 261803*b.l 0 + 161803*b.l 1 := by exact_mod_cast ht
    exfalso
    linarith only [h,hp.2.2,(hx 0 (by decide)).1,(hx 1 (by decide)).1]
  | rot i => exact (rot_inside hx hr i ht).elim
  | leaf rs => exact cert_sound hg hc hx hu hρ ht
  | split i l r ihl ihr =>
    simp only [Tree.ok,Bool.and_eq_true] at ht
    obtain ⟨u,v⟩ := unit_split hu hx i
    rcases inBox_split hx i with hl|hr'
    · exact ihl (b := (b.split i).1) ht.1 hl u hr
    · exact ihr (b := (b.split i).2) ht.2 hr' v hr

theorem no_passage {g : Grid} {W : Cloud} (hg : Valid g) (hc : Close g W)
    (roots : ∀ f < 6, Checked g (root f)) {p q x y z : ℝ}
    (hp : Chamber p q) (hr : Cell ![x,y,z]) : ¬ Passage g.n W p q x y z := by
  obtain ⟨f,hf,u,v,hu,hv,he⟩ := face_data x y z
  let ρ := max (max |x| |y|) |z|
  let X := fun i : ℕ => [p,q,u,v,ρ].getD i 0
  have hρ : 0 ≤ ρ := (abs_nonneg z).trans (le_max_right _ _)
  have hρ' : ρ ≤ 25/64 := by
    have h (i : Fin 3) : |![x,y,z] i| ≤ 25/64 := by
      linarith only [hr i,abs_nonneg (![x,y,z] (i+2))]
    exact max_le (max_le (h 0) (h 1)) (h 2)
  have hm : (root f).InBox X := by
    intro i hi
    interval_cases i <;> norm_num [root,Box.l,Box.h,X,List.getD] <;>
      constructor <;> linarith [hp.1,hp.2.1,hp.2.2,(abs_le.mp hu).1,(abs_le.mp hu).2,
        (abs_le.mp hv).1,(abs_le.mp hv).2]
  have hb : UnitBox (root f) := by
    intro i hi
    interval_cases i <;> norm_num [root,Box.l,Box.h,List.getD]
  obtain ⟨hx,hy,hz⟩ := he (root f) rfl X rfl rfl rfl
  have eq : (root f).rR X = ![x,y,z] := by
    funext i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨t,ht⟩ := roots f hf
  have h := Tree.sound hg hc ht hm hb hρ hp (by rw [eq]; exact hr)
  rw [eq] at h
  exact h

end
end IcoChiral
end
