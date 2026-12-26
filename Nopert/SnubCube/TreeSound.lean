module
public import Nopert.Chiral.Boxes
public import Nopert.SnubCube.Cover
public import Nopert.SnubCube.Packed

/-! Combining domain, contact and both support checks. Splitting and the chart
construction are adapted from NopertTriakisTetrahedron, FD/TreeSound. -/
@[expose] public section
namespace SnubCube.FD
open Chiral
noncomputable section
set_option maxHeartbeats 1500000

private theorem small_mul (a b c d x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hc : 0 ≤ c) (hl : -1/128 ≤ a*d) (hu : b*d ≤ 1/128) : |y*x| ≤ 1/128 := by
  have h0 := hc.trans hy.1
  rw [abs_le]
  rcases le_total 0 x with h|h
  · exact ⟨le_trans (by norm_num) (mul_nonneg h0 h),
      (mul_le_mul hy.2 hx.2 h (h0.trans hy.2)).trans (by linarith)⟩
  · constructor
    · nlinarith only [hl, mul_le_mul_of_nonneg_left hx.1 (h0.trans hy.2),
        mul_le_mul_of_nonpos_right hy.2 h]
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (by norm_num)

def Good (b : Box) (x : ℕ → ℝ) :=
  x 1 ≤ x 0 → ¬ Passage (x 0) (x 1) (b.rR x 0) (b.rR x 1) (b.rR x 2)

theorem hole_sound {b : Box} {x : ℕ → ℝ} (h : holeOK b = true) (hx : b.InBox x) :
    Good b x := by
  simp only [holeOK,decide_eq_true_eq] at h
  obtain ⟨hf,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hl : (9:ℝ)/32 + b.h 4 ≤ b.l 0 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h0
  have hu : (b.h 0:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h1
  have hq : (0:ℝ) ≤ b.l 1 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h2
  have hq' : (b.h 1:ℝ) ≤ 1/64 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h3
  have hz : (0:ℝ) ≤ b.l 4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h4
  have hz' : (b.h 4:ℝ) ≤ 3/16 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h5
  intro _
  simp [Box.rR,Box.cR,Box.faceSgn,hf]
  apply Contact.cap_sound
  have hρ := hx 4 (by decide)
  have hp := hx 0 (by decide)
  have hQ := hx 1 (by decide)
  exact ⟨by linarith [hρ.2,hp.1],hp.2.trans hu,⟨hq.trans hQ.1,hQ.2.trans hq'⟩,
    small_mul _ _ _ _ _ _ (hx 2 (by decide)) hρ hz (by simpa using (Rat.cast_le (K:=ℝ)).mpr h6) (by simpa using (Rat.cast_le (K:=ℝ)).mpr h7),
    small_mul _ _ _ _ _ _ (hx 3 (by decide)) hρ hz (by simpa using (Rat.cast_le (K:=ℝ)).mpr h8) (by simpa using (Rat.cast_le (K:=ℝ)).mpr h9),
    ⟨hz.trans hρ.1,hρ.2.trans hz'⟩⟩

theorem Tree.check_sound {t : Tree} {b : Box} {x : ℕ → ℝ}
    (h : t.check b = true) (hx : b.InBox x) (hu : Chiral.UnitBox b) (hρ : 0 ≤ x 4) :
    Good b x := by
  induction t generalizing b with
  | split i l r ihl ihr =>
    simp only [Tree.check,Bool.and_eq_true] at h
    obtain ⟨u,v⟩ := Chiral.unit_split hu hx i
    rcases inBox_split hx i with hl|hr
    · exact ihl (b := (b.split i).1) h.1.2 hl u
    · exact ihr (b := (b.split i).2) h.2 hr v
  | hole => exact hole_sound h hx
  | packed rs => exact fun _ => packed_sound hx hu hρ h
  | cert ts => exact fun _ => cert_sound h hx
  | dom =>
    intro hq
    simp only [Tree.check,decide_eq_true_eq] at h
    have he : (b.h 0:ℝ) < b.l 1 := by exact_mod_cast h
    exact (not_lt_of_ge hq ((hx 0 (by decide)).2.trans_lt (he.trans_le (hx 1 (by decide)).1))).elim

theorem no_passage (hc : ∀ f < 6, Certified (rootBox f)) {p q x y z : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    (hx : |x| ≤ 27/64) (hy : |y| ≤ 27/64) (hz : |z| ≤ 27/64) :
    ¬ Passage p q x y z := by
  obtain ⟨f,hf,u,v,hu,hv,he⟩ := face_data x y z
  let ρ := max (max |x| |y|) |z|
  let X := fun i : ℕ => [p,q,u,v,ρ].getD i 0
  have hr : 0 ≤ ρ := (abs_nonneg z).trans (le_max_right _ _)
  have hr' : ρ ≤ 27/64 := max_le (max_le hx hy) hz
  have hm : (rootBox f).InBox X := by
    intro i hi
    interval_cases i <;> norm_num [rootBox,Box.l,Box.h,X,List.getD] <;>
      constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  obtain ⟨a,b,c⟩ := he (rootBox f) rfl X rfl rfl rfl
  obtain ⟨t,ht⟩ := hc f hf
  have hb : Chiral.UnitBox (rootBox f) := by
    intro i hi
    interval_cases i <;> norm_num [rootBox,Box.l,Box.h,List.getD]
  have h := Tree.check_sound ht hm hb hr hqp
  rw [a,b,c] at h
  exact h
end
end SnubCube.FD
end
