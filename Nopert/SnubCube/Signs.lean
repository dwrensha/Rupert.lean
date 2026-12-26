module
public import Nopert.SnubCube.Interpolation

@[expose] public section
namespace SnubCube.Contact
open FD
noncomputable section

structure InBlock (B : Block) (p q x y z : ℝ) : Prop where
  hp : Segment B.pl B.ph (128*p)
  hq : Segment (0:ℤ) (2:ℤ) (128*q)
  hx : Segment (0:ℤ) B.sx (128*x)
  hy : Segment (0:ℤ) B.sy (128*y)
  hz : Segment B.zl B.zh (128*z)
  sx : (B.sx = 1 ∧ 0 ≤ x) ∨ (B.sx = -1 ∧ x ≤ 0)
  sy : (B.sy = 1 ∧ 0 ≤ y) ∨ (B.sy = -1 ∧ y ≤ 0)

theorem col_sign {B : Block} {p q x y z : ℝ} (hi : InBlock B p q x y z)
    (c : Col) (w : ℤ)
    (h : ∀ vs ∈ models, ∀ P ∈ [B.pl,B.ph], ∀ Q ∈ [0,2], ∀ X ∈ [0,B.sx],
      ∀ Y ∈ [0,B.sy], ∀ Z ∈ [B.zl,B.zh], 0 ≤ w * B.total vs c P Q X Y Z) :
    0 ≤ (w:ℝ)*total B c vertex (128*p) (128*q) (128*x) (128*y) (128*z) := by
  apply lift_models (fun W => w*total B c W (128*p) (128*q) (128*x) (128*y) (128*z))
  · intros
    rw [total_linear]
    ring
  intro vs hv
  apply between hi.hp _ (aff_p B c (model vs) w _ _ _ _)
  intro P hP
  apply between hi.hq _ (aff_q B c (model vs) w P _ _ _)
  intro Q hQ
  apply between hi.hx _ (aff_x B c (model vs) w P Q _ _)
  intro X hX
  apply between hi.hy _ (aff_y B c (model vs) w P Q X _)
  intro Y hY
  apply between hi.hz _ (aff_z B c (model vs) w P Q X Y)
  intro Z hZ
  rw [← cast_total]
  exact_mod_cast h vs hv P hP Q hQ X hX Y hY Z hZ

theorem signs {B : Block} {p q x y z : ℝ} (hi : InBlock B p q x y z)
    (hb : B.verify = true) :
    let f := fun c => total B c vertex (128*p) (128*q) (128*x) (128*y) (128*z)
    0 ≤ x*f .X ∧ 0 ≤ y*f .Y ∧ 0 ≤ f .Q ∧ 0 ≤ f .H ∧ 0 ≤ f .E := by
  intro f
  simp only [Block.verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
  have h := hb.2
  have aux (s : ℤ) (x y : ℝ) (hs : (s = 1 ∧ 0 ≤ x) ∨ (s = -1 ∧ x ≤ 0))
      (hy : 0 ≤ (s:ℝ)*y) : 0 ≤ x*y := by
    rcases hs with ⟨rfl,hx⟩|⟨rfl,hx⟩
    · simp at hy; exact mul_nonneg hx hy
    · simp at hy; exact mul_nonneg_of_nonpos_of_nonpos hx hy
  have one (c : Col)
      (hc : ∀ vs ∈ models, ∀ P ∈ [B.pl,B.ph], ∀ Q ∈ [0,2], ∀ X ∈ [0,B.sx],
        ∀ Y ∈ [0,B.sy], ∀ Z ∈ [B.zl,B.zh], 0 ≤ B.total vs c P Q X Y Z) : 0 ≤ f c := by
    have := col_sign hi c 1 (fun v hv P hp Q hq X hx Y hy Z hz => by
      simpa using hc v hv P hp Q hq X hx Y hy Z hz)
    simpa [f] using this
  refine ⟨aux _ _ _ hi.sx (col_sign hi .X B.sx ?_),aux _ _ _ hi.sy (col_sign hi .Y B.sy ?_),
    one .Q ?_, one .H ?_, one .E ?_⟩
  · intro v hv P hp Q hq X hx Y hy Z hz; exact (h v hv P hp Q hq X hx Y hy Z hz).1
  · intro v hv P hp Q hq X hx Y hy Z hz; exact (h v hv P hp Q hq X hx Y hy Z hz).2.1
  · intro v hv P hp Q hq X hx Y hy Z hz; exact (h v hv P hp Q hq X hx Y hy Z hz).2.2.1
  · intro v hv P hp Q hq X hx Y hy Z hz; exact (h v hv P hp Q hq X hx Y hy Z hz).2.2.2.1
  · intro v hv P hp Q hq X hx Y hy Z hz; exact (h v hv P hp Q hq X hx Y hy Z hz).2.2.2.2

end
end SnubCube.Contact
end
