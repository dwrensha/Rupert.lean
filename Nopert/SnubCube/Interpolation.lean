module
public import Nopert.SnubCube.Contact
public import Nopert.SnubCube.Leaf

/-! Lifting checks at integer corners to the actual vertices and view.
Every coefficient is linear in the seed and separately affine in each
of the five chart coordinates. -/
@[expose] public section
namespace SnubCube.Contact
open Chiral
open FD
noncomputable section
set_option maxHeartbeats 4000000

abbrev Cloud := Fin 24 → ℝ³
def model (vs : List V3) : Cloud := fun i => V vs i

theorem lift_models (F : Cloud → ℝ)
    (hlin : ∀ (u : ℝ) (X Y : Cloud), F (u • X + Y) = u*F X + F Y)
    (hok : ∀ vs ∈ models, 0 ≤ F (model vs)) : 0 ≤ F vertex := by
  have h0 : F 0 = 0 := by simpa using (hlin 1 0 0).symm
  have hs (d : ℝ) (X : Cloud) : F (d • X) = d * F X := by simpa [h0] using hlin d X 0
  have he : (1000000000000:ℝ) • vertex =
      (1-a-b) • model v₀ + (a • model v₁ + b • model v₂) := by
    rw [← add_assoc]
    funext i
    exact vertex_eq i
  apply (mul_nonneg_iff_of_pos_left (show (0:ℝ) < 1000000000000 by norm_num)).mp
  rw [← hs,he,hlin,hlin,hs]
  exact add_nonneg (mul_nonneg weights.2.2 (hok v₀ (by decide)))
    (add_nonneg (mul_nonneg weights.1 (hok v₁ (by decide)))
      (mul_nonneg weights.2.1 (hok v₂ (by decide))))

def Segment (l r x : ℝ) := (l ≤ x ∧ x ≤ r) ∨ (r ≤ x ∧ x ≤ l)

def Aff (f : ℝ → ℝ) := ∀ s l r : ℝ, f ((1-s)*l+s*r) = (1-s)*f l+s*f r

theorem between {l r : ℤ} {x : ℝ} (hx : Segment l r x) (f : ℝ → ℝ)
    (ha : Aff f) (h : ∀ i ∈ [l,r], 0 ≤ f i) : 0 ≤ f x := by
  have h1 := h l (by simp)
  have h2 := h r (by simp)
  have aux (u v : ℝ) (hu : u ≤ x) (hv : x ≤ v) (h1 : 0 ≤ f u) (h2 : 0 ≤ f v) :
      0 ≤ f x := by
    rcases (hu.trans hv).eq_or_lt with e|e
    · rwa [le_antisymm hv (e ▸ hu),← e]
    have hd := sub_pos.mpr e
    let t := (x-u)/(v-u)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hd.le
    have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have he : (1-t)*u+t*v = x := by unfold t; field_simp; ring
    rw [← he,ha]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') h1) (mul_nonneg ht h2)
  exact hx.elim (fun h => aux _ _ h.1 h.2 h1 h2) (fun h => aux _ _ h.1 h.2 h2 h1)

def val (r : Row) (p q : ℝ) (W : Cloud) (i : Fin 24) :=
  raw r p q (W i 0,W i 1,W i 2)

theorem support_corners {r : Row} (h : supports r = true) {i : Fin 24}
    (hi : skip r i = false) {p q : ℝ} (hp : 9/32 ≤ p ∧ p ≤ 1/2)
    (hq : 0 ≤ q ∧ q ≤ 1/64) :
    score p q (r.a+r.b*q) r.c (vertex i) ≤ score p q (r.a+r.b*q) r.c (vertex r.j) := by
  simp only [supports,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  let f := fun (W : Cloud) (p q : ℝ) => val r p q W r.j - val r p q W i
  have hc : 0 ≤ f vertex (128*p) (128*q) := by
    apply lift_models (fun W => f W (128*p) (128*q))
    · intros; simp [f,val,raw]; ring
    intro vs hv
    have hp' : Segment (36:ℤ) (64:ℤ) (128*p) := Or.inl (by norm_num; constructor <;> linarith [hp.1,hp.2])
    have hq' : Segment (0:ℤ) (2:ℤ) (128*q) := Or.inl (by norm_num; constructor <;> linarith [hq.1,hq.2])
    apply between hp' (fun P => f (model vs) P (128*q))
    · unfold Aff; intros; simp only [f,val,raw]; ring
    intro P hP
    apply between hq' (fun Q => f (model vs) P Q)
    · unfold Aff; intros; simp only [f,val,raw]; ring
    intro Q hQ
    have hl := (h vs hv P hP Q hQ i (by simp)).resolve_left (by simp [hi])
    have hh := Int.cast_le (R:=ℝ) |>.mpr hl
    apply sub_nonneg.mpr
    simp [val,model,V,vec,castV,raw] at hh ⊢
    linarith only [hh]
  simp only [f,val,raw] at hc
  unfold score
  linarith only [hc]

def coeff (m : Nat) (r : Row) (c : Col) (W : Cloud) (p q x y z : ℝ) :=
  coef m r c p q x y z (W 0 1) (W 0 0) (W r.i 0) (W r.i 1) (W r.i 2)

def total (B : Block) (c : Col) (W : Cloud) (p q x y z : ℝ) :=
  (B.rows.map fun r => coeff B.m r c W p q x y z).sum

theorem cast_total (B : Block) (c : Col) (vs : List V3) (p q x y z : ℤ) :
    (B.total vs c p q x y z : ℝ) = total B c (model vs) p q x y z := by
  simp only [Block.total,total,Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  cases c <;> simp [Function.comp,coeff,coef,model,V,vec,castV] <;> (try split_ifs) <;> norm_num

theorem total_linear (B : Block) (c : Col) (p q x y z u : ℝ) (X Y : Cloud) :
    total B c (u • X + Y) p q x y z =
    u*total B c X p q x y z + total B c Y p q x y z := by
  have h (r : Row) : coeff B.m r c (u • X + Y) p q x y z =
      u*coeff B.m r c X p q x y z + coeff B.m r c Y p q x y z := by
    cases c <;> simp [coeff,coef] <;> (try split_ifs) <;> ring
  unfold total
  induction B.rows with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,h t]; linarith only [ih]

theorem aff_sum (l : List Row) (w : ℝ) (f : Row → ℝ → ℝ) (h : ∀ r, Aff (f r)) :
    Aff (fun x => w*(l.map (fun r => f r x)).sum) := by
  intro s u v
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,h t s u v]
    linarith only [ih]

theorem aff_p (B : Block) (c : Col) (W : Cloud) (w q x y z : ℝ) :
    Aff (fun j => w*total B c W j q x y z) := by
  apply aff_sum B.rows w (fun r j => coeff B.m r c W j q x y z)
  intro r s l h
  cases c <;> simp only [coeff,coef] <;> (try split_ifs) <;> ring

theorem aff_q (B : Block) (c : Col) (W : Cloud) (w p x y z : ℝ) :
    Aff (fun j => w*total B c W p j x y z) := by
  apply aff_sum B.rows w (fun r j => coeff B.m r c W p j x y z)
  intro r s l h
  cases c <;> simp only [coeff,coef] <;> (try split_ifs) <;> ring

theorem aff_x (B : Block) (c : Col) (W : Cloud) (w p q y z : ℝ) :
    Aff (fun j => w*total B c W p q j y z) := by
  apply aff_sum B.rows w (fun r j => coeff B.m r c W p q j y z)
  intro r s l h
  cases c <;> simp only [coeff,coef] <;> (try split_ifs) <;> ring

theorem aff_y (B : Block) (c : Col) (W : Cloud) (w p q x z : ℝ) :
    Aff (fun j => w*total B c W p q x j z) := by
  apply aff_sum B.rows w (fun r j => coeff B.m r c W p q x j z)
  intro r s l h
  cases c <;> simp only [coeff,coef] <;> (try split_ifs) <;> ring

theorem aff_z (B : Block) (c : Col) (W : Cloud) (w p q x y : ℝ) :
    Aff (fun j => w*total B c W p q x y j) := by
  apply aff_sum B.rows w (fun r j => coeff B.m r c W p q x y j)
  intro r s l h
  cases c <;> simp only [coeff,coef] <;> (try split_ifs) <;> ring
end
end SnubCube.Contact
end
