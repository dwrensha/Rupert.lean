module
public import Nopert.Icosahedral.Contact.Basic
public import Nopert.Icosahedral.Golden

@[expose] public section
namespace Icosahedral.Contact

def I.Has (p : I) (x : ℝ) := p.lo ≤ x*unit ∧ x*unit ≤ p.hi

theorem posUnit : 0 < (unit : ℝ) := by norm_num [unit]

theorem point (i : ℤ) : (pt i).Has i := by simp [I.Has,pt]

variable {a b : I} {x y : ℝ}

theorem I.Has.nonneg (hx : a.Has x) (h : 0 ≤ a.lo) : 0 ≤ x :=
  nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ a.lo by exact_mod_cast h).trans hx.1) posUnit

theorem I.Has.pos (hx : a.Has x) (h : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_left ((Int.cast_pos.mpr h).trans_le hx.1) posUnit.le

theorem I.Has.add (hx : a.Has x) (hy : b.Has y) : (a+b).Has (x+y) := by
  unfold I.Has
  change ((a.lo+b.lo:ℤ) : ℝ) ≤ _ ∧ _ ≤ ((a.hi+b.hi:ℤ) : ℝ)
  rw [add_mul,Int.cast_add,Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem I.Has.neg (hx : a.Has x) : (-a).Has (-x) := by
  unfold I.Has
  change ((-a.hi:ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-a.lo:ℤ) : ℝ)
  rw [neg_mul,Int.cast_neg,Int.cast_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private theorem ends {l h t : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (h₁ : t ≤ l*y) (h₂ : t ≤ h*y) : t ≤ x*y := by
  rcases le_total 0 y with hp | hp
  · exact h₁.trans (mul_le_mul_of_nonneg_right hl hp)
  · exact h₂.trans (mul_le_mul_of_nonpos_right hh hp)

private theorem floor_le (n : ℤ) : ((n / unit : ℤ) : ℝ) * unit ≤ n := by
  exact_mod_cast Int.ediv_mul_le n (show unit ≠ 0 by decide)

private theorem prod_lower (hx : a.Has x) (hy : b.Has y) :
    (((a*b).lo:ℝ)) ≤ x*y*unit := by
  change (((min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / unit : ℤ) : ℝ)) ≤ _
  apply le_of_mul_le_mul_right _ posUnit
  refine (floor_le _).trans ?_
  rw [show x*y*unit*unit=x*unit*(y*unit) by ring]
  push_cast
  apply ends hx.1 hx.2
  · rw [mul_comm _ (y*unit)]
    apply ends hy.1 hy.2 <;> rw [mul_comm _ (a.lo:ℝ)] <;> simp
  · rw [mul_comm _ (y*unit)]
    apply ends hy.1 hy.2 <;> rw [mul_comm _ (a.hi:ℝ)] <;> simp

theorem I.Has.mul (hx : a.Has x) (hy : b.Has y) : (a*b).Has (x*y) := by
  refine ⟨prod_lower hx hy, ?_⟩
  have h := prod_lower hx.neg hy
  have he : ((-a)*b).lo = -(a*b).hi := by
    change min (min (-a.hi*b.lo) (-a.hi*b.hi)) (min (-a.lo*b.lo) (-a.lo*b.hi)) / unit =
      - -(-max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)) / unit)
    simp only [neg_mul, neg_neg]
    have mn (x y : ℤ) : -max x y = min (-x) (-y) := by omega
    simp only [mn]
    rw [min_comm (min _ _) (min _ _)]
  rw [he,Int.cast_neg,neg_mul,neg_mul,neg_le_neg_iff] at h
  exact h

theorem I.Has.sq (hx : a.Has x) : a.sq.Has (x*x) := by
  refine ⟨?_,(hx.mul hx).2⟩
  simp only [I.sq,Int.cast_max,Int.cast_zero]
  exact max_le (mul_nonneg (mul_self_nonneg _) posUnit.le) (hx.mul hx).1

def enclose (v : Golden) : I :=
  let m := v.re*unit + v.im*629397181890196
  ⟨m+min 0 v.im,m+max 0 v.im⟩

theorem enclose_has (v : Golden) : (enclose v).Has (Golden.valHom v) := by
  have h₀ : 629397181890196 ≤ Real.sqrt 5 * (unit:ℝ) := by
    norm_num [unit]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  have h₁ : Real.sqrt 5 * (unit:ℝ) ≤ 629397181890197 := by
    norm_num [unit]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  change (enclose v).Has (Golden.val v)
  unfold I.Has enclose Golden.val
  push_cast
  rcases le_total 0 (v.im:ℝ) with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₀ h,mul_le_mul_of_nonneg_left h₁ h]
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> linarith only [mul_le_mul_of_nonpos_left h₀ h,mul_le_mul_of_nonpos_left h₁ h]

end Icosahedral.Contact
end
