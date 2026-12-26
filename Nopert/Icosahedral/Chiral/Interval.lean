module
public import Nopert.Icosahedral.Chiral.Reduction

/-! Enclose the exact seeds and their rotated vertices with outward
rounding. Uses a finer scale than Icosahedral.Contact.Interval. -/
@[expose] public section
namespace IcoChiral
open Icosahedral
def unit : Int := 10^30

structure I where
  lo : Int
  hi : Int
deriving Inhabited, BEq, DecidableEq

def pt (x : Int) : I := ⟨x*unit,x*unit⟩
def I.add (p q : I) : I := ⟨p.lo+q.lo,p.hi+q.hi⟩
def I.neg (p : I) : I := ⟨-p.hi,-p.lo⟩
def I.mul (p q : I) : I :=
  let a := p.lo*q.lo
  let b := p.lo*q.hi
  let c := p.hi*q.lo
  let d := p.hi*q.hi
  ⟨min (min a b) (min c d) / unit, -(-max (max a b) (max c d) / unit)⟩

instance : Add I := ⟨I.add⟩
instance : Mul I := ⟨I.mul⟩
instance : Neg I := ⟨I.neg⟩

def I.Has (p : I) (x : ℝ) := p.lo ≤ x*unit ∧ x*unit ≤ p.hi

theorem posUnit : 0 < (unit : ℝ) := by norm_num [unit]

theorem pt_has (i : ℤ) : (pt i).Has i := by simp [I.Has,pt]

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


instance : Sub I := ⟨fun a b => a + -b⟩

theorem I.Has.sub (hx : a.Has x) (hy : b.Has y) : (a-b).Has (x-y) := hx.add hy.neg

def I.inv (a : I) : I := ⟨unit*unit/a.hi,-(-(unit*unit)/a.lo)⟩

theorem I.Has.inv (hx : a.Has x) (h : 0 < a.lo) : a.inv.Has x⁻¹ := by
  have hx0 := hx.pos h
  have hv := mul_pos hx0 posUnit
  have ha : (a.lo:ℝ) ≤ a.hi := hx.1.trans hx.2
  have hl : (0:ℝ) < a.lo := Int.cast_pos.mpr h
  have hh : 0 < a.hi := Int.cast_pos.mp (hl.trans_le ha)
  have he : (a.inv.lo:ℝ)*a.hi ≤ (unit:ℝ)*unit := by
    exact_mod_cast Int.ediv_mul_le (unit*unit) hh.ne'
  have hf : (unit:ℝ)*unit ≤ (a.inv.hi:ℝ)*a.lo := by
    have hh : ((-(unit*unit)/a.lo:ℤ):ℝ) * a.lo ≤ -((unit:ℝ)*unit) := by
      exact_mod_cast Int.ediv_mul_le (-(unit*unit)) h.ne'
    unfold I.inv; simp only [Int.cast_neg,neg_mul]; linarith
  have ho : (0:ℝ) ≤ a.inv.lo :=
    by exact_mod_cast (show 0 ≤ a.inv.lo from Int.ediv_nonneg (by unfold unit; positivity) hh.le)
  have ht : (0:ℝ) ≤ a.inv.hi := nonneg_of_mul_nonneg_left
    ((mul_pos posUnit posUnit).le.trans hf) hl
  have eq : x⁻¹ * (unit:ℝ) * (x*unit) = (unit:ℝ)*unit := by field_simp
  exact ⟨le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hx.2 ho).trans (he.trans_eq eq.symm)) hv,
    le_of_mul_le_mul_right (eq.trans_le (hf.trans (mul_le_mul_of_nonneg_left hx.1 ht))) hv⟩

def sqrtI : I := ⟨2236067977499789696409173668731,2236067977499789696409173668732⟩
def phiI := (pt 1 + sqrtI) * (pt 2).inv

theorem sqrt_has : sqrtI.Has (Real.sqrt 5) := by
  norm_num [I.Has,sqrtI,unit]
  constructor <;> nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]

theorem one_has : (pt 1).Has 1 := by simpa using pt_has 1
theorem two_has : (pt 2).Has 2 := by simpa using pt_has 2
theorem phi_has : phiI.Has phi := by
  unfold phi
  rw [div_eq_mul_inv]
  exact (one_has.add sqrt_has).mul (two_has.inv (by decide))

def golden (v : Golden) := pt v.re + pt v.im * sqrtI

theorem golden_has (v : Golden) : (golden v).Has (Golden.valHom v) :=
  (pt_has v.re).add ((pt_has v.im).mul sqrt_has)

abbrev Triple := Fin 3 → I

def rotate (i : Fin 60) (X : Triple) : Triple := fun k =>
  let a := gZ i k
  (pt 4).inv * (golden (a 0)*X 0 + golden (a 1)*X 1 + golden (a 2)*X 2)

theorem rotate_has {X : Triple} {Y : ℝ³} (h : ∀ k, (X k).Has (Y k))
    (i : Fin 60) (k : Fin 3) : (rotate i X k).Has ((rot i).toEuclideanLin Y k) := by
  have h4 : (pt 4).Has 4 := by simpa using pt_has 4
  have hq : (pt 4).inv.Has (1/4) := by rw [one_div]; exact h4.inv (by decide)
  simp only [rot,Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    evalM,RingHom.mapMatrix_apply,Matrix.map_apply]
  exact hq.mul ((((golden_has _).mul (h 0)).add ((golden_has _).mul (h 1))).add
    ((golden_has _).mul (h 2)))

end IcoChiral
end
