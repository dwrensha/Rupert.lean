module
public import Nopert.Chiral.Kron
public import Nopert.Cayley.Soundness.CayleyMatrix

/- Adapted from NopertTriakisTetrahedron's Chart and GapSound (Apache-2.0).
The view corners may have different supporting vertices. -/
@[expose] public section
namespace Chiral
open Finset Cayley
noncomputable section
set_option maxHeartbeats 2000000

namespace Box

def InBox (b : Box) (x : ℕ → ℝ) : Prop := ∀ i < 5, (b.l i : ℝ) ≤ x i ∧ x i ≤ b.h i

noncomputable def unit (b : Box) (x : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if b.h i - b.l i = 0 then 0 else (x i - b.l i) / ((b.h i - b.l i : ℚ) : ℝ)

theorem unit_mem {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) :
    ∀ i < 5, 0 ≤ b.unit x i ∧ b.unit x i ≤ 1 := by
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  simp only [unit]
  split
  · simp
  · rename_i hne
    have hpos : (0 : ℝ) < ((b.h i - b.l i : ℚ) : ℝ) := by
      have : (b.l i : ℝ) ≤ b.h i := le_trans h1 h2
      have hne' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at hne' ⊢
      exact lt_of_le_of_ne (by linarith) (Ne.symm hne')
    push_cast at hpos ⊢
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one hpos]; linarith

/-! ### The integer frame -/

theorem den_dvd_aux (f : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    acc ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc ∧
      ∀ i ∈ l, f i ∣ l.foldl (fun a i => Nat.lcm a (f i)) acc
  | [], acc => by simp
  | i :: l, acc => by
    obtain ⟨h1, h2⟩ := den_dvd_aux f l (Nat.lcm acc (f i))
    refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
    · exact h2 j h

theorem den_pos (b : Box) : 0 < b.den := by
  have : ∀ (l : List ℕ) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a i => Nat.lcm a (Nat.lcm (b.l i).den (b.h i).den)) acc := by
    intro l; induction l with
    | nil => intro acc h; simpa
    | cons i l ih =>
      intro acc h
      exact ih _ (Nat.lcm_pos h (Nat.lcm_pos (b.l i).den_pos (b.h i).den_pos))
  exact this _ 1 (by norm_num)

theorem den_dvd {b : Box} {i : ℕ} (hi : i < 5) :
    (b.l i).den ∣ b.den ∧ (b.h i).den ∣ b.den := by
  have h := (den_dvd_aux (fun i => Nat.lcm (b.l i).den (b.h i).den) (List.range 5) 1).2 i
    (List.mem_range.mpr hi)
  exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) h, dvd_trans (Nat.dvd_lcm_right _ _) h⟩

theorem cast_scaled (q : ℚ) (d : ℕ) (h : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (q : ℝ) * d := by
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hq]
  rw [show (q : ℝ) = (q.num : ℝ) / q.den by exact_mod_cast (Rat.num_div_den q).symm]
  field_simp

theorem A_eq {b : Box} {i : ℕ} (hi : i < 5) : (b.A i : ℝ) = (b.l i : ℝ) * b.den :=
  cast_scaled _ _ (den_dvd hi).1

theorem B_eq {b : Box} {i : ℕ} (hi : i < 5) :
    (b.B i : ℝ) = ((b.h i : ℝ) - b.l i) * b.den := by
  simp only [B, Int.cast_sub]
  rw [cast_scaled _ _ (den_dvd hi).2, A_eq hi]; ring

def faceSgn (face : ℕ) : ℝ := if face % 2 = 0 then 1 else -1

noncomputable def cR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ :=
  match b.face / 2 with
  | 0 => ![faceSgn b.face, x 2, x 3]
  | 1 => ![x 2, faceSgn b.face, x 3]
  | _ => ![x 2, x 3, faceSgn b.face]

/-- The Cayley vector `r = ρ c`. -/
noncomputable def rR (b : Box) (x : ℕ → ℝ) : Fin 3 → ℝ := fun k => x 4 * b.cR x k

end Box

namespace Box

/-- The point with box coordinates `t` (and the other coordinates of `x`). -/
noncomputable def pt (b : Box) (x t : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < 5 then b.l i + (b.h i - b.l i) * t i else x i

theorem pt_unit {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) : b.pt x (b.unit x) = x := by
  funext i
  simp only [pt, unit]
  split
  · rename_i hi
    split
    · rename_i h0
      have h0' : ((b.h i - b.l i : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h0'
      obtain ⟨h1, h2⟩ := hx i hi
      linarith
    · rename_i h0
      have h0' : ((b.h i - b.l i : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h0
      push_cast at h0' ⊢
      field_simp
      ring
  · rfl

theorem pt_mem {b : Box} {x t : ℕ → ℝ} (hx : b.InBox x) (ht : ∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) :
    b.InBox (b.pt x t) := by
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  obtain ⟨t0, t1⟩ := ht i hi
  have hw : (0 : ℝ) ≤ b.h i - b.l i := by linarith
  simp only [pt, hi, ite_true]
  constructor
  · nlinarith
  · nlinarith

end Box

/-- `zᵢ = tᵢ / (1 - tᵢ)` -/
noncomputable def zOf (t : ℕ → ℝ) : ℕ → ℝ := fun i => t i / (1 - t i)

section
variable {b : Box} {x t : ℕ → ℝ}

theorem real_hom {i : ℕ} (hi : i < 5) (ht : t i < 1) :
    (b.hom i).real (zOf t) = b.den * b.pt x t i / (1 - t i) := by
  have h1 : (1 - t i) ≠ 0 := by linarith
  simp only [Box.hom, Ex.real, zOf, Box.pt, hi, ite_true]
  push_cast
  rw [Box.A_eq hi, Box.B_eq hi]
  field_simp
  ring

theorem real_one1 {i : ℕ} (ht : t i < 1) : (one1 i).real (zOf t) = 1 / (1 - t i) := by
  have h1 : (1 - t i) ≠ 0 := by linarith
  simp only [one1, Ex.real, zOf]
  push_cast
  field_simp
  ring

end

/-! ### The view -/

def Box.vdeg (_ : Box) (i : ℕ) : ℕ := if i = 0 ∨ i = 1 then 1 else 0
def Box.ldeg (_ : Box) (i : ℕ) : ℕ := if i = 2 ∨ i = 3 ∨ i = 4 then 1 else 0

/-- Use the fixed packing layout once the gap degree identity is proved. -/
theorem Ex.nonneg_gap_eq {e : Ex} {b : Box}
    (h : ∀ i, e.deg i = b.vdeg i + 2 * b.ldeg i) :
    e.nonnegWithDegrees gapDegree = e.nonneg := by
  apply congrArg e.nonnegWithDegrees
  funext i
  rw [h]
  simp only [gapDegree, Box.vdeg, Box.ldeg]
  split_ifs <;> omega

def mix (a b c d u v : ℝ) : ℝ :=
  ((1-u)*a+u*b)*(1-v) + ((1-u)*c+u*d)*v

def upper (vs : List V3) (b : Box) (ts : List Term) (t : ℕ → ℝ) : ℝ :=
  let f := bound vs b ts
  let p := b.A 0
  let q := b.A 1
  let r := p+b.B 0
  let s := q+b.B 1
  mix (f p q) (f r q) (f p s) (f r s) (t 0) (t 1)

section
variable {b : Box} {x t : ℕ → ℝ}
theorem real_viewH (ht : ∀ i < 5, t i < 1) :
    let y := b.pt x t
    let PV := ∏ i ∈ range 5, (1 - t i) ^ b.vdeg i
    b.viewH.1.real (zOf t) * PV = (b.den : ℝ) * y 0 ∧
    b.viewH.2.1.real (zOf t) * PV = (b.den : ℝ) * y 1 ∧
    b.viewH.2.2.real (zOf t) * PV = (b.den : ℝ) := by
  intro y PV
  have a0 : (1 - t 0) ≠ 0 := by linarith [ht 0 (by norm_num)]
  have a1 : (1 - t 1) ≠ 0 := by linarith [ht 1 (by norm_num)]
  have h0 := real_hom (b := b) (x := x) (i := 0) (by norm_num) (ht 0 (by norm_num))
  have h1 := real_hom (b := b) (x := x) (i := 1) (by norm_num) (ht 1 (by norm_num))
  have o0 := real_one1 (ht 0 (by norm_num))
  have o1 := real_one1 (ht 1 (by norm_num))
  simp only [PV,y,Box.viewH,Box.vdeg,Ex.real,h0,h1,o0,o1,prod_range_succ,prod_range_zero]
  refine ⟨?_, ?_, ?_⟩ <;> (simp; field_simp)

theorem real_outerH (ht : ∀ i < 5, t i < 1) (vs : List V3) (ts : List Term) :
    (outerH vs b ts).real (zOf t) * (∏ i ∈ range 5, (1 - t i) ^ b.vdeg i) = upper vs b ts t := by
  have a0 : (1 - t 0) ≠ 0 := by linarith [ht 0 (by norm_num)]
  have a1 : (1 - t 1) ≠ 0 := by linarith [ht 1 (by norm_num)]
  simp only [Box.vdeg,Ex.real,prod_range_succ,prod_range_zero,outerH,upper,mix]
  simp [zOf]
  field_simp

theorem real_liftH (ht : ∀ i < 5, t i < 1) :
    let y := b.pt x t
    let PL := ∏ i ∈ range 5, (1 - t i) ^ b.ldeg i
    b.liftH.1.real (zOf t) * PL = (b.den : ℝ) ^ 2 ∧
    b.liftH.2.1.real (zOf t) * PL = (b.den : ℝ) ^ 2 * b.rR y 0 ∧
    b.liftH.2.2.1.real (zOf t) * PL = (b.den : ℝ) ^ 2 * b.rR y 1 ∧
    b.liftH.2.2.2.real (zOf t) * PL = (b.den : ℝ) ^ 2 * b.rR y 2 := by
  intro y PL
  have a2 : (1 - t 2) ≠ 0 := by linarith [ht 2 (by norm_num)]
  have a3 : (1 - t 3) ≠ 0 := by linarith [ht 3 (by norm_num)]
  have a4 : (1 - t 4) ≠ 0 := by linarith [ht 4 (by norm_num)]
  have h2 := real_hom (b := b) (x := x) (i := 2) (by norm_num) (ht 2 (by norm_num))
  have h3 := real_hom (b := b) (x := x) (i := 3) (by norm_num) (ht 3 (by norm_num))
  have h4 := real_hom (b := b) (x := x) (i := 4) (by norm_num) (ht 4 (by norm_num))
  have o2 := real_one1 (ht 2 (by norm_num))
  have o3 := real_one1 (ht 3 (by norm_num))
  have o4 := real_one1 (ht 4 (by norm_num))
  have hs : (((if b.face % 2 = 0 then 1 else -1 : ℤ)) : ℝ) = Box.faceSgn b.face := by
    unfold Box.faceSgn; split <;> simp
  rcases hf : b.face / 2 with _ | _ | f <;>
    simp only [PL, y, Box.liftH, Box.ldeg, Box.rR, Box.cR, hf, Ex.real,
      h2, h3, h4, o2, o3, o4, prod_range_succ, prod_range_zero, Int.cast_mul, hs] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp; field_simp)

end

def gform (pv qv kv lo r0 r1 r2 : ℝ) (α β : ℝ × ℝ × ℝ) (U : ℝ) : ℝ :=
  (lo ^ 2 - (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) * (-α.1 * pv - β.1 * qv + (α.2.1 + β.2.2) * kv) +
    2 * ((-(pv * r0) + kv * r1) * (α.1 * r0 + α.2.1 * r1 + α.2.2 * r2) +
      (-(qv * r0) + kv * r2) * (β.1 * r0 + β.2.1 * r1 + β.2.2 * r2)) +
    2 * lo * ((-(pv * (α.2.2 * r1 - α.2.1 * r2)) + kv * (α.1 * r2 - α.2.2 * r0)) +
      (-(qv * (β.2.2 * r1 - β.2.1 * r2)) + kv * (β.2.1 * r0 - β.1 * r1))) -
    (lo ^ 2 + (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)) * U

def castV (X : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := (X.1, X.2.1, X.2.2)

theorem real_gapPolynomial (b : Box) (ts : List Term) (vs : List V3) (outer : Ex) (z : ℕ → ℝ) :
    (gapPolynomial b ts vs outer).real z =
      gform (b.viewH.1.real z) (b.viewH.2.1.real z) (b.viewH.2.2.real z) (b.liftH.1.real z)
        (b.liftH.2.1.real z) (b.liftH.2.2.1.real z) (b.liftH.2.2.2.real z)
        (castV (wsum (ts.map (·.w.1)) (ts.map fun t => vs.getD t.s (0,0,0))))
        (castV (wsum (ts.map (·.w.2)) (ts.map fun t => vs.getD t.s (0,0,0))))
        (outer.real z) := by
  simp only [gapPolynomial, Ex.real, Ex.sub, dotE, dotC, gform, castV]
  push_cast
  ring

theorem deg_viewH (b : Box) (i : ℕ) :
    b.viewH.1.deg i = b.vdeg i ∧ b.viewH.2.1.deg i = b.vdeg i ∧ b.viewH.2.2.deg i = b.vdeg i := by
  simp only [Box.viewH,Box.vdeg,Ex.deg,Box.hom,one1]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem deg_liftH (b : Box) (i : ℕ) :
    b.liftH.1.deg i = b.ldeg i ∧ b.liftH.2.1.deg i = b.ldeg i ∧
      b.liftH.2.2.1.deg i = b.ldeg i ∧ b.liftH.2.2.2.deg i = b.ldeg i := by
  rcases hf : b.face / 2 with _ | _ | f <;>
    simp only [Box.liftH, Box.ldeg, hf, Ex.deg, Box.hom, one1] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem deg_gapPolynomial (b : Box) (ts : List Term) (vs : List V3) (i : ℕ)
    {outer : Ex} (h : outer.deg i = b.vdeg i) :
    (gapPolynomial b ts vs outer).deg i = b.vdeg i + 2 * b.ldeg i := by
  obtain ⟨v1, v2, v3⟩ := deg_viewH b i
  obtain ⟨l0, l1, l2, l3⟩ := deg_liftH b i
  simp only [h, gapPolynomial, Ex.deg, Ex.sub, dotE, dotC, v1, v2, v3, l0, l1, l2, l3]
  omega

theorem deg_gapE (b : Box) (ts : List Term) (vs : List V3) (i : ℕ) :
    (gapE b ts vs).deg i = b.vdeg i + 2 * b.ldeg i := by
  apply deg_gapPolynomial
  simp only [outerH, Ex.deg, Box.vdeg]
  split_ifs <;> omega

/-- The support gap is linear in the view coordinates and quadratic in the
homogeneous rotation coordinates. -/
theorem scale_gform (PV PL pv qv kv lo r0 r1 r2 : ℝ) (α β : ℝ × ℝ × ℝ) (U : ℝ) :
    PV * PL ^ 2 * gform pv qv kv lo r0 r1 r2 α β U =
      gform (pv * PV) (qv * PV) (kv * PV) (lo * PL) (r0 * PL) (r1 * PL) (r2 * PL) α β (U*PV) := by
  unfold gform
  ring

theorem wsum_cons (w : ℤ) (ws : List ℤ) (X : ℤ × ℤ × ℤ) (Xs : List (ℤ × ℤ × ℤ)) :
    wsum (w :: ws) (X :: Xs) = (w * X.1 + (wsum ws Xs).1, w * X.2.1 + (wsum ws Xs).2.1,
      w * X.2.2 + (wsum ws Xs).2.2) := rfl

section
variable (b : Box) (x : ℕ → ℝ)

theorem continuous_pt (i : ℕ) : Continuous fun t : ℕ → ℝ => b.pt x t i := by
  unfold Box.pt
  split
  · fun_prop
  · fun_prop

theorem continuous_rR (k : Fin 3) : Continuous fun t : ℕ → ℝ => b.rR (b.pt x t) k := by
  have h := continuous_pt b x
  unfold Box.rR Box.cR
  rcases b.face / 2 with _ | _ | f <;> fin_cases k <;> simp <;> fun_prop

end

theorem gap_nonneg {b : Box} {ts : List Term} {vs : List V3}
    (hok : (gapE b ts vs).nonneg = true) {x : ℕ → ℝ} (hx : b.InBox x) :
    0 ≤ gform (b.den*x 0) (b.den*x 1) b.den 1 (b.rR x 0) (b.rR x 1) (b.rR x 2)
      (castV (wsum (ts.map (·.w.1)) (ts.map fun t => vs.getD t.s (0,0,0))))
      (castV (wsum (ts.map (·.w.2)) (ts.map fun t => vs.getD t.s (0,0,0))))
      (upper vs b ts (b.unit x)) := by
  set α := castV (wsum (ts.map (·.w.1)) (ts.map fun t => vs.getD t.s (0,0,0)))
  set β := castV (wsum (ts.map (·.w.2)) (ts.map fun t => vs.getD t.s (0,0,0)))
  let F : (ℕ → ℝ) → ℝ := fun t =>
    let y := b.pt x t
    (b.den : ℝ)^4 * gform (b.den*y 0) (b.den*y 1) b.den 1 (b.rR y 0)
      (b.rR y 1) (b.rR y 2) α β (upper vs b ts t)
  have hF : Continuous F := by
    have hp := continuous_pt b x 0
    have hq := continuous_pt b x 1
    have h0 := continuous_rR b x 0
    have h1 := continuous_rR b x 1
    have h2 := continuous_rR b x 2
    simp only [F,upper,mix, gform]
    fun_prop
  have hint : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ range 5, (1 - t i) ^ (gapE b ts vs).deg i) *
        (gapE b ts vs).real (fun i => t i / (1 - t i)) := by
    intro t ht
    have ht' : ∀ i < 5, t i < 1 := fun i hi => (ht i hi).2
    obtain ⟨v1, v2, v3⟩ := real_viewH (b := b) (x := x) ht'
    have v4 := real_outerH (b := b) ht' vs ts
    obtain ⟨l0, l1, l2, l3⟩ := real_liftH (b := b) (x := x) ht'
    have hprod : (∏ i ∈ range 5, (1 - t i) ^ (gapE b ts vs).deg i) =
        (∏ i ∈ range 5, (1 - t i) ^ b.vdeg i) * (∏ i ∈ range 5, (1 - t i) ^ b.ldeg i) ^ 2 := by
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [deg_gapE, pow_add, pow_mul']
    have hz : (fun i => t i / (1 - t i)) = zOf t := rfl
    rw [hprod, hz, gapE, real_gapPolynomial]
    simp only [F]
    rw [scale_gform, v1, v2, v3, v4, l0, l1, l2, l3]
    simp only [gform]
    ring
  have h := Ex.nonneg_sound hok F hF hint (b.unit x) (fun i hi => Box.unit_mem hx i hi)
  simp only [F, Box.pt_unit hx] at h
  have hd : (0 : ℝ) < b.den := by exact_mod_cast Box.den_pos b
  exact (mul_nonneg_iff_of_pos_left (pow_pos hd _)).mp h

end
end Chiral
end
