module
public import Nopert.Chiral.Error

/-! A nonempty, balanced list of strict inequalities contradicts the
nonnegative polynomial bound, even with an arbitrary translation. -/
@[expose] public section
namespace Chiral.Packed
open Cayley
noncomputable section
set_option maxHeartbeats 3500000

def Passage (n : ℕ) (W : Cloud) (p q x y z : ℝ) : Prop :=
  ∃ A B : ℝ, ∀ i < n, ∀ (u v : ℝ), u ≠ 0 ∨ v ≠ 0 → ∃ j < n,
    u*A+v*B + score p q u v ((cayleyMatrix x y z).toEuclideanLin (W i)) <
      score p q u v (W j)

variable {g : Grid} {W : Cloud} {b : Box} {X : ℕ → ℝ}

theorem coord_bound (hu : UnitBox b) (hx : b.InBox X) (i : ℕ) (hi : i < 5) :
    |X i| ≤ 1 :=
  abs_le.mpr ⟨(hu i hi).1.trans (hx i hi).1,(hx i hi).2.trans (hu i hi).2⟩

theorem face_bound (hu : UnitBox b) (hx : b.InBox X) (hρ : 0 ≤ X 4) (k : Fin 3) :
    |b.rR X k| ≤ X 4 := by
  have e : |Box.faceSgn b.face| = 1 := by unfold Box.faceSgn; split <;> simp
  rw [Box.rR,abs_mul,abs_of_nonneg hρ]
  apply mul_le_of_le_one_right hρ
  unfold Box.cR
  rcases b.face / 2 with _ | _ | _ <;> fin_cases k <;>
    simp [e,coord_bound hu hx 2 (by decide),coord_bound hu hx 3 (by decide)]

def innerTerm (g : Grid) (b : Box) (X : ℕ → ℝ) (t : Term) :=
  score (X 0) (X 1) t.w.1 t.w.2
    ((cayleyMatrix (b.rR X 0) (b.rR X 1) (b.rR X 2)).toEuclideanLin (V g.vs t.s))

def rowValue (g : Grid) (b : Box) (X : ℕ → ℝ) (A B : ℝ) (r : Row) :=
  let t := r.term
  let D := cayleyDenom (b.rR X 0) (b.rR X 1) (b.rR X 2)
  (b.den:ℝ)*D*(t.w.1*A + t.w.2*B + innerTerm g b X t) -
    D*mix r.h00 r.h10 r.h01 r.h11 (b.unit X 0) (b.unit X 1) -
    32*mass t*b.den*X 4

theorem row_negative (hg : Valid g) (hc : Close g W) (hx : b.InBox X) (hu : UnitBox b)
    (hρ : 0 ≤ X 4) {r : Row} (hr : rowOK g b r = true) (A B : ℝ)
    (h : ∀ i < g.n, ∀ (u v : ℝ), u ≠ 0 ∨ v ≠ 0 → ∃ j < g.n, u*A+v*B +
      score (X 0) (X 1) u v
        ((cayleyMatrix (b.rR X 0) (b.rR X 1) (b.rR X 2)).toEuclideanLin (W i)) <
      score (X 0) (X 1) u v (W j)) : rowValue g b X A B r < 0 := by
  have hr' := hr
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hr'
  obtain ⟨hw,ht⟩ := hr'.1.1.1.1
  have hn : (r.term.w.1:ℝ) ≠ 0 ∨ (r.term.w.2:ℝ) ≠ 0 := by
    by_contra! hz
    exact hw (Prod.ext (by exact_mod_cast hz.1) (by exact_mod_cast hz.2))
  obtain ⟨j,hj,hj'⟩ := h _ ht _ _ hn
  have hs := row_support hg hc hx hu hr hj
  have he := displacement (le_trans (le_abs_self _) (coord_bound hu hx 4 (by decide)))
    (face_bound hu hx hρ 0) (face_bound hu hx hρ 1) (face_bound hu hx hρ 2)
    (coord_bound hu hx 0 (by decide)) (coord_bound hu hx 1 (by decide))
    r.term _ (hc _ ht)
  have hd : (0:ℝ) < b.den := by exact_mod_cast Box.den_pos b
  have hp := cayleyDenom_pos (b.rR X 0) (b.rR X 1) (b.rR X 2)
  have hl (u v : ℝ) (Y Z : ℝ³) : score (X 0) (X 1) u v (Y-Z) =
      score (X 0) (X 1) u v Y - score (X 0) (X 1) u v Z := by
    simp only [score,PiLp.sub_apply]; ring
  simp only [delta,map_sub,hl] at hs he
  unfold rowValue innerTerm
  linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_left he hd.le,
    mul_lt_mul_of_pos_left hj' (mul_pos hd hp)]

theorem aggregate (g : Grid) (b : Box) (X : ℕ → ℝ) (A B : ℝ) (rs : List Row) :
    let D := cayleyDenom (b.rR X 0) (b.rR X 1) (b.rR X 2)
    let ts := rs.map Row.term
    (b.den:ℝ)*D*((((rs.map fun r => r.term.w.1).sum:ℤ):ℝ)*A +
      (((rs.map fun r => r.term.w.2).sum:ℤ):ℝ)*B + (ts.map (innerTerm g b X)).sum) -
      D*ceiling rs (b.unit X) - 32*((ts.map mass).sum:ℝ)*b.den*X 4 =
    (rs.map (rowValue g b X A B)).sum := by
  induction rs with
  | nil => simp [ceiling,mix]
  | cons r rs ih =>
    simp only [ceiling,mix,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    rw [← ih]
    simp only [rowValue,mix]
    ring

theorem cert_sound (hg : Valid g) (hc : Close g W) (hx : b.InBox X) (hu : UnitBox b)
    (hρ : 0 ≤ X 4) {rs : List Row} (hok : cert g b rs = true) :
    ¬ Passage g.n W (X 0) (X 1) (b.rR X 0) (b.rR X 1) (b.rR X 2) := by
  rintro ⟨A,B,h⟩
  simp only [cert,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hne,hr⟩,ha⟩,hb⟩,hp⟩ := hok
  have neg (l : List Row) (hl : ∀ r ∈ l, rowOK g b r = true) (hn : l ≠ []) :
      (l.map (rowValue g b X A B)).sum < 0 := by
    induction l with
    | nil => contradiction
    | cons t ts ih =>
      have ht := row_negative hg hc hx hu hρ (hl _ List.mem_cons_self) A B h
      rw [List.map_cons,List.sum_cons]
      by_cases h0 : ts = []
      · simpa [h0] using ht
      · exact add_neg ht (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h0)
  have hneg := neg rs hr hne
  rw [← aggregate,ha,hb] at hneg
  have he (p q x y z d U : ℝ) (a b : ℝ × ℝ × ℝ) :
      gform (d*p) (d*q) d 1 x y z a b U =
      d*gform p q 1 1 x y z a b 0 - cayleyDenom x y z * U := by
    unfold gform cayleyDenom; ring
  rw [Ex.nonneg_gap_eq (deg_gap g b rs)] at hp
  have hg' := gap_nonneg hp hx
  rw [he,inner_sum] at hg'
  simp only [Int.cast_zero,zero_mul,zero_add] at hneg
  rw [mul_assoc (b.den:ℝ) (cayleyDenom ..)] at hneg
  exact not_lt_of_ge hg' hneg

end
end Chiral.Packed
end
