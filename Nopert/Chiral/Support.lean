module
public import Nopert.Chiral.Boxes
public import Nopert.Chiral.Packed
public import Nopert.Chiral.Arithmetic

/-! The approximate vertex is used twice in the support test. We
reserve the full rounding error for distinct vertices while allowing
exact equality for the comparison of a vertex to itself. -/
@[expose] public section
namespace Chiral.Packed
noncomputable section
set_option maxHeartbeats 2500000

abbrev Cloud := ℕ → ℝ³

def delta (g : Grid) (W : Cloud) (i : ℕ) := W i - V g.vs i

def Close (g : Grid) (W : Cloud) : Prop :=
  ∀ i < g.n, ∀ k, |delta g W i k| ≤ 1

def project (t : Term) (d p q : ℝ) (X : ℝ³) : ℝ :=
  (-(t.w.1:ℝ)*p-t.w.2*q)*X 0 + t.w.1*d*X 1 + t.w.2*d*X 2

theorem mass_eq (t : Term) : (mass t:ℝ) = |(t.w.1:ℝ)|+|(t.w.2:ℝ)| := by
  simp [mass]

theorem project_bound (t : Term) {d p q R : ℝ} (hd : 0 ≤ d) (hp : |p| ≤ d)
    (hq : |q| ≤ d) (_hR : 0 ≤ R) (X : ℝ³) (hx : ∀ k, |X k| ≤ R) :
    |project t d p q X| ≤ 2*mass t*d*R := by
  have aux (u : ℝ) (hu : |u| ≤ d) (k : Fin 3) : |d*X k-u*X 0| ≤ 2*d*R := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hd]
    linarith only [mul_le_mul hu (hx 0) (abs_nonneg _) hd,mul_le_mul_of_nonneg_left (hx k) hd]
  rw [show project t d p q X = t.w.1*(d*X 1-p*X 0) + t.w.2*(d*X 2-q*X 0) by
    unfold project; ring,mass_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (aux p hp 1) (abs_nonneg (t.w.1:ℝ)),
    mul_le_mul_of_nonneg_left (aux q hq 2) (abs_nonneg (t.w.2:ℝ))]

theorem corner {g : Grid} {W : Cloud} (hg : Valid g) (hc : Close g W)
    {t : Term} (ht : t.s < g.n) {d p q h : ℤ} (hok : test g t d p q h = true)
    (hd : 0 ≤ (d:ℝ)) (hp : |(p:ℝ)| ≤ d) (hq : |(q:ℝ)| ≤ d)
    {j : ℕ} (hj : j < g.n) :
    project t d p q (W j - delta g W t.s) ≤ h := by
  have hw : project t d p q (V g.vs j) + (if j = t.s then 0 else 4*(mass t:ℝ)*d) ≤ h := by
    have hh := Int.cast_le (R:=ℝ) |>.mpr (test_sound hg ht hok hj)
    simp [project,V,Chiral.vec,castV,point] at hh ⊢
    split_ifs at * <;> simpa using hh
  by_cases he : j = t.s
  · subst j
    simpa [delta] using hw
  simp only [he,ite_false] at hw
  have hh := project_bound t hd hp hq (show (0:ℝ) ≤ 2 by norm_num)
    (delta g W j - delta g W t.s) (by
      intro k
      rw [PiLp.sub_apply]
      exact (abs_sub _ _).trans (by linarith [hc j hj k,hc t.s ht k]))
  have eq : project t d p q (W j - delta g W t.s) = project t d p q (V g.vs j) +
      project t d p q (delta g W j - delta g W t.s) := by
    simp only [project,delta,PiLp.sub_apply]
    ring
  linarith only [eq,hw,(abs_le.mp hh).2]

theorem row_support {g : Grid} {W : Cloud} (hg : Valid g) (hc : Close g W)
    {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (hu : UnitBox b) {r : Row}
    (hr : rowOK g b r = true) {j : ℕ} (hj : j < g.n) :
    let t := r.term
    (b.den:ℝ)*score (x 0) (x 1) t.w.1 t.w.2 (W j - delta g W t.s) ≤
      mix r.h00 r.h10 r.h01 r.h11 (b.unit x 0) (b.unit x 1) := by
  intro t
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨_,ht⟩,h00⟩,h10⟩,h01⟩,h11⟩ := hr
  let P := b.A 0
  let Q := b.A 1
  let R := P+b.B 0
  let S := Q+b.B 1
  let f := fun p q : ℤ => project t b.den p q (W j - delta g W t.s)
  let u := b.unit x 0
  let v := b.unit x 1
  have he : (b.den:ℝ)*score (x 0) (x 1) t.w.1 t.w.2 (W j - delta g W t.s) =
      mix (f P Q) (f R Q) (f P S) (f R S) u v := by
    conv_lhs => rw [← congrFun (Box.pt_unit hx) 0,← congrFun (Box.pt_unit hx) 1]
    simp [Box.pt,score,mix,f,P,Q,R,S,u,v,project,Box.A_eq (i:=0) (by decide),
      Box.A_eq (i:=1) (by decide),Box.B_eq (i:=0) (by decide),Box.B_eq (i:=1) (by decide)]
    ring
  have hd : 0 ≤ ((b.den:ℤ):ℝ) := by simp
  have bounds (i : ℕ) (hi : i < 5) :
      |(b.A i:ℝ)| ≤ ((b.den:ℤ):ℝ) ∧ |((b.A i + b.B i:ℤ):ℝ)| ≤ ((b.den:ℤ):ℝ) := by
    rw [Int.cast_add,Box.A_eq hi,Box.B_eq hi,Int.cast_natCast]
    obtain ⟨a,c⟩ := hu i hi
    have hl := (hx i hi).1.trans (hx i hi).2
    simp only [abs_le]
    have d := Nat.cast_nonneg (α:=ℝ) b.den
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [mul_le_mul_of_nonneg_right a d,
      mul_le_mul_of_nonneg_right c d,mul_le_mul_of_nonneg_right hl d]
  obtain ⟨hp,hr⟩ := bounds 0 (by decide)
  obtain ⟨hq,hs⟩ := bounds 1 (by decide)
  have a : f P Q ≤ r.h00 := by simpa [f,t,P,Q] using corner hg hc ht h00 hd hp hq hj
  have c : f R Q ≤ r.h10 := by simpa [f,t,R,P,Q] using corner hg hc ht h10 hd hr hq hj
  have e : f P S ≤ r.h01 := by simpa [f,t,S,P,Q] using corner hg hc ht h01 hd hp hs hj
  have l : f R S ≤ r.h11 := by simpa [f,t,R,S,P,Q] using corner hg hc ht h11 hd hr hs hj
  have hU : 0 ≤ u ∧ u ≤ 1 := Box.unit_mem hx 0 (by decide)
  have hV : 0 ≤ v ∧ v ≤ 1 := Box.unit_mem hx 1 (by decide)
  have h1 := sub_nonneg.mpr hU.2
  have h2 := sub_nonneg.mpr hV.2
  rw [he]
  unfold mix
  gcongr <;> first | exact hU.1 | exact hV.1

end
end Chiral.Packed
end
