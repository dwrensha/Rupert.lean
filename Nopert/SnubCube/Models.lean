module
public import Nopert.Chiral.Models
public import Nopert.SnubCube.Geometry

@[expose] public section
namespace SnubCube.FD
open Chiral
open Cayley Matrix
noncomputable section
set_option maxHeartbeats 2500000

def diff (p q x y z : ℝ) (v : ℕ → ℝ³) (j : Term → Fin 24) (t : Term) :=
  score p q t.w.1 t.w.2 ((cayleyMatrix x y z).toEuclideanLin (v t.s)) -
    score p q t.w.1 t.w.2 (v (j t))

theorem support_ge (vs : List V3) (d p q : ℤ) (t : Term) (i : Fin 24)
    (hv : vs.length = 24) :
    let X := V vs i
    (-(t.w.1:ℝ)*p - t.w.2*q)*X 0 + t.w.1*d*X 1 + t.w.2*d*X 2 ≤ support vs d p q t := by
  let f (v : V3) := (-t.w.1*p-t.w.2*q)*v.1+t.w.1*d*v.2.1+t.w.2*d*v.2.2
  have aux (l : List V3) (m : ℤ) :
      m ≤ l.foldl (fun a v => max a (f v)) m ∧
      ∀ v ∈ l, f v ≤ l.foldl (fun a v => max a (f v)) m := by
    induction l generalizing m with
    | nil => simp
    | cons v l ih =>
      obtain ⟨h,h'⟩ := ih (max m (f v))
      refine ⟨(le_max_left _ _).trans h,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (le_max_right _ _).trans h
      · exact h' w hw
  have hm : vs.getD i (0,0,0) ∈ vs := by
    have hi : i.val < vs.length := hv.symm ▸ i.isLt
    simp [List.getD,hi]
  have e : f (vs.getD i (0,0,0)) ≤ support vs d p q t := (aux vs 0).2 _ hm
  simp [V,vec,castV]
  simp [f,List.getD] at e
  exact_mod_cast e

def atCorner (vs : List V3) (b : Box) (t : Term) (i : Fin 24) (p q : ℤ) :=
  let X := V vs i
  (-(t.w.1:ℝ)*p-t.w.2*q)*X 0 + t.w.1*b.den*X 1 + t.w.2*b.den*X 2

theorem upper_ge (vs : List V3) (b : Box) (ts : List Term) (j : Term → Fin 24)
    (hv : vs.length = 24) {x : ℕ → ℝ} (hx : b.InBox x) :
    (b.den:ℝ) * (ts.map fun t => score (x 0) (x 1) t.w.1 t.w.2 (V vs (j t))).sum ≤
      upper vs b ts (b.unit x) := by
  induction ts with
  | nil => simp [upper,bound,mix]
  | cons t ts ih =>
    let f := atCorner vs b t (j t)
    let P := b.A 0
    let Q := b.A 1
    let R := P+b.B 0
    let S := Q+b.B 1
    let u := b.unit x 0
    let v := b.unit x 1
    have he : (b.den:ℝ)*score (x 0) (x 1) t.w.1 t.w.2 (V vs (j t)) =
        mix (f P Q) (f R Q) (f P S) (f R S) u v := by
      conv_lhs => rw [← congrFun (Box.pt_unit hx) 0,← congrFun (Box.pt_unit hx) 1]
      simp [Box.pt,score,mix,f,P,Q,R,S,u,v,atCorner,Box.A_eq (i:=0) (by decide),
        Box.A_eq (i:=1) (by decide),Box.B_eq (i:=0) (by decide),Box.B_eq (i:=1) (by decide)]
      ring
    let g := fun p q => (support vs b.den p q t : ℝ)
    have hfg (p q) : f p q ≤ g p q := support_ge vs _ _ _ t _ hv
    have hu : 0 ≤ u ∧ u ≤ 1 := Box.unit_mem hx 0 (by decide)
    have hv' : 0 ≤ v ∧ v ≤ 1 := Box.unit_mem hx 1 (by decide)
    have hm : mix (f P Q) (f R Q) (f P S) (f R S) u v ≤
        mix (g P Q) (g R Q) (g P S) (g R S) u v := by
      have h1 := sub_nonneg.mpr hu.2
      have h2 := sub_nonneg.mpr hv'.2
      unfold mix
      gcongr <;> first | apply hfg | exact hu.1 | exact hv'.1
    rw [List.map_cons,List.sum_cons,mul_add,he]
    apply (add_le_add hm ih).trans
    apply le_of_eq
    simp only [upper,bound,mix,List.map_cons,List.sum_cons,Int.cast_add,g,R,S,P,Q,u,v]
    ring

theorem model_ok {vs : List V3} {b : Box} {ts : List Term}
    (hok : (gapE b ts vs).nonneg = true) (hv : vs.length = 24) (j : Term → Fin 24)
    {x : ℕ → ℝ} (hx : b.InBox x) :
    0 ≤ (ts.map (diff (x 0) (x 1) (b.rR x 0) (b.rR x 1) (b.rR x 2) (V vs) j)).sum := by
  have he (p q x y z d U : ℝ) (a b : ℝ × ℝ × ℝ) :
      gform (d*p) (d*q) d 1 x y z a b U =
      d*gform p q 1 1 x y z a b 0 - cayleyDenom x y z * U := by
    unfold gform cayleyDenom; ring
  have h := gap_nonneg hok hx
  rw [he,inner_sum] at h
  have hd : (0:ℝ) < b.den := by exact_mod_cast Box.den_pos b
  have hc := cayleyDenom_pos (b.rR x 0) (b.rR x 1) (b.rR x 2)
  have sub (f g : Term → ℝ) : (ts.map fun t => f t - g t).sum = (ts.map f).sum - (ts.map g).sum := by
    clear h hok; induction ts with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  unfold diff
  rw [sub (fun t => score _ _ t.w.1 t.w.2 _) (fun t => score _ _ t.w.1 t.w.2 _)]
  apply (mul_nonneg_iff_of_pos_left (mul_pos hd hc)).mp
  linarith only [h,mul_le_mul_of_nonneg_left (upper_ge vs b ts j hv hx) hc.le]

end
end SnubCube.FD
end
