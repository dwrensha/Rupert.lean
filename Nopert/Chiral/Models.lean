module
public import Nopert.Chiral.Bounds
public import Nopert.Chiral.Geometry
public import Nopert.Cayley.Soundness.CayleyMatrix

@[expose] public section
namespace Chiral
open Cayley Matrix
noncomputable section
set_option maxHeartbeats 2500000

def V (vs : List V3) (i : ℕ) := vec (castV (vs.getD i (0,0,0)))

theorem inner_one (p q x y z : ℝ) (t : Term) (vs : List V3) :
    let X := vs.getD t.s (0,0,0)
    gform p q 1 1 x y z (castV (t.w.1*X.1,t.w.1*X.2.1,t.w.1*X.2.2))
      (castV (t.w.2*X.1,t.w.2*X.2.1,t.w.2*X.2.2)) 0 =
    cayleyDenom x y z * score p q t.w.1 t.w.2
      ((cayleyMatrix x y z).toEuclideanLin (V vs t.s)) := by
  simp [gform,castV,score,V,vec,toLpLin_apply,cayleyMatrix]
  have hd := cayleyDenom_pos x y z
  field_simp
  ring

theorem inner_sum (p q x y z : ℝ) (ts : List Term) (vs : List V3) :
    gform p q 1 1 x y z
      (castV (wsum (ts.map (·.w.1)) (ts.map fun t => vs.getD t.s (0,0,0))))
      (castV (wsum (ts.map (·.w.2)) (ts.map fun t => vs.getD t.s (0,0,0)))) 0 =
    cayleyDenom x y z * (ts.map fun t => score p q t.w.1 t.w.2
      ((cayleyMatrix x y z).toEuclideanLin (V vs t.s))).sum := by
  induction ts with
  | nil => simp [wsum,castV,gform]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,wsum_cons,mul_add,← ih,← inner_one]
    simp only [gform,castV]; push_cast; ring

end
end Chiral
end
