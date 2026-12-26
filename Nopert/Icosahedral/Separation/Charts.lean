module
public import Nopert.Icosahedral.Separation.Turn
public import Nopert.Cayley.Soundness.KBoxes
public import Nopert.Cayley.Soundness.KGapPoly

@[expose] public section
namespace Icosahedral.Sep
open Cayley Cayley.K Cayley.Pack
open scoped Matrix
noncomputable section

def Fits (c : Cell) (f : ℕ) (p : Fin 5 → ℝ) : Prop :=
  let U : ℝ := c.U
  0 < U ∧ ∃ u v x y z r h : ℝ, Inside c u v x y z r h ∧ 0 < h ∧
    h*u/U^2 = p 0 ∧ h*v/U^2 = p 1 ∧ radiusVec U x y z r h = rOf true f p

variable {b : KBox} {X : Fin 5 → ℝ}

theorem coord (hx : X ∈ b.pts) (i : Fin 5) : (span b i).Has (p2 b.K * X i) := by
  have h := abs_le.mp (hx i)
  simp only [Span.Has,span,Int.cast_sub,Int.cast_add,p2_cast]
  constructor <;> linarith

theorem fixed_unit (U : ℤ) (e : Prop) [Decidable e] :
    (fixed (if e then U else -U)).Has (U * (if e then (1:ℝ) else -1)) := by
  split <;> simp [fixed,Span.Has]

theorem global_fit (hx : X ∈ b.pts) : Fits (cell b false) b.face X := by
  let U : ℝ := p2 b.K
  have hU : 0 < U := by unfold U p2; positivity
  let w := faceR b.face (X 2) (X 3)
  refine ⟨hU, U*X 0,U*X 1,U*w 0,U*w 1,U*w 2,U*X 4,U,?_,hU,?_,?_,?_⟩
  · refine ⟨coord hx 0,coord hx 1,?_,?_,?_,coord hx 4,le_rfl,le_rfl⟩
    all_goals
      simp only [cell, Bool.false_eq_true, ite_false, w, faceR, gFace, U]
      generalize b.face / 2 = j
      match j with
      | 0 | 1 | _ + 2 =>
        simp only [ite_true, ite_false, Nat.succ_ne_zero, reduceCtorEq, Matrix.cons_val]
        first | exact coord hx 2 | exact coord hx 3 | exact fixed_unit _ _
  · change U*(U*X 0)/U^2 = X 0
    field_simp
  · change U*(U*X 1)/U^2 = X 1
    field_simp
  · change radiusVec U _ _ _ _ _ = _
    funext i
    fin_cases i <;> simp [radiusVec,rOf,w] <;> field_simp

end
end Icosahedral.Sep
end
