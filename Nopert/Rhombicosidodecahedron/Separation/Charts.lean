module
public import Nopert.Icosahedral.Separation.Charts
public import Nopert.Rhombicosidodecahedron.HoleBounds

@[expose] public section
namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley Cayley.K Cayley.Pack
open scoped Matrix
noncomputable section

variable {b : KBox} {X : Fin 5 → ℝ}

theorem corner_fit (hx : X ∈ b.pts) (hf : b.face < 4) (hh : 0 < X 4) :
    Fits (cell b true) b.face (Corner.params b.face b.chart X) := by
  let U : ℝ := p2 b.K
  have hU : 0 < U := by unfold U p2; positivity
  let j := min b.chart 3
  let ratio (i : ℕ) : ℝ := if i = j then ((if b.chart = 4 then -1 else 1 : ℤ) : ℝ)
      else X ⟨(if i < j then i else i-1)%5, Nat.mod_lt _ (by decide)⟩
  let sg : ℝ := if b.face%2 = 0 then 1 else -1
  have ratios (i : ℕ) :
      (if i = j then fixed (if b.chart = 4 then -p2 b.K else p2 b.K)
        else span b ((if i < j then i else i-1)%5)).Has (U*ratio i) := by
    unfold ratio
    split
    · split <;> simp [U,fixed,Span.Has]
    · exact coord hx ⟨_,Nat.mod_lt _ (by decide)⟩
  refine ⟨hU,U*ratio 0,U*ratio 1,U*(if b.face < 2 then sg else X 3),
    U*(if b.face < 2 then X 3 else sg),U*ratio 3,U*ratio 2,U*X 4,?_,mul_pos hU hh,?_,?_,?_⟩
  · refine ⟨ratios 0, ratios 1, ?_, ?_, ratios 3, ratios 2, coord hx 4⟩
    all_goals
      simp only [cell,ite_true]
      split <;> first | exact coord hx 3 | exact fixed_unit _ _
  · change U*X 4*(U*ratio 0)/U^2 = X 4*ratio 0
    field_simp
  · change U*X 4*(U*ratio 1)/U^2 = X 4*ratio 1
    field_simp
  · let p := Corner.params b.face b.chart X
    have hr : p 4 = X 4 * ratio 2 := rfl
    have hs : p 2 = (if b.face < 2 then X 3 else X 4 * ratio 3) := rfl
    have ht : p 3 = (if b.face < 2 then X 4 * ratio 3 else X 3) := rfl
    change radiusVec U _ _ _ _ _ = rOf true b.face p
    funext i
    rcases lt_or_ge b.face 2 with h|h
    · have he : b.face / 2 = 0 := by omega
      fin_cases i <;> simp [radiusVec,rOf,faceR,hr,hs,ht,h,he,sg] <;> field_simp
      split <;> ring
    · have he : b.face / 2 = 1 := by omega
      fin_cases i <;> simp [radiusVec,rOf,faceR,hr,hs,ht,not_lt.mpr h,he,sg] <;> field_simp
      split <;> ring

end
end Icosahedral.RID.Sep
end
