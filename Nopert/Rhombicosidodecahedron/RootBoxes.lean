module
public import Nopert.Rhombicosidodecahedron.Roots
public import Nopert.Icosahedral.RootBoxes
public import Nopert.Rhombicosidodecahedron.Geometry

@[expose] public section

namespace Icosahedral.RID
open Cayley Cayley.K Cayley.Pack
open scoped Matrix

theorem cornerRoot_inv (face chart : Nat) (hf : face < 6) (hc : chart < 5) :
    Inv (cornerRoot face chart) := by
  refine ⟨hc, hf, rfl, rfl, ?_, ?_⟩ <;>
    intro i <;> fin_cases i <;> simp [cornerRoot] <;> split_ifs <;> norm_num

theorem cornerRoot_point (face chart : Nat) (t : Fin 5 → ℝ) :
    kpt (cornerRoot face chart) t =
      ![(1+t 0)/2, (1+t 1)/2, if chart < 3 then t 2 else (1+t 2)/2,
        t 3, (1+t 4)/32] := by
  funext i
  fin_cases i <;> simp [kpt, cornerRoot] <;> (try split_ifs) <;> norm_num <;> ring

end Icosahedral.RID
end
