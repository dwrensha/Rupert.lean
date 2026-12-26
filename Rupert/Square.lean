module

public import Rupert.RationalShadow

@[expose] public section

namespace Square

open RationalShadow

def verticesQ : Fin 4 → Fin 3 → ℚ :=
  ![![-1, -1, 0], ![1, -1, 0], ![-1, 1, 0], ![1, 1, 0]]

/-- A square in the xy-plane, centered at the origin and with side length 2. -/
abbrev vertices (i : Fin 4) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

/- Turn the inner square edge-on, projecting it to the segment from (-1, 0) to (1, 0).
   Rotate the outer square in its plane with cosine 3/5 and sine -4/5. -/
def inner_quatQ : Quaternion ℚ := ⟨1, 1, 0, 0⟩
def outer_quatQ : Quaternion ℚ := ⟨2, 0, 0, -1⟩

noncomputable abbrev inner_rot := matrix_of_quat (realQuat inner_quatQ)
noncomputable abbrev outer_rot := matrix_of_quat (realQuat outer_quatQ)

lemma inner_rot_so3 : inner_rot ∈ SO3 := rotation_mem_SO3 inner_quatQ (by decide +kernel)
lemma outer_rot_so3 : outer_rot ∈ SO3 := rotation_mem_SO3 outer_quatQ (by decide +kernel)

theorem square_is_rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0 inner_rot_so3 outer_rot_so3 [(0, 1, 2), (0, 3, 2)]
  decide +kernel

end Square
