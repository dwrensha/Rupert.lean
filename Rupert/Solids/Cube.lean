module

public import Rupert.RationalShadow

@[expose] public section

namespace Cube

open RationalShadow

def cubeQ : Fin 8 → Fin 3 → ℚ :=
  ![![ 1,  1,  1],
    ![ 1, -1,  1],
    ![-1, -1,  1],
    ![-1,  1,  1],
    ![ 1,  1, -1],
    ![ 1, -1, -1],
    ![-1, -1, -1],
    ![-1,  1, -1]]

def cube (i : Fin 8) : ℝ³ := realPoint (cubeQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range cube)

/- Look straight at a face of the inner cube. The outer rotation gives a hexagon
   in which two opposite triangles contain the right and left edges of the square. -/
def outer_quatQ : Quaternion ℚ := ⟨5, 1, 3, 2⟩

noncomputable abbrev outer_rot := matrix_of_quat (realQuat outer_quatQ)

lemma outer_rot_so3 : outer_rot ∈ SO3 := rotation_mem_SO3 outer_quatQ (by decide +kernel)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles cubeQ 0 (rotation_mem_SO3 1 (by decide +kernel)) outer_rot_so3
    [(0, 2, 1), (4, 7, 6)]
  decide +kernel

end Cube
