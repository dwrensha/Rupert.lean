module

public import Rupert.RationalShadow

@[expose] public section

namespace Tetrahedron

open RationalShadow

def verticesQ : Fin 4 → Fin 3 → ℚ :=
  ![![ 1,  1,  1],
    ![ 1, -1, -1],
    ![-1,  1, -1],
    ![-1, -1,  1]]

def inner_quatQ : Quaternion ℚ := ⟨0.857701, -0.119161, 0.443971, 0.230299⟩
def outer_quatQ : Quaternion ℚ := ⟨0.338990, -0.426182, 0.173602, -0.820558⟩
def inner_offsetQ : Fin 2 → ℚ := ![0.098412, -0.165800]

def vertices (i : Fin 4) : ℝ³ := realPoint (verticesQ i)
def inner_quat := realQuat inner_quatQ
def outer_quat := realQuat outer_quatQ
def inner_offset : ℝ² := realPoint inner_offsetQ

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

noncomputable def inner_rot := matrix_of_quat inner_quat
noncomputable def outer_rot := matrix_of_quat outer_quat

lemma inner_rot_so3 : inner_rot ∈ SO3 := rotation_mem_SO3 inner_quatQ (by decide +kernel)
lemma outer_rot_so3 : outer_rot ∈ SO3 := rotation_mem_SO3 outer_quatQ (by decide +kernel)

/-- All four inner vertices project strictly inside a single projected outer face. -/
theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ inner_offsetQ inner_rot_so3 outer_rot_so3 [(0, 3, 1)]
  decide +kernel

end Tetrahedron
