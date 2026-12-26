module

public import Rupert.RationalShadow

@[expose] public section

namespace TriakisTetrahedron

open RationalShadow

/- This is tom7's triakis tetrahedron scaled by 3/5, so that the
   first four vertices make up a regular tetrahedron with nice unit
   coordinates, and the remaining vertices represent the augmentations
   of each of the faces of that tetrahedron. -/

def verticesQ : Fin 8 → Fin 3 → ℚ :=
  ![![   1,    1,    1],
    ![   1,   -1,   -1],
    ![  -1,    1,   -1],
    ![  -1,   -1,    1],
    ![-3/5,  3/5,  3/5],
    ![ 3/5, -3/5,  3/5],
    ![ 3/5,  3/5, -3/5],
    ![-3/5, -3/5, -3/5]]

def inner_quatQ : Quaternion ℚ := ⟨0.144873924, 0.365747659, -0.854692880, -0.338733344⟩

def inner_offsetQ : Fin 2 → ℚ := ![8.5629464761e-05, 8.9387250451e-05]

def outer_quatQ : Quaternion ℚ := ⟨0.858732110, -0.148912807, -0.352436516, -0.340870417⟩

def vertices (i : Fin 8) : ℝ³ := realPoint (verticesQ i)
def inner_quat := realQuat inner_quatQ
def outer_quat := realQuat outer_quatQ
def inner_offset : ℝ² := realPoint inner_offsetQ

noncomputable def inner_rot := matrix_of_quat inner_quat
noncomputable def outer_rot := matrix_of_quat outer_quat

lemma inner_rot_so3 : inner_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [inner_quat, realQuat, inner_quatQ, Quaternion.normSq_def]

lemma outer_rot_so3 : outer_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [outer_quat, realQuat, outer_quatQ, Quaternion.normSq_def]

/- In the outer shadow, triangle (0, 3, 1) contains inner vertices 0, 1, 5, 6.
   Triangle (0, 4, 6) contains the other four. -/
theorem rupert : IsRupert vertices := by
  apply rupert_of_triangles verticesQ inner_offsetQ inner_rot_so3 outer_rot_so3
    [(0, 3, 1), (0, 4, 6)]
  decide +kernel

end TriakisTetrahedron
