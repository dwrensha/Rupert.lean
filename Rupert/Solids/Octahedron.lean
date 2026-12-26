module

public import Rupert.RationalShadow

@[expose] public section

namespace Octahedron

open RationalShadow

/-- The tips of the three coordinate axes on the unit sphere. -/
def verticesQ : Fin 6 → Fin 3 → ℚ :=
  ![![ 1,  0,  0], ![-1,  0,  0],
    ![ 0,  1,  0], ![ 0, -1,  0],
    ![ 0,  0,  1], ![ 0,  0, -1]]

def octahedron (i : Fin 6) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range octahedron)

/- The inner shadow is a hexagon. The outer shadow is a square rotated in the
   xy-plane with cosine 21/29 and sine 20/29. Split it along the diagonal 0–1. -/
theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0
    (rotation_mem_SO3 ⟨2, 1, 1, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨5, 0, 0, 2⟩ (by decide +kernel))
    [(0, 1, 3), (0, 2, 1)]
  decide +kernel

end Octahedron
