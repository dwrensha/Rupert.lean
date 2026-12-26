module

public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedTetrahedron

open RationalShadow VertexOrbits

/-- Cyclic permutations and an odd number of sign changes of (3, 1, 1). -/
def verticesQ : Fin 12 → Fin 3 → ℚ :=
  cyclic ![![-3, -1, -1], ![-3, 1, 1], ![3, -1, 1], ![3, 1, -1]]

def vertices (i : Fin 12) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ ![1/6, -2/9]
    (rotation_mem_SO3 ⟨5, -2, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨9, -6, -1, 0⟩ (by decide +kernel))
    [(4, 3, 6), (1, 0, 4), (5, 3, 7), (1, 0, 6)]
  decide +kernel

end TruncatedTetrahedron
