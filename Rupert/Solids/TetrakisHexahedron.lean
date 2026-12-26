module

public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TetrakisHexahedron

open RationalShadow VertexOrbits

def verticesQ : Fin 14 → Fin 3 → ℚ :=
  corners 2 ++ᵥ axes 3

def vertices (i : Fin 14) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0
    (rotation_mem_SO3 ⟨4, 0, 0, 1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨7, 0, -3, -1⟩ (by decide +kernel))
    [(6, 13, 4), (3, 1, 12), (6, 3, 12), (6, 13, 3),
     (6, 12, 4)]
  decide +kernel

end TetrakisHexahedron
