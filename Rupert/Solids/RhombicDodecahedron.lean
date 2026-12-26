module

public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace RhombicDodecahedron

open RationalShadow VertexOrbits

def verticesQ : Fin 14 → Fin 3 → ℚ :=
  corners 1 ++ᵥ axes 2

def vertices (i : Fin 14) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0
    (rotation_mem_SO3 ⟨7, 2, -3, -1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨7, 0, -2, 0⟩ (by decide +kernel))
    [(9, 13, 1), (9, 6, 4), (3, 8, 1), (9, 8, 12),
     (9, 13, 4), (9, 3, 8)]
  decide +kernel

end RhombicDodecahedron
