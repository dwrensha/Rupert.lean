module

public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedOctahedron

open RationalShadow VertexOrbits

def verticesQ : Fin 24 → Fin 3 → ℚ :=
  planes 1 2 ++ᵥ planes 2 1

def vertices (i : Fin 24) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0
    (rotation_mem_SO3 ⟨5, 0, -2, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨7, 1, -5, 0⟩ (by decide +kernel))
    [(21, 14, 1), (5, 3, 13), (21, 6, 12), (21, 5, 15),
     (21, 2, 0), (21, 3, 22)]
  decide +kernel

end TruncatedOctahedron
