module

public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace Cuboctahedron

open RationalShadow VertexOrbits

def verticesQ : Fin 12 → Fin 3 → ℚ :=
  planes 1 1

def vertices (i : Fin 12) : ℝ³ := realPoint (verticesQ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles verticesQ 0
    (rotation_mem_SO3 ⟨6, -3, 1, -1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨7, -3, -1, -2⟩ (by decide +kernel))
    [(7, 10, 0), (3, 10, 9), (7, 4, 0), (7, 0, 9),
     (7, 3, 10)]
  decide +kernel

end Cuboctahedron
