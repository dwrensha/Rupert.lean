module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace Rhombicuboctahedron

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 24 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  orbit 1 1 (1 + t)

noncomputable def vertices (i : Fin 24) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨4, 0, 0, 1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨5, 0, -3, -1⟩ (by decide +kernel))
    [(6, 13, 14), (9, 1, 10), (11, 13, 3), (12, 10, 4),
     (6, 11, 9), (6, 12, 14)]
  decide +kernel

end Rhombicuboctahedron
