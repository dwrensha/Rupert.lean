module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedCuboctahedron

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 48 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  orbit 1 (1 + t) (1 + 2 * t) ++ᵥ orbit 1 (1 + 2 * t) (1 + t)

noncomputable def vertices (i : Fin 48) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 1 (by decide +kernel))
    (rotation_mem_SO3 ⟨7, 1, -3, -2⟩ (by decide +kernel))
    [(6, 18, 10), (13, 1, 21), (26, 37, 22), (29, 34, 17),
     (45, 6, 30), (45, 1, 25), (45, 22, 18), (45, 17, 21)]
  decide +kernel

end TruncatedCuboctahedron
