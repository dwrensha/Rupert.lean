module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace DisdyakisDodecahedron

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 26 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  corners (7 * t) ++ᵥ planes (3 + 6 * t) (3 + 6 * t) ++ᵥ axes (6 + 9 * t)

noncomputable def vertices (i : Fin 26) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨8, 3, -3, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨8, 1, 1, 0⟩ (by decide +kernel))
    [(15, 2, 24), (21, 2, 12), (21, 24, 5), (25, 2, 20),
     (21, 15, 25), (20, 12, 24)]
  decide +kernel

end DisdyakisDodecahedron
