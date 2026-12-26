module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TriakisOctahedron

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 14 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  corners (t - 1) ++ᵥ axes 1

noncomputable def vertices (i : Fin 14) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨2, 1, -1, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨5, 0, 0, -2⟩ (by decide +kernel))
    [(9, 13, 8), (9, 8, 12)]
  decide +kernel

end TriakisOctahedron
