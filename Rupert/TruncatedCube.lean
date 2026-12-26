module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedCube

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 24 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  orbit (t - 1) 1 1

noncomputable def vertices (i : Fin 24) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨4, 0, 0, -1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨3, 0, -2, -1⟩ (by decide +kernel))
    [(6, 13, 4), (3, 1, 10), (6, 13, 3), (6, 10, 4)]
  decide +kernel

end TruncatedCube
