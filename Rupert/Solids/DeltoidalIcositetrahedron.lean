module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace DeltoidalIcositetrahedron

open RationalShadow VertexOrbits SqrtTwoShadow

def verticesK : Fin 26 → Fin 3 → K :=
  let t : K := QuadraticAlgebra.omega
  corners t ++ᵥ planes (2 * t - 1) (2 * t - 1) ++ᵥ axes (4 - t)

noncomputable def vertices (i : Fin 26) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨6, 0, -2, -1⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨4, 0, 0, 1⟩ (by decide +kernel))
    [(21, 25, 12), (14, 21, 13), (14, 13, 20), (14, 20, 24),
     (21, 15, 25), (20, 12, 24), (14, 25, 13)]
  decide +kernel

end DeltoidalIcositetrahedron
