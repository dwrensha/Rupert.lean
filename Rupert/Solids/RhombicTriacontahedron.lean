module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace RhombicTriacontahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 32 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  corners 1 ++ᵥ planes 1 φ ++ᵥ planes φ (φ - 1)

noncomputable def vertices (i : Fin 32) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨7, 2, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨4, 0, -2, -1⟩ (by decide +kernel))
    [(6, 3, 14), (13, 1, 14), (6, 4, 17), (3, 18, 1),
     (22, 13, 21), (6, 21, 14), (6, 10, 22), (6, 1, 9)]
  decide +kernel

end RhombicTriacontahedron
