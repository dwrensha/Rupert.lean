module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedIcosahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 60 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  planes 1 (3 * φ) ++ᵥ orbit 1 (2 + φ) (2 * φ) ++ᵥ orbit φ 2 (1 + 2 * φ)

noncomputable def vertices (i : Fin 60) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨9, 0, -8, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨4, 3, 0, 0⟩ (by decide +kernel))
    [(9, 38, 37), (56, 54, 11), (42, 1, 31), (9, 33, 2),
     (10, 30, 1), (2, 32, 8), (38, 55, 11), (32, 56, 8),
     (9, 57, 33), (10, 54, 30), (9, 31, 55)]
  decide +kernel

end TruncatedIcosahedron
