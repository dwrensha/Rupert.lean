module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TriakisIcosahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 32 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  corners (2 + φ) ++ᵥ
    planes (3 * φ - 1) (3 + 2 * φ) ++ᵥ
    planes (1 + 3 * φ) (2 * φ - 1)

noncomputable def vertices (i : Fin 32) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨12, 3, -4, 4⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨11, 2, 3, -2⟩ (by decide +kernel))
    [(19, 15, 16), (19, 16, 12), (22, 13, 2), (21, 14, 5),
     (19, 15, 14), (19, 13, 16)]
  decide +kernel

end TriakisIcosahedron
