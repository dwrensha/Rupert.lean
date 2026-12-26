module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedDodecahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 60 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  planes (2 + φ) (φ - 1) ++ᵥ orbit (φ - 1) (2 * φ) φ ++ᵥ orbit φ (1 + φ) 2

noncomputable def vertices (i : Fin 60) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨3, -2, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨10, 0, 6, 1⟩ (by decide +kernel))
    [(31, 38, 1), (43, 14, 55), (38, 28, 12), (38, 12, 1),
     (19, 2, 14), (35, 14, 56), (52, 17, 55), (35, 43, 19),
     (28, 36, 12), (31, 1, 17), (31, 35, 55), (56, 32, 28)]
  decide +kernel

end TruncatedDodecahedron
