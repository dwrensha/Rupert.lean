module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace Icosidodecahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 30 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  axes (2 * φ) ++ᵥ orbit 1 (1 + φ) φ

noncomputable def vertices (i : Fin 30) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨9, -3, 0, 2⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨7, 1, 4, -2⟩ (by decide +kernel))
    [(29, 26, 4), (29, 5, 26), (29, 4, 25), (26, 22, 4),
     (29, 13, 5), (29, 22, 6), (5, 8, 26), (4, 11, 25)]
  decide +kernel

end Icosidodecahedron
