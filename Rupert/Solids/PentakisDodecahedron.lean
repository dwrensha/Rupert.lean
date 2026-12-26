module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace PentakisDodecahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 32 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  corners (4 * φ - 1) ++ᵥ planes (3 * φ) (3 + 3 * φ) ++ᵥ planes (4 + 3 * φ) (5 - φ)

noncomputable def vertices (i : Fin 32) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨9, 7, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨11, 0, -10, 0⟩ (by decide +kernel))
    [(29, 23, 9), (29, 9, 20), (29, 10, 8), (11, 30, 9),
     (10, 22, 9), (9, 21, 20), (23, 11, 9), (29, 20, 8),
     (29, 22, 23)]
  decide +kernel

end PentakisDodecahedron
