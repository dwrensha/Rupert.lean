module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace DisdyakisTriacontahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 62 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  corners (30 * φ - 20) ++ᵥ
    axes (30 * φ) ++ᵥ
    planes (18 + 6 * φ) (6 + 24 * φ) ++ᵥ
    planes (30 + 10 * φ) (50 - 20 * φ) ++ᵥ
    orbit 15 (15 + 15 * φ) (15 * φ)

noncomputable def vertices (i : Fin 62) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨9, 5, 0, -2⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨9, 0, 0, 1⟩ (by decide +kernel))
    [(9, 19, 18), (9, 18, 20), (9, 21, 19), (19, 8, 18),
     (32, 33, 21), (32, 30, 18), (32, 13, 19), (19, 31, 12),
     (32, 12, 20)]
  decide +kernel

end DisdyakisTriacontahedron
