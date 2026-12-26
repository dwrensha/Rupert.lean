module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace TruncatedIcosidodecahedron

open RationalShadow VertexOrbits GoldenShadow

def verticesK : Fin 120 → Fin 3 → K :=
  let φ : K := QuadraticAlgebra.omega
  orbit (φ - 1) (3 + φ) (φ - 1) ++ᵥ
    orbit (φ - 1) (3 * φ - 1) (1 + φ) ++ᵥ
    orbit (2 * φ - 2) (1 + 2 * φ) φ ++ᵥ
    orbit φ (2 * φ) 3 ++ᵥ
    orbit 2 (2 * φ - 1) (2 + φ)

noncomputable def vertices (i : Fin 120) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK 0
    (rotation_mem_SO3 ⟨5, 0, 0, 2⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨4, -1, 0, -1⟩ (by decide +kernel))
    [(39, 118, 28), (13, 32, 113), (39, 106, 10), (111, 109, 12),
     (87, 52, 113), (55, 31, 51), (56, 24, 52), (39, 111, 31),
     (32, 104, 24), (85, 61, 13), (82, 58, 10), (39, 87, 55),
     (39, 32, 80), (39, 48, 24)]
  decide +kernel

end TruncatedIcosidodecahedron
