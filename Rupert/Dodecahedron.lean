module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow

@[expose] public section

namespace Dodecahedron

open scoped goldenRatio
open GoldenShadow RationalShadow

/-- The eight cube corners and three coordinate-plane rectangles. At `t = φ`, `r = φ⁻¹`. -/
def vertices {R : Type} [Ring R] (t : R) : Fin 20 → Fin 3 → R :=
  let r := t - 1
  ![![ 1,  1,  1],
    ![ 1, -1,  1],
    ![-1, -1,  1],
    ![-1,  1,  1],
    ![ 1,  1, -1],
    ![ 1, -1, -1],
    ![-1, -1, -1],
    ![-1,  1, -1],
    ![ 0,  r,  t],
    ![ 0,  r, -t],
    ![ 0, -r,  t],
    ![ 0, -r, -t],
    ![ r,  t,  0],
    ![ r, -t,  0],
    ![-r,  t,  0],
    ![-r, -t,  0],
    ![ t,  0,  r],
    ![ t,  0, -r],
    ![-t,  0,  r],
    ![-t,  0, -r]]

noncomputable def dodecahedron (i : Fin 20) : ℝ³ := WithLp.toLp 2 (vertices φ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range dodecahedron)

private lemma vertices_eval :
    dodecahedron = fun i ↦ mapPoint eval (vertices QuadraticAlgebra.omega i) := by
  funext i
  ext j
  fin_cases i, j <;> simp [dodecahedron, vertices, mapPoint]

/- The two projections are (x, (63y + 16z)/65) and ((35x - 12z)/37, y).
   Three pairs of opposite triangles in the outer decagon cover all inner vertices. -/
theorem rupert : IsRupert solid := by
  rw [solid, vertices_eval]
  apply rupert_of_triangles_map eval eval_pos (vertices QuadraticAlgebra.omega) 0
    (rotation_mem_SO3 ⟨8, -1, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨6, 0, -1, 0⟩ (by decide +kernel))
    [(12, 13, 17), (14, 18, 15),
     (4, 12, 15), (2, 15, 12),
     (3, 17, 14), (5, 18, 13)]
  decide +kernel

end Dodecahedron
