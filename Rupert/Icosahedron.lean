module

public import Rupert.QuadraticShadow
public import Rupert.RationalShadow

@[expose] public section

namespace Icosahedron

open scoped goldenRatio
open GoldenShadow RationalShadow

def vertices {R : Type} [Ring R] (t : R) : Fin 12 → Fin 3 → R := ![
  ![ 1,  t,  0],
  ![ 1, -t,  0],
  ![-1,  t,  0],
  ![-1, -t,  0],
  ![ t,  0,  1],
  ![ t,  0, -1],
  ![-t,  0,  1],
  ![-t,  0, -1],
  ![ 0,  1,  t],
  ![ 0,  1, -t],
  ![ 0, -1,  t],
  ![ 0, -1, -t]]

noncomputable def icosahedron (i : Fin 12) : ℝ³ := WithLp.toLp 2 (vertices φ i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range icosahedron)

private lemma vertices_eval :
    icosahedron = fun i ↦ mapPoint eval (vertices QuadraticAlgebra.omega i) := by
  funext i
  ext j
  fin_cases i, j <;> simp [icosahedron, vertices, mapPoint]

/- Tilt the inner copy about the x-axis and the outer copy about the y-axis.
   The two shadows have coordinates (x, (12y + 5z)/13) and ((35x - 12z)/37, y).
   The outer hexagon splits into two side triangles and a central rectangle. -/
theorem rupert : IsRupert solid := by
  rw [solid, vertices_eval]
  apply rupert_of_triangles_map eval eval_pos (vertices QuadraticAlgebra.omega) 0
    (rotation_mem_SO3 ⟨5, -1, 0, 0⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨6, 0, -1, 0⟩ (by decide +kernel))
    [(0, 1, 5), (2, 6, 3), (0, 2, 3), (0, 3, 1)]
  decide +kernel

end Icosahedron
