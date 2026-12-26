module

public import Rupert.RationalShadow
public import Rupert.TribonacciShadow
public import Rupert.VertexOrbits

@[expose] public section

namespace PentagonalIcositetrahedron

open RationalShadow TribonacciShadow VertexOrbits

/-- Rotations of a cube are even permutations with an even number of
sign changes, or odd permutations with an odd number of sign changes. -/
def rotations (x y z : K) : Fin 24 → Fin 3 → K :=
  cyclic ![![x, y, z], ![x, -y, -z], ![-x, y, -z], ![-x, -y, z],
           ![-x, z, y], ![x, -z, y], ![x, z, -y], ![-x, -z, -y]]

/-- The snub cube's face poles scaled by t⁵. The eight triangles perpendicular
to body diagonals give the corners, the six squares give the axis points, and
the remaining triangles give the orbit of (1, 1 + 2t, t²). -/
def verticesK : Fin 38 → Fin 3 → K :=
  let t : K := ⟨0, 1, 0⟩
  corners (t ^ 2) ++ᵥ axes (t ^ 3) ++ᵥ rotations 1 (1 + 2 * t) (t ^ 2)

noncomputable def vertices (i : Fin 38) : ℝ³ := mapPoint eval (verticesK i)

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range vertices)

theorem rupert : IsRupert solid := by
  apply rupert_of_triangles_map eval eval_pos verticesK
    ![constRat (-3/206), constRat (1/206)]
    (rotation_mem_SO3 ⟨33, -8, 1, 3⟩ (by decide +kernel))
    (rotation_mem_SO3 ⟨26, -1, -1, 2⟩ (by decide +kernel))
    [(13, 8, 27), (23, 22, 25), (9, 8, 12), (13, 28, 8), (9, 22, 26),
     (9, 23, 29), (9, 29, 13), (9, 27, 25), (9, 26, 12), (9, 13, 24)]
  decide +kernel

end PentagonalIcositetrahedron
