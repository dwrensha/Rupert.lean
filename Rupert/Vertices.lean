module

public import Rupert.Coordinates

@[expose] public section

/-- The original coordinate formulation of the Rupert property for indexed vertices.
`rupert_iff_rupert_vertices` identifies it with `IsRupert` of their convex hull. -/
def IsRupertVertices {ι : Type} [Fintype ι] (vertices : ι → ℝ³) : Prop :=
   ∃ inner_rotation ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rotation ∈ SO3,
   let hull := convexHull ℝ { vertices i | i }
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ hull }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

/-- Equivalent to `IsRupertVertices` by convexity. Only the projections of the
inner vertices need to lie in the interior of the outer shadow. -/
def IsRupertVertices' {ι : Type} [Fintype ι] (vertices : ι → ℝ³) : Prop :=
   ∃ inner_rotation ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rotation ∈ SO3,
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin (vertices i)) | i }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin (vertices i)) | i }
   inner_shadow ⊆ interior (convexHull ℝ outer_shadow)
