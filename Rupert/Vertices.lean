module

public import Rupert.Coordinates

@[expose] public section

/-- The rotation-and-projection criterion for the convex hull of a set of generators.
For finite sets the inner shadow is already closed. -/
def IsRupertHull (vertices : Set ℝ³) : Prop :=
   ∃ inner_rotation ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rotation ∈ SO3,
   let hull := convexHull ℝ vertices
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin p) | p ∈ hull }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin p) | p ∈ hull }
   inner_shadow ⊆ interior outer_shadow

/-- The original coordinate formulation of the Rupert property for indexed vertices.
`rupert_iff_rupert_vertices` identifies it with `IsRupert` of their convex hull. -/
def IsRupertVertices {ι : Type} [Fintype ι] (vertices : ι → ℝ³) : Prop :=
  IsRupertHull (Set.range vertices)

/-- The finite-set formulation from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/Rupert.lean). -/
def IsRupertFinset (vertices : Finset ℝ³) : Prop :=
  IsRupertHull (vertices : Set ℝ³)

/-- Equivalent to `IsRupertVertices` by convexity. Only the projections of the
inner vertices need to lie in the interior of the outer shadow. -/
def IsRupertVertices' {ι : Type} [Fintype ι] (vertices : ι → ℝ³) : Prop :=
   ∃ inner_rotation ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rotation ∈ SO3,
   let inner_shadow := { inner_offset + proj_xy (inner_rotation.toEuclideanLin (vertices i)) | i }
   let outer_shadow := { proj_xy (outer_rotation.toEuclideanLin (vertices i)) | i }
   inner_shadow ⊆ interior (convexHull ℝ outer_shadow)
