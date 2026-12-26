module

public import Rupert.Basic

@[expose] public section

open scoped Matrix

/-- Coordinate formulation of `IsRupertPair` in three dimensions, using rotations,
a planar offset, and projection onto the xy-plane. -/
def IsRupertPair3D (inner outer : Set ℝ³) : Prop :=
   ∃ inner_rot ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rot ∈ SO3,
   let inner_shadow := { inner_offset + proj_xy (inner_rot.toEuclideanLin p) | p ∈ inner }
   let outer_shadow := { proj_xy (outer_rot.toEuclideanLin p) | p ∈ outer }
   closure inner_shadow ⊆ interior outer_shadow

/-- Coordinate formulation of `IsRupert` for a subset of `ℝ³`. -/
def IsRupert3D (S : Set ℝ³) : Prop := IsRupertPair3D S S
