module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Rupert.Basic

@[expose] public section

open scoped Matrix

notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Projects a vector from 3-space to 2-space by dropping the third coordinate. -/
def proj_xy {k : Type} (v : EuclideanSpace k (Fin 3)) : EuclideanSpace k (Fin 2) :=
  !₂[v 0, v 1]

/-- The xy projection as a linear map. -/
noncomputable def proj_xy_linear : ℝ³ →ₗ[ℝ] ℝ² where
  toFun := proj_xy
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

/-- The xy projection as a continuous linear map. -/
noncomputable def proj_xyL : ℝ³ →L[ℝ] ℝ² :=
  proj_xy_linear.toContinuousLinearMap

/-- Coordinate formulation of `IsRupertPair` in three dimensions, using rotations,
a planar offset, and projection onto the xy-plane. -/
def IsRupertPair3D (inner outer : Set ℝ³) : Prop :=
  ∃ inner_rot ∈ SO3, ∃ inner_offset : ℝ², ∃ outer_rot ∈ SO3,
    let inner_shadow := { inner_offset + proj_xy (inner_rot.toEuclideanLin p) | p ∈ inner }
    let outer_shadow := { proj_xy (outer_rot.toEuclideanLin p) | p ∈ outer }
    closure inner_shadow ⊆ interior outer_shadow

/-- Coordinate formulation of `IsRupert` for a subset of `ℝ³`. -/
def IsRupert3D (S : Set ℝ³) : Prop := IsRupertPair3D S S
