module

public import Mathlib.Geometry.Euclidean.Projection

@[expose] public section

/-- Two sets in a finite-dimensional Euclidean affine space admit a Rupert passage
if they can be moved by affine isometries so that, after orthogonal projection
onto a common hyperplane, the closure of the inner shadow lies in the interior
of the outer shadow. Both topological operations take place in the hyperplane.

The isometries are not required to preserve orientation, although a rigid motion
of a physical body does. This makes no difference. The reflection in the hyperplane `Q`
reverses orientation and leaves the projection onto `Q` unchanged, so every shadow
cast by an orientation-reversing isometry is also cast by an orientation-preserving
one. In particular a chiral solid and its mirror image cast the same shadows.
`rupert_pair_oriented_iff_rupert_pair` proves this in every dimension, and for `ℝ³`
`affine_rupert_pair_iff_rupert_pair` shows that this definition agrees with the one
that uses rotations in `SO3`. -/
def IsRupertPair {P : Type*} {V : Type*} [MetricSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddTorsor V P] [FiniteDimensional ℝ V]
    (inner outer : Set P) : Prop :=
  ∃ (inner_isometry outer_isometry : AffineIsometry ℝ P P)
      (Q : AffineSubspace ℝ P) (_ : Nonempty Q) (_ : IsCoatom Q),
    let proj := EuclideanGeometry.orthogonalProjection Q
    let inner_shadow := (proj ∘ inner_isometry) '' inner
    let outer_shadow : Set Q := (proj ∘ outer_isometry) '' outer
    closure inner_shadow ⊆ interior outer_shadow

/-- A set is Rupert if it admits a Rupert passage through itself. -/
def IsRupert {P : Type*} {V : Type*} [MetricSpace P] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddTorsor V P] [FiniteDimensional ℝ V]
    (S : Set P) : Prop :=
  IsRupertPair S S
