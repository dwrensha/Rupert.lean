module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Rupert.Equivalences.AffineCoordinates

/-!
# Orientation-preserving isometries suffice

`IsRupertPair` lets the two bodies be moved by any affine isometries, including the ones
that reverse orientation. A rigid motion of a physical body preserves orientation, so
`IsRupertPairOriented` asks in addition that the linear part of each isometry has positive
determinant. The main result `rupert_pair_oriented_iff_rupert_pair` says that the two
properties agree, in every dimension.

The reason is that the reflection in the hyperplane `Q` reverses orientation and does not
move the orthogonal projection to `Q`. An isometry that reverses orientation, followed by
that reflection, preserves orientation and casts the same shadow
(`exists_det_pos_orthogonalProjection_eq`).
-/

@[expose] public section

open EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [FiniteDimensional ℝ V]

/-- Variant of `IsRupertPair` in which both isometries preserve orientation: the linear
part of each has positive determinant. -/
def IsRupertPairOriented (inner outer : Set P) : Prop :=
  ∃ (inner_isometry outer_isometry : AffineIsometry ℝ P P)
      (Q : AffineSubspace ℝ P) (_ : Nonempty Q) (_ : IsCoatom Q),
    0 < LinearMap.det inner_isometry.linear ∧ 0 < LinearMap.det outer_isometry.linear ∧
    let proj := EuclideanGeometry.orthogonalProjection Q
    let inner_shadow := (proj ∘ inner_isometry) '' inner
    let outer_shadow : Set Q := (proj ∘ outer_isometry) '' outer
    closure inner_shadow ⊆ interior outer_shadow

/-- Variant of `IsRupert` in which both isometries preserve orientation. -/
def IsRupertOriented (S : Set P) : Prop :=
  IsRupertPairOriented S S

/-- The orthogonal complement of the direction of a nonempty hyperplane is a line. -/
theorem AffineSubspace.finrank_direction_orthogonal_of_isCoatom {H : AffineSubspace ℝ P}
    [Nonempty H] (hH : IsCoatom H) : finrank ℝ H.directionᗮ = 1 := by
  obtain ⟨x, hx, hc⟩ :=
    Submodule.isCoatom_iff_exists_notMem_isCompl_span_singleton.1 (isCoatom_direction hH)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have h1 := Submodule.finrank_add_eq_of_isCompl hc
  have h2 := H.direction.finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx0] at h1
  omega

/-- Reflecting a point in a subspace does not move its orthogonal projection to it. -/
theorem orthogonalProjection_reflection_eq (s : AffineSubspace ℝ P) [Nonempty s] (p : P) :
    orthogonalProjection s (reflection s p) = orthogonalProjection s p := by
  rw [reflection_apply']
  exact orthogonalProjection_vadd_eq_self (orthogonalProjection s p).2
    (orthogonalProjection_vsub_mem_direction_orthogonal s p)

/-- The linear part of the reflection in a nonempty hyperplane has determinant `-1`. -/
theorem det_linear_reflection_of_isCoatom {Q : AffineSubspace ℝ P} [Nonempty Q]
    (hQ : IsCoatom Q) : LinearMap.det (reflection Q).toAffineIsometry.linear = -1 := by
  have h : (reflection Q).toAffineIsometry.linear = Q.direction.reflection.toLinearMap := by
    ext v
    rfl
  rw [h, Submodule.det_reflection, AffineSubspace.finrank_direction_orthogonal_of_isCoatom hQ,
    pow_one]

/-- An affine isometry casts the same shadow on a hyperplane as some affine isometry that
preserves orientation. -/
theorem exists_det_pos_orthogonalProjection_eq {Q : AffineSubspace ℝ P} [Nonempty Q]
    (hQ : IsCoatom Q) (g : P →ᵃⁱ[ℝ] P) :
    ∃ g' : P →ᵃⁱ[ℝ] P, 0 < LinearMap.det g'.linear ∧
      ∀ x, orthogonalProjection Q (g' x) = orthogonalProjection Q (g x) := by
  by_cases hg : 0 < LinearMap.det g.linear
  · exact ⟨g, hg, fun _ => rfl⟩
  · have hne : LinearMap.det g.linear ≠ 0 := by
      have h := (g.linearIsometry.toLinearIsometryEquiv rfl).toLinearEquiv.isUnit_det'
      rw [g.linear_eq_linearIsometry]
      exact h.ne_zero
    have hneg : LinearMap.det g.linear < 0 := lt_of_le_of_ne (not_lt.1 hg) hne
    refine ⟨(reflection Q).toAffineIsometry.comp g, ?_, fun x => ?_⟩
    · have h : ((reflection Q).toAffineIsometry.comp g).linear =
          (reflection Q).toAffineIsometry.linear ∘ₗ g.linear := rfl
      rw [h, LinearMap.det_comp, det_linear_reflection_of_isCoatom hQ]
      linarith
    · exact orthogonalProjection_reflection_eq Q (g x)

/-- Requiring both isometries to preserve orientation does not change the Rupert property
of a pair. -/
theorem rupert_pair_oriented_iff_rupert_pair (X Y : Set P) :
    IsRupertPairOriented X Y ↔ IsRupertPair X Y := by
  constructor
  · rintro ⟨gi, go, Q, hne, hQ, -, -, h⟩
    exact ⟨gi, go, Q, hne, hQ, h⟩
  · rintro ⟨gi, go, Q, hne, hQ, h⟩
    obtain ⟨gi', hi, hi'⟩ := exists_det_pos_orthogonalProjection_eq hQ gi
    obtain ⟨go', ho, ho'⟩ := exists_det_pos_orthogonalProjection_eq hQ go
    refine ⟨gi', go', Q, hne, hQ, hi, ho, ?_⟩
    have ei : orthogonalProjection Q ∘ gi' = orthogonalProjection Q ∘ gi := funext hi'
    have eo : orthogonalProjection Q ∘ go' = orthogonalProjection Q ∘ go := funext ho'
    simpa only [ei, eo] using h

/-- Requiring both isometries to preserve orientation does not change the Rupert
property. -/
theorem rupert_oriented_iff_rupert (S : Set P) : IsRupertOriented S ↔ IsRupert S :=
  rupert_pair_oriented_iff_rupert_pair S S
