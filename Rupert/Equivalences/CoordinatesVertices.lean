module

public import Rupert.Equivalences.AffineCoordinates
public import Rupert.Equivalences.Util
public import Rupert.Vertices

@[expose] public section
open Matrix

theorem rupert_imp_rupert_set {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupertVertices v → IsRupert3D (convexHull ℝ (Set.range v)) := by
  intro ⟨ inner_rot, inner_so3, inner_offset, outer_rot, outer_so3, rupert⟩
  use inner_rot, inner_so3, inner_offset, outer_rot, outer_so3
  intro inner_shadow outer_shadow
  let tx := full_transform_affine inner_offset ⟨inner_rot, inner_so3⟩

  have inner_shadow_closed : IsClosed inner_shadow := by
    have inner_shadow_is_txed_convex_hull : tx '' (convexHull ℝ (Set.range v)) = convexHull ℝ (tx '' Set.range v) := by
      apply AffineMap.image_convexHull
    change inner_shadow = convexHull ℝ (tx '' Set.range v) at inner_shadow_is_txed_convex_hull
    rw [inner_shadow_is_txed_convex_hull, ← Set.range_comp]
    exact Set.Finite.isClosed_convexHull ℝ (Set.finite_range (tx ∘ v))

  rw [closure_eq_iff_isClosed.mpr inner_shadow_closed]
  exact rupert

theorem rupert_set_imp_rupert {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupert3D (convexHull ℝ (Set.range v)) → IsRupertVertices v := by
  intro ⟨ inner_rot, inner_so3, inner_offset, outer_rot, outer_so3, rupert⟩
  use inner_rot, inner_so3, inner_offset, outer_rot, outer_so3
  intro _ _ _ _ ha
  exact rupert (subset_closure ha)

theorem rupert_iff_rupert_set {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupertVertices v ↔ IsRupert3D (convexHull ℝ (Set.range v)) :=
  ⟨rupert_imp_rupert_set v, rupert_set_imp_rupert v⟩

/-- The affine Rupert property of a polyhedron agrees with the original
rotation-and-projection criterion for any finite list of its generators. -/
theorem rupert_iff_rupert_vertices {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupert (convexHull ℝ (Set.range v)) ↔ IsRupertVertices v :=
  (affine_rupert_iff_rupert_set _).trans (rupert_iff_rupert_set v).symm

/-- The same criterion for solids specified by a finite set of vertices. -/
theorem rupert_iff_rupert_finset (s : Finset ℝ³) :
    IsRupert (convexHull ℝ (s : Set ℝ³)) ↔ IsRupertFinset s := by
  simpa [IsRupertVertices, IsRupertFinset] using
    (rupert_iff_rupert_vertices (fun x : ↥s => (x : ℝ³)))
