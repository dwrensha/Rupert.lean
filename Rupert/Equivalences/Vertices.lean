module

public import Rupert.Equivalences.Util
public import Rupert.Vertices

@[expose] public section
open Matrix

private lemma inner_shadow_eq_convexHull {ι : Type} (v : ι → ℝ³) (offset : ℝ²)
    (rot : SO3) :
    convexHull ℝ (Set.range fun i ↦ offset + proj_xy (rot.1.toEuclideanLin (v i))) =
      (fun p ↦ offset + proj_xy (rot.1.toEuclideanLin p)) '' convexHull ℝ (Set.range v) := by
  symm
  rw [Set.range_comp' (fun p ↦ offset + proj_xy (rot.1.toEuclideanLin p)) v]
  exact AffineMap.image_convexHull (full_transform_affine offset rot) (Set.range v)

private lemma outer_shadow_eq_convexHull {ι : Type} (v : ι → ℝ³) (rot : SO3) :
    convexHull ℝ (Set.range fun i ↦ proj_xy (rot.1.toEuclideanLin (v i))) =
      (fun p ↦ proj_xy (rot.1.toEuclideanLin p)) '' convexHull ℝ (Set.range v) := by
  symm
  rw [Set.range_comp' (fun p ↦ proj_xy (rot.1.toEuclideanLin p)) v]
  exact AffineMap.image_convexHull (proj_xy_rotation_is_affine rot) (Set.range v)

theorem rupert'_imp_rupert {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupertVertices' v → IsRupertVertices v := by
  rintro ⟨inner_rot, inner_so3, offset, outer_rot, outer_so3, rupert⟩
  refine ⟨inner_rot, inner_so3, offset, outer_rot, outer_so3, ?_⟩
  change Set.range _ ⊆ interior (convexHull ℝ (Set.range _)) at rupert
  change (fun p ↦ offset + proj_xy (inner_rot.toEuclideanLin p)) '' convexHull ℝ (Set.range v) ⊆
    interior ((fun p ↦ proj_xy (outer_rot.toEuclideanLin p)) '' convexHull ℝ (Set.range v))
  rw [← inner_shadow_eq_convexHull v offset ⟨inner_rot, inner_so3⟩,
    ← outer_shadow_eq_convexHull v ⟨outer_rot, outer_so3⟩]
  exact convexHull_min rupert (convex_convexHull ℝ _).interior

theorem rupert_imp_rupert' {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupertVertices v → IsRupertVertices' v := by
  rintro ⟨inner_rot, inner_so3, offset, outer_rot, outer_so3, rupert⟩
  refine ⟨inner_rot, inner_so3, offset, outer_rot, outer_so3, ?_⟩
  change (fun p ↦ offset + proj_xy (inner_rot.toEuclideanLin p)) '' convexHull ℝ (Set.range v) ⊆
    interior ((fun p ↦ proj_xy (outer_rot.toEuclideanLin p)) '' convexHull ℝ (Set.range v)) at rupert
  change Set.range _ ⊆ interior (convexHull ℝ (Set.range _))
  rw [outer_shadow_eq_convexHull v ⟨outer_rot, outer_so3⟩]
  rw [← inner_shadow_eq_convexHull v offset ⟨inner_rot, inner_so3⟩] at rupert
  exact (subset_convexHull ℝ _).trans rupert

theorem rupert_iff_rupert' {ι : Type} [Fintype ι] (v : ι → ℝ³) :
    IsRupertVertices v ↔ IsRupertVertices' v :=
  ⟨rupert_imp_rupert' v, rupert'_imp_rupert v⟩
