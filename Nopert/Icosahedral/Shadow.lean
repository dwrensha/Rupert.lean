module

public import Nopert.Cayley.Soundness.Shadow
public import Nopert.Geometry.CommonCenter
public import Nopert.Icosahedral.Rotations
public import Rupert.Vertices
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! Generic shadow separation, including removal of translations.
The finite certificate only needs these facts about convex hulls. -/

namespace Icosahedral.Polyhedron
open Cayley (lin screen screen_apply)
open scoped Matrix

noncomputable def shadow {ι : Type} (V : ι → ℝ³)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : Set ℝ² :=
  screen R '' convexHull ℝ (Set.range V)

def RupPair {ι : Type} (V : ι → ℝ³) (Ro Ri : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  shadow V Ri ⊆ interior (shadow V Ro)

/-- The symmetries used to reduce a Rupert passage to the six global boxes. -/
structure Symmetries {ι : Type} (V : ι → ℝ³) : Prop where
  central : PointSym (convexHull ℝ (Set.range V))
  rotate (i : Fin 60) :
    (rot i).toEuclideanLin '' convexHull ℝ (Set.range V) = convexHull ℝ (Set.range V)

/-- It suffices to check the antipode and the rotations on the vertices. -/
theorem Symmetries.of_vertices {ι : Type} {V : ι → ℝ³}
    (neg : ∀ j, -V j ∈ Set.range V)
    (act : ∀ i j, (rot i).toEuclideanLin (V j) ∈ Set.range V) : Symmetries V where
  central := by
    apply hull_preserves_pointsym
    rintro _ ⟨j, rfl⟩
    exact neg j
  rotate i := by
    rw [LinearMap.image_convexHull]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact act i j
    · rintro _ ⟨j, rfl⟩
      refine ⟨_, act (inverseIndex i) j, ?_⟩
      rw [rot_inverse]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        rot_orthogonal, Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem vertex_mem_hull {ι : Type} (V : ι → ℝ³) (i : ι) :
    V i ∈ convexHull ℝ (Set.range V) := subset_convexHull ℝ _ ⟨i, rfl⟩

theorem shadow_pointSym {ι : Type} (V : ι → ℝ³)
    (hsym : PointSym (convexHull ℝ (Set.range V))) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    PointSym (shadow V R) :=
  continuousLinearMap_preserves_point_sym (screen R) hsym

/-- The offset of a Rupert passage of a point-symmetric polyhedron can be dropped. -/
theorem exists_rupPair {ι : Type} [Fintype ι] (V : ι → ℝ³)
    (hsym : PointSym (convexHull ℝ (Set.range V)))
    (h : IsRupertFinset (Finset.univ.image V)) :
    ∃ Ro ∈ SO3, ∃ Ri ∈ SO3, RupPair V Ro Ri := by
  obtain ⟨Ri, hRi, o, Ro, hRo, h⟩ := h
  refine ⟨Ro, hRo, Ri, hRi, ?_⟩
  have hconv : Convex ℝ (shadow V Ro) :=
    (convex_convexHull ℝ _).linear_image (screen Ro : ℝ³ →ₗ[ℝ] ℝ²)
  refine common_center (shadow_pointSym V hsym Ri)
    (interior_preserves_point_sym (shadow_pointSym V hsym Ro)) hconv.interior o ?_
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  simpa only [shadow, Set.image_image, add_comm] using! h

/-- The separation criterion. -/
theorem not_rupPair_of_sep {ι : Type} (V : ι → ℝ³) (Ro Ri : Matrix (Fin 3) (Fin 3) ℝ) (S : ι)
    (w0 w1 : ℝ) (hw : w0 ≠ 0 ∨ w1 ≠ 0)
    (h : ∀ T : ι,
      lin w0 w1 (Ro *ᵥ (V T).ofLp) ≤ lin w0 w1 (Ri *ᵥ (V S).ofLp)) :
    ¬ RupPair V Ro Ri := by
  intro hR
  set f : ℝ² →L[ℝ] ℝ := innerSL ℝ !₂[w0, w1]
  have hf (R : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³) : f (screen R x) = lin w0 w1 (R *ᵥ x.ofLp) := by
    simp [f, screen_apply, lin, inner, Fin.sum_univ_two, mul_comm]
  have hf0 : f ≠ 0 := by
    rw [Ne, ← map_zero (innerSL ℝ (E := ℝ²)), innerSL_inj]
    intro h0
    have h1 := congrArg (· 0) h0
    have h2 := congrArg (· 1) h0
    simp at h1 h2
    tauto
  set c := lin w0 w1 (Ri *ᵥ (V S).ofLp)
  have hhalf : shadow V Ro ⊆ f ⁻¹' Set.Iic c := by
    rw [shadow, Set.image_subset_iff]
    refine convexHull_min ?_ ((convex_Iic c).is_linear_preimage (f ∘L screen Ro).isLinear)
    rintro _ ⟨T, rfl⟩
    exact (hf Ro _).trans_le (h T)
  have hint : f '' interior (shadow V Ro) ⊆ Set.Iio c := by
    rw [← interior_Iic]
    exact interior_maximal (Set.image_subset_iff.2 (interior_subset.trans hhalf))
      (f.isOpenMap_of_ne_zero hf0 _ isOpen_interior)
  have hq : screen Ri (V S) ∈ shadow V Ri := ⟨_, vertex_mem_hull V S, rfl⟩
  exact lt_irrefl c ((hf Ri _).symm.trans_lt (hint ⟨_, hR hq, rfl⟩))

end Icosahedral.Polyhedron

end
