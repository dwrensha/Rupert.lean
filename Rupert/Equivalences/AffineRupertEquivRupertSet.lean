module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Rupert.Affine
public import Rupert.Equivalences.Util

/-!
# The affine and the coordinate Rupert properties agree in `ℝ³`

`IsAffineRupertPair` speaks of affine isometries of a Euclidean affine space and of the
orthogonal projection to a hyperplane. `IsRupertPair` speaks of rotation matrices and of
dropping the third coordinate. The main result `affine_rupert_iff_rupert_set` says that for
subsets of `ℝ³` the two agree.

Both directions go through `exists_shadow_chart`: for a hyperplane `Q` there are an isometry
`ψ` of the space with `ℝ³` and a homeomorphism `φ` of `Q` with `ℝ²` that turn the orthogonal
projection to `Q` into `proj_xy`. The frame behind `ψ` has its first two vectors in the
direction of `Q`.

* From affine to coordinates, `ψ` turns each affine isometry into an isometry of `ℝ³`, which
  is a linear isometry followed by a translation. A linear isometry casts the same shadow as
  some rotation, because reflecting in the `xy`-plane does not change the shadow
  (`exists_SO3_proj_xy_eq`).
* From coordinates to affine, any hyperplane `Q` will do, and `ψ.symm` carries the rotations
  and the offset back.
-/

@[expose] public section

open EuclideanGeometry Module
open scoped RealInnerProductSpace Matrix

/-! ### Hyperplanes -/

section Hyperplane

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The direction of a nonempty hyperplane is a linear hyperplane. -/
theorem AffineSubspace.isCoatom_direction {H : AffineSubspace ℝ P} [hne : Nonempty H]
    (hH : IsCoatom H) : IsCoatom H.direction := by
  obtain ⟨⟨p, hp⟩⟩ := hne
  refine ⟨fun h => hH.1 ((direction_eq_top_iff_of_nonempty ⟨p, hp⟩).1 h), fun D hD => ?_⟩
  have hle : H ≤ mk' p D := fun q hq => mem_mk'.2 (hD.le (vsub_mem_direction hq hp))
  have hne : H ≠ mk' p D := fun h => hD.ne ((congrArg direction h).trans (direction_mk' p D))
  rw [← direction_mk' p D, hH.2 _ (lt_of_le_of_ne hle hne), direction_top]

/-- A linear hyperplane is a hyperplane when seen as an affine subspace. -/
theorem Submodule.isCoatom_toAffineSubspace {S : Submodule ℝ V} (hS : IsCoatom S) :
    IsCoatom S.toAffineSubspace := by
  refine ⟨fun h => hS.1 ?_, fun H hH => ?_⟩
  · rw [← S.toAffineSubspace_direction, h, AffineSubspace.direction_top]
  · have h0 : (0 : V) ∈ H := hH.le (show (0 : V) ∈ S.toAffineSubspace from S.zero_mem)
    have hle : S ≤ H.direction := by
      simpa using AffineSubspace.direction_le hH.le
    have hne : S ≠ H.direction := fun h =>
      hH.ne (AffineSubspace.ext_of_direction_eq (by rw [S.toAffineSubspace_direction, ← h])
        ⟨0, S.zero_mem, h0⟩)
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0⟩).1
      (hS.2 _ (lt_of_le_of_ne hle hne))

variable [FiniteDimensional ℝ V]

/-- The direction of a nonempty hyperplane of a three-dimensional space is a plane. -/
theorem AffineSubspace.finrank_direction_of_isCoatom (h3 : finrank ℝ V = 3)
    {H : AffineSubspace ℝ P} [Nonempty H] (hH : IsCoatom H) : finrank ℝ H.direction = 2 := by
  obtain ⟨x, hx, hc⟩ :=
    Submodule.isCoatom_iff_exists_notMem_isCompl_span_singleton.1 (isCoatom_direction hH)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have := Submodule.finrank_add_eq_of_isCompl hc
  rw [finrank_span_singleton hx0, h3] at this
  omega

/--
Coordinates adapted to a hyperplane `H` of a three-dimensional Euclidean affine space: an
isometry `ψ` of the space with `ℝ³` and a homeomorphism `φ` of `H` with `ℝ²` that turn the
orthogonal projection to `H` into `proj_xy`.
-/
theorem exists_shadow_chart (h3 : finrank ℝ V = 3) (H : AffineSubspace ℝ P) [Nonempty H]
    (hH : IsCoatom H) :
    ∃ (ψ : P ≃ᵃⁱ[ℝ] ℝ³) (φ : H ≃ₜ ℝ²), ∀ x, φ (orthogonalProjection H x) = proj_xy (ψ x) := by
  have p₀ : H := Classical.arbitrary H
  have hD : finrank ℝ H.direction = 2 := AffineSubspace.finrank_direction_of_isCoatom h3 hH
  -- An orthonormal basis of the direction of `H`, extended to an orthonormal basis of `V`.
  let b : OrthonormalBasis (Fin 2) ℝ H.direction :=
    (stdOrthonormalBasis ℝ H.direction).reindex (finCongr hD)
  let v : Fin 3 → V := fun i => if h : i.val < 2 then (b ⟨i, h⟩ : V) else 0
  have hv : Orthonormal ℝ (Set.domRestrict {i : Fin 3 | i.val < 2} v) := by
    have h := (b.orthonormal.comp_linearIsometry H.direction.subtypeₗᵢ).comp
      (fun i : {i : Fin 3 | i.val < 2} => (⟨i.1, i.2⟩ : Fin 2))
      (fun i j h => by simpa [Subtype.ext_iff, Fin.ext_iff] using h)
    convert h using 1
    ext ⟨i, hi⟩
    exact dite_eq_left hi
  obtain ⟨u, hu⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [h3])
  have hub : ∀ i : Fin 2, u i.castSucc = (b i : V) := fun i => by
    rw [hu _ (show (i.castSucc : Fin 3).val < 2 from i.isLt)]
    exact dite_eq_left i.isLt
  let ψ : P ≃ᵃⁱ[ℝ] ℝ³ :=
    (AffineIsometryEquiv.vaddConst ℝ (p₀ : P)).symm.trans u.repr.toAffineIsometryEquiv
  let φ : H ≃ᵃⁱ[ℝ] ℝ² :=
    (AffineIsometryEquiv.vaddConst ℝ p₀).symm.trans b.repr.toAffineIsometryEquiv
  refine ⟨ψ, φ.toHomeomorph, fun x => ?_⟩
  -- The difference `x -ᵥ orthogonalProjection H x` is orthogonal to the first two basis vectors.
  have key : ∀ i : Fin 2, φ (orthogonalProjection H x) i = ψ x i.castSucc := by
    intro i
    have h1 : φ (orthogonalProjection H x) i =
        ⟪(b i : V), (orthogonalProjection H x : P) -ᵥ (p₀ : P)⟫ := by
      simp [φ, OrthonormalBasis.repr_apply_apply]
    have h2 : ψ x i.castSucc = ⟪(b i : V), x -ᵥ (p₀ : P)⟫ := by
      simp [ψ, OrthonormalBasis.repr_apply_apply, hub]
    rw [h1, h2, ← vsub_add_vsub_cancel x (orthogonalProjection H x : P) p₀, inner_add_right,
      Submodule.inner_right_of_mem_orthogonal (b i).2
        (vsub_orthogonalProjection_mem_direction_orthogonal H x), zero_add]
  ext i
  fin_cases i
  · simpa [proj_xy] using key 0
  · simpa [proj_xy] using key 1

end Hyperplane

/-- `ℝ³` has a hyperplane. -/
theorem exists_hyperplane : ∃ (Q : AffineSubspace ℝ ℝ³) (_ : Nonempty Q), IsCoatom Q := by
  let n : ℝ³ := EuclideanSpace.single 2 1
  have hn : n ∉ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [n]
  have hS : IsCoatom (ℝ ∙ n)ᗮ :=
    Submodule.isCoatom_iff_exists_notMem_isCompl_span_singleton.2
      ⟨n, hn, (Submodule.isCompl_orthogonal (K := ℝ ∙ n)).symm⟩
  exact ⟨(ℝ ∙ n)ᗮ.toAffineSubspace, ⟨⟨0, (ℝ ∙ n)ᗮ.zero_mem⟩⟩,
    Submodule.isCoatom_toAffineSubspace hS⟩

/-! ### Isometries of `ℝ³` and rotation matrices -/

theorem proj_xy_add (x y : ℝ³) : proj_xy (x + y) = proj_xy x + proj_xy y :=
  proj_xy_linear.map_add x y

/-- The reflection in the `xy`-plane. -/
def flipZ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- A linear isometry of `ℝ³` casts the same shadow on the `xy`-plane as some rotation. -/
theorem exists_SO3_proj_xy_eq (L : ℝ³ →ₗᵢ[ℝ] ℝ³) :
    ∃ R ∈ SO3, ∀ x, proj_xy (R.toEuclideanLin x) = proj_xy (L x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let f : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := L.toLinearIsometryEquiv rfl
  let M : Matrix (Fin 3) (Fin 3) ℝ := f.toMatrix b.toBasis b.toBasis
  have hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := f.toMatrix_mem_unitaryGroup b b
  have hML : ∀ x, M.toEuclideanLin x = L x := fun x => by
    simp [M, b, f, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hdet : M.det = 1 ∨ M.det = -1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hM)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.1 h
  rcases hdet with hdet | hdet
  · exact ⟨M, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hM, hdet⟩, fun x => by rw [hML]⟩
  · have hF : flipZ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flipZ, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨flipZ * M, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨mul_mem hF hM, ?_⟩, fun x => ?_⟩
    · simp [flipZ, Matrix.det_mul, hdet, Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [← hML]
      ext i
      fin_cases i <;>
      · simp only [proj_xy, Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec, flipZ,
          Matrix.mulVec_diagonal]
        simp

/-- An affine isometry of `ℝ³` casts the same shadow as a rotation followed by a translation. -/
theorem exists_SO3_offset_proj_xy_eq (F : ℝ³ →ᵃⁱ[ℝ] ℝ³) :
    ∃ R ∈ SO3, ∃ t : ℝ², ∀ x, proj_xy (F x) = t + proj_xy (R.toEuclideanLin x) := by
  obtain ⟨R, hR, h⟩ := exists_SO3_proj_xy_eq F.linearIsometry
  refine ⟨R, hR, proj_xy (F 0), fun x => ?_⟩
  have hF : F x = F.linearIsometry x + F 0 := by
    simpa using F.map_vadd 0 x
  rw [h, hF, proj_xy_add, add_comm]

/-- A rotation followed by a translation is an affine isometry of `ℝ³`. -/
theorem exists_affineIsometry_of_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (c : ℝ³) :
    ∃ F : ℝ³ →ᵃⁱ[ℝ] ℝ³, ∀ x, F x = c + R.toEuclideanLin x := by
  have hU : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) R ∈ unitary (ℝ³ →L[ℝ] ℝ³) :=
    Unitary.map_mem _ (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  let L : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := Unitary.linearIsometryEquiv ⟨_, hU⟩
  exact ⟨(AffineIsometryEquiv.constVAdd ℝ ℝ³ c).toAffineIsometry.comp
    L.toLinearIsometry.toAffineIsometry, fun x => rfl⟩

/-! ### The equivalence -/

theorem affine_rupert_pair_imp_rupert_pair (X Y : Set ℝ³) (h : IsAffineRupertPair X Y) :
    IsRupertPair X Y := by
  obtain ⟨fi, fo, Q, _, hQ, hsub⟩ := h
  obtain ⟨ψ, φ, hφ⟩ := exists_shadow_chart (by simp) Q hQ
  -- In the chart, the shadow of a copy of `S` is the shadow of `S` under a rotation, translated.
  have shadow : ∀ (F : ℝ³ →ᵃⁱ[ℝ] ℝ³) (S : Set ℝ³), ∃ R ∈ SO3, ∃ t : ℝ²,
      φ '' ((orthogonalProjection Q ∘ F) '' S) =
        (fun p => t + proj_xy (R.toEuclideanLin p)) '' S := by
    intro F S
    obtain ⟨R, hR, t, ht⟩ := exists_SO3_offset_proj_xy_eq (ψ.toAffineIsometry.comp F)
    refine ⟨R, hR, t, ?_⟩
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [Function.comp_apply, hφ, ← ht]
    rfl
  obtain ⟨Ri, hRi, tᵢ, hi⟩ := shadow fi X
  obtain ⟨Ro, hRo, tₒ, ho⟩ := shadow fo Y
  refine ⟨Ri, hRi, tᵢ - tₒ, Ro, hRo, ?_⟩
  intro inner_shadow outer_shadow
  have h1 : closure (φ '' ((orthogonalProjection Q ∘ fi) '' X)) ⊆
      interior (φ '' ((orthogonalProjection Q ∘ fo) '' Y)) := by
    rw [← φ.image_closure, ← φ.image_interior]
    exact Set.image_mono hsub
  -- Undo the translation of the outer shadow.
  let τ := Homeomorph.addLeft tₒ
  have hin : (fun p => tᵢ + proj_xy (Ri.toEuclideanLin p)) '' X = τ '' inner_shadow := by
    change _ = τ '' ((fun p => tᵢ - tₒ + proj_xy (Ri.toEuclideanLin p)) '' X)
    rw [Set.image_image]
    refine Set.image_congr fun p _ => ?_
    change tᵢ + _ = tₒ + (tᵢ - tₒ + _)
    abel
  have hout : (fun p => tₒ + proj_xy (Ro.toEuclideanLin p)) '' Y = τ '' outer_shadow := by
    change _ = τ '' ((fun p => proj_xy (Ro.toEuclideanLin p)) '' Y)
    rw [Set.image_image]
    rfl
  rw [hi, ho, hin, hout, ← τ.image_closure, ← τ.image_interior] at h1
  exact (Set.image_subset_image_iff τ.injective).1 h1

theorem rupert_pair_imp_affine_rupert_pair (X Y : Set ℝ³) (h : IsRupertPair X Y) :
    IsAffineRupertPair X Y := by
  obtain ⟨Ri, hRi, o, Ro, hRo, hsub⟩ := h
  obtain ⟨Q, hne, hQ⟩ := exists_hyperplane
  obtain ⟨ψ, φ, hφ⟩ := exists_shadow_chart (by simp) Q hQ
  obtain ⟨Fi, hFi⟩ := exists_affineIsometry_of_SO3 hRi !₂[o 0, o 1, 0]
  obtain ⟨Fo, hFo⟩ := exists_affineIsometry_of_SO3 hRo 0
  refine ⟨ψ.symm.toAffineIsometry.comp Fi, ψ.symm.toAffineIsometry.comp Fo, Q, hne, hQ, ?_⟩
  intro proj inner_shadow outer_shadow
  have hin : φ '' inner_shadow = (fun p => o + proj_xy (Ri.toEuclideanLin p)) '' X := by
    rw [Set.image_image]
    refine Set.image_congr fun p _ => ?_
    rw [Function.comp_apply, hφ]
    simp only [AffineIsometry.coe_comp, Function.comp_apply,
      AffineIsometryEquiv.coe_toAffineIsometry, AffineIsometryEquiv.apply_symm_apply, hFi,
      proj_xy_add]
    congr 1
    ext i
    fin_cases i <;> simp [proj_xy]
  have hout : φ '' outer_shadow = (fun p => proj_xy (Ro.toEuclideanLin p)) '' Y := by
    rw [Set.image_image]
    refine Set.image_congr fun p _ => ?_
    rw [Function.comp_apply, hφ]
    simp [hFo]
  rw [← Set.image_subset_image_iff φ.injective, φ.image_closure, φ.image_interior, hin, hout]
  exact hsub

theorem affine_rupert_pair_iff_rupert_pair (X Y : Set ℝ³) :
    IsAffineRupertPair X Y ↔ IsRupertPair X Y :=
  ⟨affine_rupert_pair_imp_rupert_pair X Y, rupert_pair_imp_affine_rupert_pair X Y⟩

/-- For subsets of `ℝ³`, the affine Rupert property agrees with the coordinate one. -/
theorem affine_rupert_iff_rupert_set (X : Set (EuclideanSpace ℝ (Fin 3))) :
    IsAffineRupertSet X ↔ IsRupertSet X :=
  affine_rupert_pair_iff_rupert_pair X X

end
