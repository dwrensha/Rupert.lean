module

public import Rupert.Equivalences.CoordinatesVertices
public import Rupert.Equivalences.Vertices
public import Rupert.Quaternion

@[expose] public section

/-! # Certifying Rupert passages by triangles

Rotations come from rational quaternions. Vertex coordinates can lie in any
ℚ-algebra with a map to ℝ and a sufficient test for strict positivity.
-/

namespace RationalShadow

open scoped Matrix

/-- For a rational coefficient, use the endpoint that minimizes its contribution. -/
def lowerBound (q lo hi : ℚ) := q * (if 0 ≤ q then lo else hi)

lemma lowerBound_le (q lo hi : ℚ) {t : ℝ} (hl : (lo : ℝ) ≤ t) (hh : t ≤ (hi : ℝ)) :
    (lowerBound q lo hi : ℝ) ≤ q * t := by
  unfold lowerBound
  push_cast
  split
  · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast ‹0 ≤ q›)
  · exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast le_of_not_ge ‹¬ 0 ≤ q›)

def realPoint {n : ℕ} (p : Fin n → ℚ) : E n :=
  WithLp.toLp 2 fun i ↦ (p i : ℝ)

def realQuat (q : Quaternion ℚ) : Quaternion ℝ :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

/-- Check the nonzero quaternion condition before casting to the reals. -/
lemma rotation_mem_SO3 (q : Quaternion ℚ) (h : q.normSq ≠ 0) :
    matrix_of_quat (realQuat q) ∈ SO3 := by
  apply matrix_of_quat_is_s03
  simp only [Quaternion.normSq_def', realQuat] at h ⊢
  exact_mod_cast h

/-- Twice the signed area of triangle `abp`, positive when `p` lies to the left of `a → b`. -/
def area {K : Type} [Ring K] (a b p : Fin 2 → K) :=
  (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0)

abbrev triangleTest {K : Type} [Ring K] (pos : K → Prop) (a b c p : Fin 2 → K) : Prop :=
  pos (area a b p) ∧ pos (area b c p) ∧ pos (area c a p)

abbrev insideTriangle {K : Type} [Ring K] [LT K] := triangleTest (K := K) (0 < ·)

/-- The strict edge inequalities persist in a neighborhood of `p`. Throughout that
neighborhood the three opposite areas give positive barycentric weights. -/
private lemma mem_interior_of_insideTriangle {s : Set ℝ²} {a b c p : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (h : insideTriangle a b c p) :
    p ∈ interior (convexHull ℝ s) := by
  obtain ⟨hab, hbc, hca⟩ := h
  have hopen (x y : ℝ²) : IsOpen {z : ℝ² | 0 < area x y z} := by
    apply isOpen_lt continuous_const
    unfold area
    fun_prop
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hopen a b).mem_nhds hab, (hopen b c).mem_nhds hbc,
    (hopen c a).mem_nhds hca] with z hzab hzbc hzca
  let w := ![area b c z, area c a z, area a b z]
  have hsum : 0 < ∑ i, w i := by
    rw [Fin.sum_univ_three]
    exact add_pos (add_pos hzbc hzca) hzab
  have hz : Finset.univ.centerMass w ![a, b, c] = z := by
    rw [Finset.centerMass, inv_smul_eq_iff₀ hsum.ne', Fin.sum_univ_three, Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [w, area] <;> ring
  refine hz ▸ Finset.univ.centerMass_mem_convexHull ?_ hsum ?_
  · intro i _
    fin_cases i
    · exact le_of_lt hzbc
    · exact le_of_lt hzca
    · exact le_of_lt hzab
  · intro i _
    fin_cases i <;> simp [ha, hb, hc]

section
variable {K : Type} [CommRing K] [Algebra ℚ K]

def shadow (q : Quaternion ℚ) (v : Fin 3 → K) : Fin 2 → K :=
  let p := (matrix_of_quat q).map (algebraMap ℚ K) *ᵥ v
  ![p 0, p 1]

def mapPoint (f : K →ₐ[ℚ] ℝ) {n : ℕ} (v : Fin n → K) : E n :=
  WithLp.toLp 2 (f ∘ v)

private lemma map_shadow (f : K →ₐ[ℚ] ℝ) (q : Quaternion ℚ) (v : Fin 3 → K) :
    proj_xy ((matrix_of_quat (realQuat q)).toEuclideanLin (mapPoint f v)) =
      mapPoint f (shadow q v) := by
  ext k
  fin_cases k <;>
    simp [proj_xy, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mapPoint,
      shadow, realQuat, matrix_of_quat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma map_add (f : K →ₐ[ℚ] ℝ) (x y : Fin 2 → K) :
    mapPoint f x + mapPoint f y = mapPoint f (x + y) := by
  ext i
  simp [mapPoint]

private lemma map_insideTriangle (f : K →ₐ[ℚ] ℝ) {pos : K → Prop}
    (hpos : ∀ x, pos x → 0 < f x) {a b c p : Fin 2 → K}
    (h : triangleTest pos a b c p) :
    insideTriangle (mapPoint f a) (mapPoint f b) (mapPoint f c) (mapPoint f p) := by
  simpa [insideTriangle, triangleTest, area, mapPoint] using
    And.intro (hpos _ h.1) (And.intro (hpos _ h.2.1) (hpos _ h.2.2))

/-- A triangle certificate only needs a sufficient positivity test in the coordinate ring. -/
theorem rupert_of_triangles_map {ι : Type} [Fintype ι] (f : K →ₐ[ℚ] ℝ)
    {pos : K → Prop} (hpos : ∀ x, pos x → 0 < f x) (v : ι → Fin 3 → K)
    {inner outer : Quaternion ℚ} (offset : Fin 2 → K)
    (hi : matrix_of_quat (realQuat inner) ∈ SO3)
    (ho : matrix_of_quat (realQuat outer) ∈ SO3)
    (triangles : List (ι × ι × ι))
    (h : ∀ i, ∃ t ∈ triangles,
      let (a, b, c) := t
      let p := fun j ↦ shadow outer (v j)
      triangleTest pos (p a) (p b) (p c) (offset + shadow inner (v i))) :
    IsRupert (convexHull ℝ (Set.range fun i ↦ mapPoint f (v i))) := by
  apply (rupert_iff_rupert_vertices _).mpr
  apply rupert'_imp_rupert
  refine ⟨_, hi, mapPoint f offset, _, ho, ?_⟩
  rintro _ _ _ ⟨i, rfl⟩
  obtain ⟨⟨a, b, c⟩, _, ht⟩ := h i
  refine mem_interior_of_insideTriangle ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ?_
  simp only [map_shadow, map_add]
  exact map_insideTriangle f hpos ht

end

/-- It suffices to cover the inner vertices by open triangles with outer vertices.
The triangles can overlap and need not cover the entire outer shadow. -/
theorem rupert_of_triangles {ι : Type} [Fintype ι] (v : ι → Fin 3 → ℚ)
    {inner outer : Quaternion ℚ} (offset : Fin 2 → ℚ)
    (hi : matrix_of_quat (realQuat inner) ∈ SO3)
    (ho : matrix_of_quat (realQuat outer) ∈ SO3)
    (triangles : List (ι × ι × ι))
    (h : ∀ i, ∃ t ∈ triangles,
      let (a, b, c) := t
      let p := fun j ↦ shadow outer (v j)
      insideTriangle (p a) (p b) (p c) (offset + shadow inner (v i))) :
    IsRupert (convexHull ℝ (Set.range fun i ↦ realPoint (v i))) := by
  exact rupert_of_triangles_map (Algebra.ofId ℚ ℝ) (pos := (0 < ·))
    (fun _ hx ↦ Rat.cast_pos.mpr hx) v offset hi ho triangles h

end RationalShadow
