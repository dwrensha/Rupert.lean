module

public import Rupert.Basic
public import Rupert.Quaternion
public import Rupert.Equivalences.RupertEquivRupertPrime

@[expose] public section

/-! # Certifying Rupert passages by triangles in a rational shadow -/

namespace RationalShadow

open scoped Matrix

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

abbrev insideTriangle {K : Type} [Ring K] [LT K] (a b c p : Fin 2 → K) : Prop :=
  0 < area a b p ∧ 0 < area b c p ∧ 0 < area c a p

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

def shadow (q : Quaternion ℚ) (v : Fin 3 → ℚ) : Fin 2 → ℚ :=
  let p := matrix_of_quat q *ᵥ v
  ![p 0, p 1]

private lemma real_shadow (q : Quaternion ℚ) (v : Fin 3 → ℚ) :
    proj_xy ((matrix_of_quat (realQuat q)).toEuclideanLin (realPoint v)) =
      realPoint (shadow q v) := by
  ext k
  fin_cases k <;>
    simp [proj_xy, Matrix.toEuclideanLin, Matrix.toLpLin_apply, realPoint,
      shadow, realQuat, matrix_of_quat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma real_add (x y : Fin 2 → ℚ) :
    realPoint x + realPoint y = realPoint (x + y) := by
  ext i
  simp [realPoint]

private lemma real_insideTriangle (a b c p : Fin 2 → ℚ) :
    insideTriangle (realPoint a) (realPoint b) (realPoint c) (realPoint p) ↔
      insideTriangle a b c p := by
  simp only [insideTriangle, area, realPoint, PiLp.toLp_apply]
  norm_cast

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
    IsRupert (fun i ↦ realPoint (v i)) := by
  apply rupert'_imp_rupert
  refine ⟨_, hi, realPoint offset, _, ho, ?_⟩
  rintro _ _ _ ⟨i, rfl⟩
  obtain ⟨⟨a, b, c⟩, _, ht⟩ := h i
  refine mem_interior_of_insideTriangle ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ?_
  simpa only [real_shadow, real_add, real_insideTriangle] using ht

end RationalShadow
