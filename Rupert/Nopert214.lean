module

public import Rupert.Basic
public import Rupert.Quaternion
public import Rupert.Equivalences.RupertEquivRupertPrime

@[expose] public section

/- Tom7's "nopert" #214 (https://tom7.org/ruperts/) is Rupert after all.

   The vertices below are the twenty published STL coordinates, read as
   exact rationals.  The polyhedron is (up to the printed precision) the
   orbit of its first four vertices under rotation by 72° about the z
   axis.  Its Rupert passage is astronomically tight: the inner shadow
   clears the outer shadow boundary by about 1.8e-8, tight enough to elude
   tom7's stochastic search.

   The witness pose was found by following a failing formal *non*-Rupert
   proof attempt (in the Noperthedron project) to the exact spot where
   its local certificate margins crossed zero. -/

namespace Nopert214

open scoped Matrix

def verticesQ : Fin 20 → Fin 3 → ℚ :=
  ![
    ![0.5542570167628148, 0.13498214234883502, 0.5670539264866502],
    ![0.839503072954794, 0.4526456900329921, 0.3005768949769993],
    ![0.7619849874129984, 0.5429603653859462, -0.04074876955046458],
    ![0.591853727475924, 0.13110932665305655, -0.7653829489805983],
    ![0.04289919136693016, 0.5688415234175154, 0.5670539264866502],
    ![-0.17107091670577093, 0.9382900786342319, 0.3005768949769993],
    ![-0.2809196830211049, 0.8924747677745009, -0.04074876955046458],
    ![0.05820048051375984, 0.6034013542664042, -0.7653829489805983],
    ![-0.5277438584081657, 0.2165812533354586, 0.5670539264866502],
    ![-0.9452307139655625, 0.1272494698697746, 0.3005768949769993],
    ![-0.9356028996288878, 0.008619375200364626, -0.04074876955046458],
    ![-0.5558838523568445, 0.2418132191412975, -0.7653829489805983],
    ![-0.36906283321718863, -0.4349869475301504, 0.5670539264866502],
    ![-0.41311379173527674, -0.8596455812043055, 0.3005768949769993],
    ![-0.2973147089225043, -0.8871477009388876, -0.04074876955046458],
    ![-0.40175559506751807, -0.45395256590805566, -0.7653829489805983],
    ![0.29965048349560947, -0.4854179715716587, 0.5670539264866502],
    ![0.6899123494518161, -0.6585396573326932, 0.3005768949769993],
    ![0.7518523041594987, -0.5569068074219243, -0.04074876955046458],
    ![0.3075852394346786, -0.5223713341527026, -0.7653829489805983]]

def inner_quatQ : Quaternion ℚ :=
  ⟨0.513409524171, -0.357274843179, -0.445838043814, -0.640307571101⟩

def inner_offsetQ : Fin 2 → ℚ := ![-0.000068618674499, 0.00004658859372]

def outer_quatQ : Quaternion ℚ :=
  ⟨0.513670889522, -0.357385492934, -0.445478171674, -0.640286674279⟩

def realPoint {n : ℕ} (p : Fin n → ℚ) : E n :=
  WithLp.toLp 2 fun i ↦ (p i : ℝ)

def realQuat (q : Quaternion ℚ) : Quaternion ℝ :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

def vertices (i : Fin 20) : ℝ³ := realPoint (verticesQ i)
def inner_quat := realQuat inner_quatQ
def outer_quat := realQuat outer_quatQ
def inner_offset : ℝ² := realPoint inner_offsetQ

noncomputable def inner_rot := matrix_of_quat inner_quat
noncomputable def outer_rot := matrix_of_quat outer_quat

lemma inner_rot_so3 : inner_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [inner_quat, realQuat, inner_quatQ, Quaternion.normSq_def]

lemma outer_rot_so3 : outer_rot ∈ SO3 := by
  apply matrix_of_quat_is_s03
  norm_num [outer_quat, realQuat, outer_quatQ, Quaternion.normSq_def]

/-- Twice the signed area of triangle `abp`, positive when `p` lies to the left of `a → b`. -/
private def area {K : Type} [Ring K] (a b p : Fin 2 → K) :=
  (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0)

private abbrev insideTriangle {K : Type} [Ring K] [LT K] (a b c p : Fin 2 → K) : Prop :=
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

private def shadow (q : Quaternion ℚ) (i : Fin 20) : Fin 2 → ℚ :=
  let p := matrix_of_quat q *ᵥ verticesQ i
  ![p 0, p 1]

private lemma real_shadow (q : Quaternion ℚ) (i : Fin 20) :
    proj_xy ((matrix_of_quat (realQuat q)).toEuclideanLin (vertices i)) =
      realPoint (shadow q i) := by
  ext k
  fin_cases k <;>
    simp [proj_xy, Matrix.toEuclideanLin, Matrix.toLpLin_apply, vertices, realPoint,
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

/- Join outer vertex 3 to successive pairs in this list. We only need each inner
   vertex to lie strictly inside one of the seven resulting triangles. -/
private def fan : Fin 8 → Fin 20 := ![7, 6, 5, 8, 12, 13, 14, 19]

private theorem inner_vertices_in_fan : ∀ i : Fin 20, ∃ j : Fin 7,
    let v := shadow outer_quatQ
    insideTriangle (v 3) (v (fan j.castSucc)) (v (fan j.succ))
      (inner_offsetQ + shadow inner_quatQ i) := by
  decide +kernel

theorem rupert : IsRupert vertices := by
  apply rupert'_imp_rupert
  refine ⟨inner_rot, inner_rot_so3, inner_offset, outer_rot, outer_rot_so3, ?_⟩
  rintro _ _ _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := inner_vertices_in_fan i
  refine mem_interior_of_insideTriangle ⟨3, rfl⟩ ⟨fan j.castSucc, rfl⟩ ⟨fan j.succ, rfl⟩ ?_
  simpa only [inner_rot, outer_rot, inner_quat, outer_quat, inner_offset,
    real_shadow, real_add, real_insideTriangle] using hj

end Nopert214
