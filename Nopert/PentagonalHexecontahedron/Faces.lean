module
public import Nopert.PentagonalHexecontahedron.Geometry

/-!
# Supporting faces of the snub dodecahedron

A pole Y specifies the plane X · Y = 1. For the three orbit representatives
we prove equality on the stated vertices algebraically and strict inequality
on every other vertex by interval arithmetic. Three independent incident
vertices determine the plane. Rotating transports these facts to all 92 poles.
-/

namespace PentagonalHexecontahedron
open IcoChiral Matrix
open Icosahedral (phi rot inverseIndex rot_inverse)
open SnubDodecahedron (seed seedI seed_has xi xi_pos)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Snub dodecahedron vertex indices incident to each representative pole. -/
@[expose] public def face : Fin 3 → Finset (Fin 60) :=
  ![{0,23,54}, {0,23,33}, {0,13,31,44,53}]

private theorem adjoint (i : Fin 60) (x y : ℝ³) :
    (rot i).toEuclideanLin x ⬝ᵥ y = x ⬝ᵥ (rot (inverseIndex i)).toEuclideanLin y := by
  rw [rot_inverse]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec_transpose]
  rw [dotProduct_comm _ (WithLp.ofLp y), dotProduct_mulVec, dotProduct_comm]

private theorem vertex_zero : SnubDodecahedron.vertex 0 = seed := by
  have h : rot 0 = 1 := Icosahedral.rot_identity
  simp [SnubDodecahedron.vertex, h]

private theorem vertex54 : SnubDodecahedron.vertex 54 = !₂[-seed 0,-seed 1,xi] := by
  ext k
  fin_cases k <;>
    norm_num [SnubDodecahedron.vertex, rot, Icosahedral.gZ, Icosahedral.groupData,
      Icosahedral.evalM, Icosahedral.Golden.valHom, Zsqrtd.toReal_apply,
      RingHom.mapMatrix_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three,
      show seed 2 = xi from rfl] <;> ring

private theorem first_face (i : Fin 60) (hi : i ∈ face 0) :
    SnubDodecahedron.vertex i ⬝ᵥ pole 0 = 1 := by
  have hz := xi_pos.ne'
  have hs : seed 2 = xi := rfl
  simp [face] at hi
  rcases hi with rfl | rfl | rfl
  · rw [vertex_zero]
    simp [pole, dotProduct, Fin.sum_univ_three, hs, hz]
    ring
  · rw [vertex23]
    have h := neighbor_has
    have hd := (((h 0).mul (seed_has 1)).sub ((h 1).mul (seed_has 0))).pos (by decide +kernel)
    simp [pole, slope, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · rw [vertex54]
    simp [pole, dotProduct, Fin.sum_univ_three, hz]
    ring

private theorem incident (j : Fin 3) (i : Fin 60) (hi : i ∈ face j) :
    SnubDodecahedron.vertex i ⬝ᵥ pole j = 1 := by
  by_cases hj : j = 0
  · subst j; exact first_face i hi
  have fixed : ∀ (k : Fin 3), k ≠ 0 → ∀ l ∈ face k, Same k (inverseIndex l) 0 := by
    decide +kernel
  have h0 : rot 0 = 1 := Icosahedral.rot_identity
  rw [SnubDodecahedron.vertex, adjoint, same_pole (fixed j hj i hi), h0]
  simp only [toLpLin_apply, one_mulVec, WithLp.toLp_ofLp]
  fin_cases j
  · contradiction
  · simp [pole, seed, dotProduct, Fin.sum_univ_three]
    linear_combination (xi-1)*(phi-1)*phi_sq
  · have hd := ((seed_has 1).add (phi_has.mul (seed_has 2))).pos (by decide +kernel)
    simp [pole, height, dotProduct, Fin.sum_univ_three]
    field_simp

private def slack (j : Fin 3) (i : Fin 60) : I :=
  let v := rotate i seedI
  let p := poleI j
  pt 1 - (v 0*p 0 + v 1*p 1 + v 2*p 2)

private theorem off_face (j : Fin 3) (i : Fin 60) (hi : i ∉ face j) :
    SnubDodecahedron.vertex i ⬝ᵥ pole j < 1 := by
  have check : ∀ j i, i ∉ face j → 0 < (slack j i).lo := by decide +kernel
  have v := rotate_has seed_has i
  have p := pole_has j
  have h := one_has.sub ((((v 0).mul (p 0)).add ((v 1).mul (p 1))).add ((v 2).mul (p 2)))
  rw [dotProduct, Fin.sum_univ_three]
  exact sub_pos.mp (h.pos (check j i hi))

/-- The three exact sets of vertices on the supporting planes. -/
public theorem face_incidence (j : Fin 3) (i : Fin 60) :
    SnubDodecahedron.vertex i ⬝ᵥ pole j = 1 ↔ i ∈ face j :=
  ⟨fun h => by_contra fun hi => (off_face j i hi).ne h, incident j i⟩

-- Order each triple so its determinant is positive.
private def triple : Fin 3 → Fin 3 → Fin 60 :=
  ![![0,54,23], ![0,23,33], ![0,13,31]]

private def rows (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k => WithLp.ofLp (SnubDodecahedron.vertex (triple j k))

private def detI (j : Fin 3) : I :=
  let v := fun k => rotate (triple j k) seedI
  v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 1 2 * v 2 1 -
    v 0 1 * v 1 0 * v 2 2 + v 0 1 * v 1 2 * v 2 0 +
    v 0 2 * v 1 0 * v 2 1 - v 0 2 * v 1 1 * v 2 0

private theorem independent (j : Fin 3) : 0 < (rows j).det := by
  have check : ∀ j, 0 < (detI j).lo := by decide +kernel
  have h (a b c : Fin 3) := (((rotate_has seed_has (triple j 0) a).mul
    (rotate_has seed_has (triple j 1) b)).mul (rotate_has seed_has (triple j 2) c))
  rw [det_fin_three]
  exact ((((((h 0 1 2).sub (h 0 2 1)).sub (h 1 0 2)).add (h 1 2 0)).add
    (h 2 0 1)).sub (h 2 1 0)).pos (check j)

/-- Every listed vertex is the pole of a supporting face. The nonzero
determinant certifies that three incident vertices determine the plane. -/
public theorem supporting_face {Y : ℝ³} (hY : Y ∈ vertices) :
    (∀ X ∈ SnubDodecahedron.vertices, X ⬝ᵥ Y ≤ 1) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      ∀ k, WithLp.toLp 2 (A k) ∈ SnubDodecahedron.vertices ∧ A k ⬝ᵥ Y = 1 := by
  obtain ⟨j,g,rfl⟩ := (mem_vertices Y).mp hY
  have turn (X : ℝ³) :
      (rot g).toEuclideanLin X ⬝ᵥ (rot g).toEuclideanLin (pole j) = X ⬝ᵥ pole j := by
    rw [adjoint, rot_inverse]
    simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec,
      Cayley.SO3_transpose_mul (Icosahedral.rot_mem_SO3 g), one_mulVec]
  constructor
  · intro X hX
    change X ∈ (SnubDodecahedron.vertices : Set ℝ³) at hX
    rw [← SnubDodecahedron.symmetry g] at hX
    obtain ⟨v, hv, rfl⟩ := hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [turn]
    by_cases hi : i ∈ face j
    · exact (incident j i hi).le
    · exact (off_face j i hi).le
  · refine ⟨rows j * (rot g)ᵀ, ?_, ?_⟩
    · have hg := (Matrix.mem_specialOrthogonalGroup_iff.mp
        (Icosahedral.rot_mem_SO3 g)).2
      rw [det_mul, det_transpose, hg, mul_one]
      exact (independent j).ne'
    · intro k
      have row : (rows j * (rot g)ᵀ) k =
          WithLp.ofLp ((rot g).toEuclideanLin (SnubDodecahedron.vertex (triple j k))) := by
        funext l
        exact dotProduct_comm _ _
      rw [row, WithLp.toLp_ofLp, turn]
      have ht : ∀ j k, triple j k ∈ face j := by decide
      refine ⟨?_, incident j _ (ht j k)⟩
      change _ ∈ (SnubDodecahedron.vertices : Set ℝ³)
      rw [← SnubDodecahedron.symmetry g]
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩

end
end PentagonalHexecontahedron
