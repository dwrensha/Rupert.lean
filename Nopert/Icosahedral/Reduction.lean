module
public import Nopert.Icosahedral.ChamberOrbit
public import Nopert.Icosahedral.Moves
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section

namespace Icosahedral
open Noperthedron Real
open Cayley (outerRot cayV hp Hmat ZR RxPi)
open scoped Matrix

theorem maximal_trace_cayley (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ SO3)
    (hmax : ∀ k, Matrix.trace (Q * rot k) ≤ Matrix.trace Q) :
    ∃ r : Fin 3 → ℝ, Q = cayV r ∧ ∀ i, |r i| ≤ 1 := by
  have hx := hmax 5
  have hy := hmax 59
  have hz := hmax 54
  have hsum : Matrix.trace Q + Matrix.trace (Q * rot 5) +
      Matrix.trace (Q * rot 59) + Matrix.trace (Q * rot 54) = 0 := by
    simp [rot_x, rot_y, rot_z, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hn : 0 ≤ Matrix.trace Q := by linarith
  obtain ⟨x, y, z, _, he⟩ := Cayley.exists_cayleyMatrix_of_trace_nonneg Q hQ hn
  let r : Fin 3 → ℝ := ![x, y, z]
  refine ⟨r, he, ?_⟩
  rw [he, Matrix.trace_mul_comm, rot_x, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hx
  rw [he, Matrix.trace_mul_comm, rot_y, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hy
  rw [he, Matrix.trace_mul_comm, rot_z, Cayley.trace_diag_mul_cay,
    Cayley.trace_cayleyMatrix] at hz
  have hd := Cayley.cayleyDenom_pos x y z
  rw [div_le_div_iff_of_pos_right hd] at hx hy hz
  intro i
  rw [abs_le]
  fin_cases i <;> simp [r] <;> constructor <;> nlinarith

namespace Polyhedron.Symmetries

variable {ι : Type} {V : ι → ℝ³} (symm : Symmetries V)
include symm

/-- Use a symmetry of the outer solid and, if needed, reverse the viewing direction. -/
theorem chamber_pair {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ SO3) (hRi : Ri ∈ SO3) (h : RupPair V Ro Ri) :
    ∃ A ∈ SO3, ∃ B ∈ SO3, RupPair V A B ∧ InChamber (A 2) := by
  let n := Ro 2
  obtain ⟨⟨e, i⟩, hi⟩ := viewOrbit_meets_chamber n
  let A := Ro * (rot i)ᵀ
  have hA : A ∈ SO3 :=
    Submonoid.mul_mem _ hRo (Cayley.SO3_transpose_mem (rot_mem_SO3 i))
  have hpair : RupPair V A Ri := by
    simpa only [A, rot_inverse] using symm.rupPair_outer_rot (inverseIndex i) h
  have hrow : A 2 = rot i *ᵥ n := Matrix.vecMul_transpose _ _
  cases e
  · refine ⟨A, hA, Ri, hRi, hpair, ?_⟩
    simpa only [viewOrbit, Bool.false_eq_true, ite_false, hrow] using hi
  · refine ⟨RxPi * A, Submonoid.mul_mem _ Cayley.RxPi_mem_SO3 hA,
      RxPi * Ri, Submonoid.mul_mem _ Cayley.RxPi_mem_SO3 hRi,
      rupPair_RxPi hpair, ?_⟩
    have he : (RxPi * A) 2 = -(rot i *ᵥ n) := by
      funext k
      simp [RxPi, Matrix.mul_apply, Fin.sum_univ_three, hrow]
    rw [he]
    simpa [viewOrbit] using hi

/-- Choose the canonical outer rotation for the view in the chamber. -/
theorem outer_pair {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ SO3) (hRi : Ri ∈ SO3) (h : RupPair V Ro Ri) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 5 / 16 ∧
      InChamber (outerRot u v 2) ∧
      ∃ B ∈ SO3, RupPair V (outerRot u v) B := by
  obtain ⟨A, hA, B, hB, hp, hc⟩ := symm.chamber_pair hRo hRi h
  have hunit := Cayley.view_unit hA
  have hz : 0 ≤ A 2 2 :=
    (add_nonneg (mul_nonneg (sq_nonneg phi) hc.1)
      (mul_nonneg (show 0 ≤ phi by unfold phi; positivity) hc.2.1)).trans hc.2.2
  let u := A 2 0 / (1 + A 2 2)
  let v := A 2 1 / (1 + A 2 2)
  obtain ⟨hu, hu', hv, hv'⟩ := chamber_stereographic_bounds (A 2) hc hunit
  have hS := Cayley.outerRot_mem_SO3 u v
  have hrow : outerRot u v 2 = A 2 := Cayley.outerRot_stereographic (A 2) hunit hz
  exact ⟨u, v, hu, hu', hv, hv', hrow.symm ▸ hc, _,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hS (Cayley.SO3_transpose_mem hA)) hB,
    rupPair_of_row2_eq hA hS (congrFun hrow) hp⟩

/-- Maximize the relative trace over inner rotations and the screen half-turn. -/
theorem orbit_pair {u v : ℝ} {Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ SO3) (h : RupPair V (outerRot u v) Ri) :
    ∃ Ri' ∈ SO3, RupPair V (outerRot u v) Ri' ∧
      ∀ (e : Bool) (k : Fin 60), Matrix.trace (hp u v e * ((outerRot u v)ᵀ * Ri') * rot k) ≤
        Matrix.trace ((outerRot u v)ᵀ * Ri') := by
  set s := outerRot u v
  set Q := sᵀ * Ri
  obtain ⟨⟨e0, k0⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ek : Bool × Fin 60 => Matrix.trace (hp u v ek.1 * Q * rot ek.2)) Finset.univ_nonempty
  set Ri' := (if e0 then ZR else 1) * Ri * rot k0
  have hS := Cayley.SO3_mul_transpose (Cayley.outerRot_mem_SO3 u v)
  have hQ' : sᵀ * Ri' = hp u v e0 * Q * rot k0 := by
    cases e0
    · simp [Ri', hp, Q, Matrix.mul_assoc]
    · simp only [Ri', hp, Q, Hmat, ite_true]
      calc sᵀ * (ZR * Ri * rot k0) = sᵀ * ZR * (s * sᵀ) * Ri * rot k0 := by
            rw [hS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]; rfl
  refine ⟨Ri', ?_, ?_, ?_⟩
  · refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hRi) (rot_mem_SO3 _)
    cases e0
    · exact Submonoid.one_mem _
    · exact Cayley.ZR_mem_SO3
  · have h1 : RupPair V s ((if e0 then ZR else 1) * Ri) := by
      cases e0
      · simpa using h
      · simpa using symm.rupPair_inner_halfturn h
    exact symm.rupPair_inner_rot _ h1
  · intro e k
    rw [hQ']
    have := hmax ⟨xor e0 e, productIndex k0 k⟩ (Finset.mem_univ _)
    simp only at this
    calc Matrix.trace (hp u v e * (hp u v e0 * Q * rot k0) * rot k)
        = Matrix.trace (hp u v (xor e0 e) * Q * rot (productIndex k0 k)) := by
          rw [← rot_product, ← Cayley.hp_mul]; simp only [Matrix.mul_assoc]
      _ ≤ _ := this

/-- The full geometric reduction needed by the six global certificate roots. -/
theorem reduction [Fintype ι] (h : IsRupertFinset (Finset.univ.image V)) :
    ∃ u v : ℝ, ∃ r : Fin 3 → ℝ,
      0 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 5 / 16 ∧
      InChamber (outerRot u v 2) ∧
      (∀ i, |r i| ≤ 1) ∧
      (∀ (e : Bool) (k : Fin 60), Matrix.trace (hp u v e * cayV r * rot k) ≤
        Matrix.trace (cayV r)) ∧
      RupPair V (outerRot u v) (outerRot u v * cayV r) := by
  obtain ⟨Ro, hRo, Ri, hRi, hp⟩ := exists_rupPair V symm.central h
  obtain ⟨u, v, hu, hu', hv, hv', hc, B, hB, hpair⟩ := symm.outer_pair hRo hRi hp
  obtain ⟨B', hB', hpair', hmax⟩ := symm.orbit_pair hB hpair
  let Q := (outerRot u v)ᵀ * B'
  have hS := Cayley.outerRot_mem_SO3 u v
  have hQ : Q ∈ SO3 := Submonoid.mul_mem _ (Cayley.SO3_transpose_mem hS) hB'
  have hm : ∀ k, Matrix.trace (Q * rot k) ≤ Matrix.trace Q := by
    intro k
    simpa [Cayley.hp, Q] using hmax false k
  obtain ⟨r, he, hr⟩ := maximal_trace_cayley Q hQ hm
  refine ⟨u, v, r, hu, hu', hv, hv', hc, hr, ?_, ?_⟩
  · simpa only [← he] using hmax
  · rw [← he]
    simpa only [Q, ← Matrix.mul_assoc, Cayley.SO3_mul_transpose hS, Matrix.one_mul] using hpair'

end Polyhedron.Symmetries

end Icosahedral

end
