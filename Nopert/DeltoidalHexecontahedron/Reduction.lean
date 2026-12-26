module

public import Nopert.Icosahedral.Reduction
public import Nopert.DeltoidalHexecontahedron.Moves
public import Nopert.Cayley.Soundness.Reduction

@[expose] public section

namespace Icosahedral.DH
open Noperthedron Real
open Cayley (outerRot cayV hp Hmat ZR RxPi)
open scoped Matrix

theorem chamber_pair {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ SO3) (hRi : Ri ∈ SO3) (h : RupPair Ro Ri) :
    ∃ A ∈ SO3, ∃ B ∈ SO3, RupPair A B ∧ InChamber (fun k => A 2 k) := by
  let n : Fin 3 → ℝ := fun k => Ro 2 k
  obtain ⟨⟨e, i⟩, hi⟩ := viewOrbit_meets_chamber n
  let A := Ro * (rot i)ᵀ
  have hA : A ∈ SO3 := by
    dsimp only [A]
    rw [← rot_inverse]
    exact Submonoid.mul_mem _ hRo (rot_mem_SO3 _)
  have hpair : RupPair A Ri := by
    simpa only [A, rot_inverse] using rupPair_outer_rot (inverseIndex i) h
  have hrow : ∀ k, A 2 k = (rot i *ᵥ n) k := by
    intro k
    simp only [A, n, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    ring
  cases e
  · refine ⟨A, hA, Ri, hRi, hpair, ?_⟩
    simpa only [viewOrbit, Bool.false_eq_true, ite_false, hrow] using hi
  · refine ⟨RxPi * A, Submonoid.mul_mem _ Cayley.RxPi_mem_SO3 hA,
      RxPi * Ri, Submonoid.mul_mem _ Cayley.RxPi_mem_SO3 hRi,
      rupPair_RxPi hpair, ?_⟩
    have he : (fun k => (RxPi * A) 2 k) = -(rot i *ᵥ n) := by
      funext k
      simp [RxPi, Matrix.mul_apply, Fin.sum_univ_three, hrow]
    rw [he]
    simpa [viewOrbit] using hi

theorem outer_pair {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRo : Ro ∈ SO3) (hRi : Ri ∈ SO3) (h : RupPair Ro Ri) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 5 / 16 ∧
      InChamber (fun k => outerRot u v 2 k) ∧
      ∃ B ∈ SO3, RupPair (outerRot u v) B := by
  obtain ⟨A, hA, B, hB, hp, hc⟩ := chamber_pair hRo hRi h
  let a := A 2 0
  let b := A 2 1
  let c := A 2 2
  have hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have he := congrFun (congrFun (Cayley.SO3_mul_transpose hA) 2) 2
    simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      pow_two] using he
  have hc0 : 0 ≤ c := by
    have hphi : 0 ≤ phi := by unfold phi; positivity
    have hx := hc.1; have hy := hc.2.1; have hz := hc.2.2
    dsimp only at hx hy hz
    dsimp only [c]
    nlinarith [mul_nonneg (sq_nonneg phi) hx, mul_nonneg hphi hy]
  let u := a / (1 + c)
  let v := b / (1 + c)
  have hd : 0 < 1 + c := by linarith
  have hD : 1 + u ^ 2 + v ^ 2 = 2 / (1 + c) := by
    simp only [u, v]; field_simp; nlinarith
  obtain ⟨r0, r1, r2⟩ := Cayley.outerRot_row2 u v
  have h0 : A 2 0 = outerRot u v 2 0 := by
    rw [r0, hD]; simp only [u]; field_simp; rfl
  have h1 : A 2 1 = outerRot u v 2 1 := by
    rw [r1, hD]; simp only [v]; field_simp; rfl
  have h2 : A 2 2 = outerRot u v 2 2 := by
    rw [r2, hD]; simp only [u, v]; field_simp; nlinarith
  obtain ⟨hu, hu', hv, hv'⟩ := chamber_stereographic_bounds (fun k => A 2 k) hc hunit
  have hS := Cayley.outerRot_mem_SO3 u v
  have hrow : ∀ j, outerRot u v 2 j = A 2 j := by
    intro j; fin_cases j <;> first | exact h0.symm | exact h1.symm | exact h2.symm
  refine ⟨u, v, hu, hu', hv, hv', ?_, _,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hS (Cayley.SO3_transpose_mem hA)) hB,
    rupPair_of_row2_eq hA hS hrow hp⟩
  simpa only [InChamber, ← h0, ← h1, ← h2] using hc

theorem orbit_pair {u v : ℝ} {Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : RupPair (outerRot u v) Ri) :
    ∃ Ri' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, RupPair (outerRot u v) Ri' ∧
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
    · show ZR ∈ _
      rw [Cayley.mem_SO3_iff']
      exact ⟨by ext a b; fin_cases a <;> fin_cases b <;>
          simp [ZR, Matrix.mul_apply, Fin.sum_univ_three],
        by simp [ZR, Matrix.det_fin_three]⟩
  · have h1 : RupPair s ((if e0 then ZR else 1) * Ri) := by
      cases e0
      · simpa using h
      · simpa using rupPair_inner_halfturn h
    exact rupPair_inner_rot _ h1
  · intro e k
    rw [hQ']
    have := hmax ⟨xor e0 e, productIndex k0 k⟩ (Finset.mem_univ _)
    simp only at this
    calc Matrix.trace (hp u v e * (hp u v e0 * Q * rot k0) * rot k)
        = Matrix.trace (hp u v (xor e0 e) * Q * rot (productIndex k0 k)) := by
          rw [← rot_product, ← Cayley.hp_mul]; simp only [Matrix.mul_assoc]
      _ ≤ _ := this


/-- The full geometric reduction needed by the six global certificate roots. -/
theorem reduction (h : IsRupertFinset vertices) :
    ∃ u v : ℝ, ∃ r : Fin 3 → ℝ,
      0 ≤ u ∧ u ≤ 1 / 4 ∧ 0 ≤ v ∧ v ≤ 5 / 16 ∧
      InChamber (fun k => outerRot u v 2 k) ∧
      (∀ i, |r i| ≤ 1) ∧
      (∀ (e : Bool) (k : Fin 60), Matrix.trace (hp u v e * cayV r * rot k) ≤
        Matrix.trace (cayV r)) ∧
      RupPair (outerRot u v) (outerRot u v * cayV r) := by
  obtain ⟨Ro, hRo, Ri, hRi, hp⟩ := Polyhedron.exists_rupPair vertex hull_pointSym h
  have hp' : RupPair Ro Ri := hp
  obtain ⟨u, v, hu, hu', hv, hv', hc, B, hB, hpair⟩ := outer_pair hRo hRi hp'
  obtain ⟨B', hB', hpair', hmax⟩ := orbit_pair hB hpair
  let Q := (outerRot u v)ᵀ * B'
  have hS := Cayley.outerRot_mem_SO3 u v
  have hQ : Q ∈ SO3 := by
    apply Submonoid.mul_mem _ _ hB'
    rw [Cayley.mem_SO3_iff'] at hS ⊢
    exact ⟨by rw [Matrix.transpose_transpose, Cayley.SO3_transpose_mul
        (Cayley.outerRot_mem_SO3 u v)], by rw [Matrix.det_transpose]; exact hS.2⟩
  have hm : ∀ k, Matrix.trace (Q * rot k) ≤ Matrix.trace Q := by
    intro k
    simpa [Cayley.hp, Q] using hmax false k
  obtain ⟨r, he, hr⟩ := maximal_trace_cayley Q hQ hm
  refine ⟨u, v, r, hu, hu', hv, hv', hc, hr, ?_, ?_⟩
  · simpa only [← he] using hmax
  · have hb : B' = outerRot u v * cayV r := by
      rw [← he]
      simp only [Q, ← Matrix.mul_assoc, Cayley.SO3_mul_transpose
        (Cayley.outerRot_mem_SO3 u v), Matrix.one_mul]
    rwa [← hb]

end Icosahedral.DH

end
