module
public import Nopert.Rhombicosidodecahedron.Contact.Anchor
public import Nopert.Rhombicosidodecahedron.Contact.Transfer
public import Nopert.Icosahedral.Moves

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley Matrix
noncomputable section

/-- Recentring at either anchor contracts the Cayley distance in our ball. -/
theorem near {p q : V} (hq : 1/16 ≤ q ⬝ᵥ q)
    (h : (p-q) ⬝ᵥ (p-q) ≤ (1/16:ℝ)^2) :
    ∃ d : V, cayV p = cayV d * cayV q ∧ d ⬝ᵥ d ≤ (p-q) ⬝ᵥ (p-q) := by
  let w := 1 + p ⬝ᵥ q
  let u := -q + p + cp p (-q)
  have hp : q ⬝ᵥ q ≤ 2*(p ⬝ᵥ q) := by
    have e := dot_pos (p - (1/2:ℝ) • q)
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,dotProduct_comm q p] at e h
    linarith
  have hw : w ≠ 0 := by unfold w; linarith
  have he : Q w u = cayV p * cayV (-q) := by
    rw [← Q_one,← Q_one,Q_mul]
    simp [u,w]
  refine ⟨w⁻¹ • u,?_,?_⟩
  · have inv : cayV (-q) * cayV q = 1 := by
      rw [← Q_one,← Q_one,Q_mul]
      have c : cp (-q) q = 0 := by funext i; fin_cases i <;> simp [cp] <;> ring
      rw [c, Q_cay _ _ (by simp; linarith)]
      norm_num [cayV,cayleyMatrix,cayleyDenom]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← Q_cay _ _ hw,he,Matrix.mul_assoc,inv,mul_one]
  · simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,inv_pow]
    rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero hw)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 1 + q ⬝ᵥ q ≤ w^2 by
      unfold w; nlinarith [sq_nonneg (p ⬝ᵥ q)]) (dot_pos (p-q)))
    have hn := norm_mul 1 1 p (-q)
    simp only [one_mul,one_smul,dotProduct_neg,neg_dotProduct,neg_neg,sub_neg_eq_add,one_pow] at hn
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm q p]
    unfold u
    nlinarith only [hn,sq_nonneg (p ⬝ᵥ q - q ⬝ᵥ q)]

theorem recenter {p : V} {R : Matrix (Fin 3) (Fin 3) ℝ} {f : ℕ}
    (h : (p-signed f q0) ⬝ᵥ (p-signed f q0) ≤ (1/16:ℝ)^2)
    (rp : RupPair R (R * cayV p)) :
    ∃ d : V, RupPair R (R * (cayV d * base .upper)) ∧
      d ⬝ᵥ d ≤ (p-signed f q0) ⬝ᵥ (p-signed f q0) := by
  have far : 1/16 ≤ signed f q0 ⬝ᵥ signed f q0 := by
    unfold signed; split <;> simpa using anchor_far
  obtain ⟨d,eq,hd⟩ := near far h
  refine ⟨d,?_,hd⟩
  rw [eq] at rp
  unfold signed at rp
  split at rp
  · rwa [anchor_eq] at rp
  · have r := symmetries.rupPair_inner_rot (inverseIndex 18) rp
    rw [anchor_neg,rot_inverse,Matrix.mul_assoc R,Matrix.mul_assoc (cayV d),
      Matrix.mul_assoc (base .upper),rot_orthogonal,mul_one] at r
    exact r

end
end Icosahedral.RID
end
