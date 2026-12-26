module
public import Nopert.Rhombicosidodecahedron.Contact.Cover
public import Nopert.Icosahedral.Moves

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley Matrix
noncomputable section

/-- Half-turns about the viewing direction and about an inner symmetry axis
give the same containment. Choose the representative with smaller Cayley norm. -/
theorem choose {R C : Icosahedral.Sep.Mat} {n m d : V} (hr : R ∈ SO3) (look : Looks R n)
    (sym : C * rot 24 = Q 0 m * C) (h : RupPair R (R * (cayV d * C))) :
    ∃ e : V, RupPair R (R * (cayV e * C)) ∧ e ⬝ᵥ e ≤ d ⬝ᵥ d ∧
      2*score n m e ≤ n ⬝ᵥ n + m ⬝ᵥ m := by
  let s := score n m d
  let L := n ⬝ᵥ n * (m ⬝ᵥ m)
  have bound (t : ℝ) (ht : t^2 ≤ L) : 2*t ≤ n ⬝ᵥ n + m ⬝ᵥ m := by
    apply le_of_sq_le_sq _ (add_nonneg (dot_pos n) (dot_pos m))
    unfold L at ht
    nlinarith only [ht,sq_nonneg (n ⬝ᵥ n - m ⬝ᵥ m)]
  by_cases good : s^2 ≤ L
  · exact ⟨d,h,le_rfl,bound s good⟩
  have gt := lt_of_not_ge good
  have hl : 0 ≤ L := mul_nonneg (dot_pos _) (dot_pos _)
  have sp := hl.trans_lt gt
  have nz : s ≠ 0 := by intro e; simp [e] at sp
  let e := s⁻¹ • alt n m d
  refine ⟨e,?_,?_,bound _ ?_⟩
  · have p := symmetries.rupPair_inner_rot 24 (symmetries.rupPair_inner_halfturn h)
    rw [← Matrix.mul_assoc ZR,half_view hr look,Matrix.mul_assoc R,Matrix.mul_assoc R,
      Matrix.mul_assoc (Q 0 n),Matrix.mul_assoc (cayV d),sym,← Matrix.mul_assoc (cayV d),
      ← Matrix.mul_assoc (Q 0 n),product,Q_cay _ _ (neg_ne_zero.mpr nz),inv_neg,neg_smul,
      smul_neg,neg_neg] at p
    exact p
  · have hc : s^2 + alt n m d ⬝ᵥ alt n m d = L*(1 + d ⬝ᵥ d) := conservation n m d
    simp only [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,inv_pow]
    rw [inv_mul_le_iff₀ sp]
    nlinarith only [hc,mul_le_mul_of_nonneg_right gt.le (show 0 ≤ 1 + d ⬝ᵥ d by
      exact add_nonneg zero_le_one (dot_pos _))]
  · have eq : s * score n m e = L := by
      unfold score
      dsimp [e,alt,L,cp,dotProduct,Fin.sum_univ_three]
      simp [Fin.sum_univ_three]
      field_simp
      simp [s,score,cp,dotProduct,Fin.sum_univ_three]
      ring
    apply le_of_mul_le_mul_left _ sp
    rw [← mul_pow,eq,pow_two L]
    exact mul_le_mul_of_nonneg_right gt.le hl

end
end Icosahedral.RID
end
