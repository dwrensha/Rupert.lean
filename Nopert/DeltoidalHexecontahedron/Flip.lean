module
public import Nopert.DeltoidalHexecontahedron.Normalize
public import Nopert.Icosahedral.Moves

@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact Cayley
noncomputable section

theorem half_sq (m : V) (nz : m ⬝ᵥ m ≠ 0) : Q 0 m * Q 0 m = 1 := by
  have e : cp m m = 0 := by funext i; fin_cases i <;> simp [cp] <;> ring
  rw [Q_mul,e]
  simp only [zero_smul,zero_add,zero_mul,zero_sub]
  rw [Q_cay _ _ (neg_ne_zero.mpr nz),smul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cayV,cayleyMatrix,cayleyDenom,cayleyNumeratorMatrix]

/-- Flip the shadow about the view, expressing the result relative to the
half-turn about m. Both representations describe the same containment. -/
theorem flip {R : Sep.Mat} {n m d : V} (hr : R ∈ SO3) (look : Looks R n)
    (nz : m ⬝ᵥ m ≠ 0) (hw : score n m d ≠ 0) (fit : RupPair R (R * cayV d)) :
    RupPair R (R * (cayV ((score n m d)⁻¹ • alt n m d) * Q 0 m)) := by
  have f := symmetries.rupPair_inner_halfturn fit
  rw [← Matrix.mul_assoc,half_view hr look,Matrix.mul_assoc] at f
  have e := product n m d
  rw [Q_cay _ _ (neg_ne_zero.mpr hw),inv_neg,neg_smul,smul_neg,neg_neg] at e
  rw [← e,Matrix.mul_assoc (Q 0 n),Matrix.mul_assoc (cayV d),half_sq m nz,mul_one]
  exact f

theorem choose_center {R : Sep.Mat} {n m d : V} (hr : R ∈ SO3) (look : Looks R n)
    (hnz : m ⬝ᵥ m ≠ 0) (h : RupPair R (R * cayV d)) :
    ∃ e : V, (RupPair R (R * cayV e) ∨ RupPair R (R * (cayV e * Q 0 m))) ∧
      e ⬝ᵥ e ≤ d ⬝ᵥ d ∧ 2*score n m e ≤ n ⬝ᵥ n + m ⬝ᵥ m := by
  let s := score n m d
  let L := n ⬝ᵥ n * (m ⬝ᵥ m)
  have bound (t : ℝ) (ht : t^2 ≤ L) : 2*t ≤ n ⬝ᵥ n + m ⬝ᵥ m := by
    apply le_of_sq_le_sq _ (add_nonneg (dot_pos n) (dot_pos m))
    unfold L at ht
    nlinarith only [ht,sq_nonneg (n ⬝ᵥ n - m ⬝ᵥ m)]
  by_cases good : s^2 ≤ L
  · exact ⟨d,.inl h,le_rfl,bound s good⟩
  have gt := lt_of_not_ge good
  have hl : 0 ≤ L := mul_nonneg (dot_pos _) (dot_pos _)
  have sp := hl.trans_lt gt
  have nz : s ≠ 0 := by intro e; simp [e] at sp
  let e := s⁻¹ • alt n m d
  refine ⟨e,?_,?_,bound _ ?_⟩
  · exact .inr (flip hr look hnz nz h)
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


theorem pin_norm (i : Nat) (hi : i < 3) : ev (pin i) ⬝ᵥ ev (pin i) ≠ 0 := by
  interval_cases i <;>
    norm_num [ev,pin,Icosahedral.Contact.N,applyVec,golden,dotProduct,Fin.sum_univ_three,map_ofNat] <;>
    nlinarith [five,Real.sqrt_nonneg 5]

set_option maxHeartbeats 800000 in
theorem pin_eq (i : Nat) (hi : i < 3) :
    Q 0 (ev (pin i)) = (1/20:ℝ) • evalM (center i) := by
  rw [Q_half,inv_smul_eq_iff₀ (pin_norm i hi)]
  ext j k
  interval_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [ev,pin,Icosahedral.Contact.N,applyVec,center,evalM_apply,golden,dotProduct,Fin.sum_univ_three,map_ofNat] <;>
    ring_nf <;> simp only [five,five3] <;> ring

theorem cartesian (m : Nat) (hw : wall m = false) (d : V) :
    dir m (d 0) (d 1) (d 2) = d := by
  funext i
  fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,hw,map_ofNat] <;> ring

theorem coord_bound (d : V) {L : ℝ} (hp : 0 ≤ L) (h : d ⬝ᵥ d ≤ L^2) :
    ∀ i, |d i| ≤ L := by
  intro i
  apply le_of_sq_le_sq _ hp
  rw [sq_abs]
  simp only [dotProduct,Fin.sum_univ_three] at h
  fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (d 0),sq_nonneg (d 1),sq_nonneg (d 2)]

theorem components (m : Nat) (d : V) (hd : d ⬝ᵥ d ≤ (1/20:ℝ)^2) :
    ∃ u : V, (∀ i, |u i| ≤ 1/20) ∧ dir m (u 0) (u 1) (u 2) = d := by
  cases hw : wall m
  · exact ⟨d,coord_bound d (by norm_num) hd,cartesian m hw d⟩
  obtain ⟨x,y,z,rfl⟩ := Icosahedral.Contact.frame .diagonal d
  refine ⟨![x,y,z],?_,?_⟩
  · apply coord_bound _ (by norm_num)
    simpa [dotProduct,Fin.sum_univ_three,pow_two] using
      (Icosahedral.Contact.expand .diagonal x y z).trans hd
  · simp only [dir,J,K,N,hw,ite_true]
    rfl

end
end Icosahedral.DH.Local
end
