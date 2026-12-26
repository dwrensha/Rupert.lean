module
public import Nopert.Icosahedral.PackedDomainPoly
public import Nopert.Icosahedral.GroupEndpoint
public import Nopert.Icosahedral.ChamberDomain
@[expose] public section
namespace Icosahedral.Packed
open Cayley Cayley.K Cayley.Pack Matrix

noncomputable def outerScale (b : KBox) (t : Fin 5 → ℝ) : ℝ :=
  ((2 : ℝ)^b.K)^4 * cayleyDenom (kpt b t 1) (-kpt b t 0) 0 ^ 2

theorem outerScale_pos (b : KBox) (t : Fin 5 → ℝ) : 0 < outerScale b t := by
  unfold outerScale
  exact mul_pos (by positivity) (pow_pos (cayleyDenom_pos _ _ _) _)

theorem orbit_real (b : KBox) (half : Bool) (C : I9) (d : Int) (t : Fin 5 → ℝ) :
    let r := rOf (kblow b.chart) b.face (kpt b t)
    (orbitPE b half C d).ev t =
      betaSc b * cayleyDenom (r 0) (r 1) (r 2) * (if half then outerScale b t else 1) *
        (trace (hp (kpt b t 0) (kpt b t 1) half * cayV r * (imat C)ᵀ) - d * trace (cayV r)) := by
  intro r
  set Q := cayV r
  set βD := betaSc b * cayleyDenom (r 0) (r 1) (r 2)
  have hn : nmat (numR b t) = βD • Q := by
    rw [(numR_eq b t).1, cayleyNumeratorMatrix_eq_denom_smul, smul_smul]
    rfl
  have htr : (numR b t).n00 + (numR b t).n11 + (numR b t).n22 = βD * trace Q := by
    have he := congrArg trace hn
    simpa [nmat, trace, Fin.sum_univ_three, trace_smul, smul_eq_mul, add_assoc, mul_add] using he
  simp only [numR] at hn htr
  rw [orbitPE_eval]
  cases half
  · simp only [orbitGen, Bool.false_eq_true, ite_false, trR, hn, htr,
      Matrix.mul_smul, trace_smul, smul_eq_mul, hp, one_mul, mul_one]
    rw [trace_mul_comm (imat C)ᵀ Q]
    ring
  · set H := Hmat (kpt b t 0) (kpt b t 1)
    have hNo : NoR (kpt b t) = cayleyDenom (kpt b t 1) (-kpt b t 0) 0 •
        outerRot (kpt b t 0) (kpt b t 1) := cayleyNumeratorMatrix_eq_denom_smul _ _ _
    have hH : ((2^b.K : ℝ)^2 • NoR (kpt b t))ᵀ * ZR *
        ((2^b.K : ℝ)^2 • NoR (kpt b t)) = outerScale b t • H := by
      rw [hNo]
      simp only [H, Hmat, outerScale, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
      congr 1
      ring
    have hdo : ((2^b.K : ℝ)*(2^b.K) + (2^b.K * kpt b t 0)*(2^b.K * kpt b t 0) +
        (2^b.K * kpt b t 1)*(2^b.K * kpt b t 1)) ^ 2 = outerScale b t := by
      simp only [outerScale, cayleyDenom]
      ring
    have key : trace (Hᵀ * (imat C * Qᵀ)) = trace (H * Q * (imat C)ᵀ) := by
      rw [← trace_transpose]
      simp only [transpose_mul, transpose_transpose]
      rw [trace_mul_comm]
      simp only [mul_assoc]
    simp only [orbitGen, ite_true, frob_real, nmat_m3, nmat_m3t, p2_cast,
      kptm0, kptm1, hGen_real]
    rw [hH, hn, htr]
    simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul, key]
    rw [show ∀ a : ℝ, a*a = a^2 from fun a => (pow_two a).symm, hdo]
    simp only [hp, ite_true]
    ring

/-- A passing endpoint test gives a strict trace inequality. -/
theorem orbit_excludes (upper : Bool) (b : KBox) (hc : b.chart = 0) (hf : b.face < 6)
    (half : Bool) (g : Nat) (hg : g < 60) (hok : endpointOrbit upper b half g = true)
    (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1) :
    let r := rOf (kblow b.chart) b.face (kpt b t)
    trace (cayV r) < trace (hp (kpt b t 0) (kpt b t 1) half * cayV r * Endpoint.rotation upper ⟨g,hg⟩) := by
  intro r
  have h := endpointOrbit_positive upper b hc hf half g hok t ht
  rw [orbit_real] at h
  have hfct : 0 < betaSc b * cayleyDenom (r 0) (r 1) (r 2) *
      (if half then outerScale b t else 1) := by
    apply mul_pos
    · apply mul_pos _ (cayleyDenom_pos _ _ _)
      unfold betaSc
      split_ifs <;> positivity
    · split_ifs
      · exact outerScale_pos _ _
      · norm_num
  have hdiff := (mul_pos_iff_of_pos_left hfct).mp h
  simp only [Endpoint.rotation, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hd : (0 : ℝ) < 4 * Endpoint.denominator := by norm_num [Endpoint.denominator]
  push_cast at hdiff
  rw [one_div_mul_eq_div]
  apply (lt_div_iff₀ hd).mpr
  linarith

/-- Both endpoint inequalities imply a strict improvement for the exact group
rotation, contrary to the maximal-trace reduction. -/
theorem orbit_contradiction (b : KBox) (hc : b.chart = 0) (hf : b.face < 6)
    (half : Bool) (g : Nat) (hg : g < 60)
    (hlo : endpointOrbit false b half g = true) (hhi : endpointOrbit true b half g = true)
    (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hmax : ∀ (e : Bool) (j : Fin 60),
      trace (hp (kpt b t 0) (kpt b t 1) e *
        cayV (rOf (kblow b.chart) b.face (kpt b t)) * rot j) ≤
      trace (cayV (rOf (kblow b.chart) b.face (kpt b t)))) : False := by
  have h0 := orbit_excludes false b hc hf half g hg hlo t ht
  have h1 := orbit_excludes true b hc hf half g hg hhi t ht
  have hm := hmax half ⟨g,hg⟩
  rw [Endpoint.rotation_interpolate, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add,
    trace_smul, trace_smul] at hm
  simp only [smul_eq_mul] at hm
  have hθ := Endpoint.weight_bounds
  have hpos0 := mul_nonneg (sub_nonneg.mpr hθ.2) (le_of_lt (sub_pos.mpr h0))
  have hpos1 := mul_nonneg hθ.1 (le_of_lt (sub_pos.mpr h1))
  by_cases hzero : Endpoint.weight = 0
  · simp only [hzero, sub_zero, one_mul, zero_mul, add_zero] at hm
    exact (not_lt_of_ge hm) h0
  · have hstrict := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm hzero)) (sub_pos.mpr h1)
    nlinarith

/-- The domain predicate excludes the conjunction used in the geometric
reduction: chamber membership and maximal trace in the signed group orbit. -/
theorem domain_sound (b : KBox) (code : Nat) (hok : domain b code = true)
    (hh : ∀ i : Fin 5, 0 ≤ b.h.getD i 0) (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hch : InChamber (fun k => outerRot (kpt b t 0) (kpt b t 1) 2 k))
    (hmax : ∀ (e : Bool) (j : Fin 60),
      trace (hp (kpt b t 0) (kpt b t 1) e *
        cayV (rOf (kblow b.chart) b.face (kpt b t)) * rot j) ≤
      trace (cayV (rOf (kblow b.chart) b.face (kpt b t)))) : False := by
  simp only [domain, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hc,hf⟩,hok⟩ := hok
  split_ifs at hok with h0 h120
  · simp only [Bool.and_eq_true] at hok
    exact endpointChamber_excludes b hh hok.1 t ht hch
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨hlo,hhi⟩ := hok
    exact orbit_contradiction b hc hf _ ((code-1)%60) (Nat.mod_lt _ (by norm_num)) hlo hhi t ht hmax

end Icosahedral.Packed
end
