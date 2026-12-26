module
public import Nopert.Icosahedral.Chiral.Cover
public import Nopert.Icosahedral.Reduction

/-! Choosing a relative rotation of maximum trace gives twelve linear
bounds in Cayley coordinates, from the twelve order-five neighbors. -/
@[expose] public section
namespace IcoChiral
open Cayley Matrix Icosahedral
noncomputable section
set_option maxHeartbeats 3000000

theorem phi_interval : 161803/100000 ≤ phi ∧ phi ≤ 161804/100000 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h' := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

theorem phi_sq : phi^2 = phi+1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private def faces : Fin 12 → Fin 60 := ![2,11,16,1,20,30,9,8,31,18,21,13]

private def side (x y z : ℝ) : Fin 12 → ℝ :=
  let f := fun a b : ℝ => phi+a+(phi-1)*b
  ![f x z, f x (-z), f (-x) z, f (-x) (-z),
    f y x, f y (-x), f (-y) x, f (-y) (-x),
    f z y, f z (-y), f (-z) y, f (-z) (-y)]

set_option maxHeartbeats 0 in
private theorem face_trace (x y z : ℝ) (i : Fin 12) :
    trace (cayleyNumeratorMatrix x y z * rot (faces i)) -
      trace (cayleyNumeratorMatrix x y z) = side x y z i ^ 2 - 4 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  fin_cases i <;>
    norm_num [faces,side,phi,rot,gZ,groupData,evalM,Golden.valHom,Zsqrtd.toReal_apply,
      RingHom.mapMatrix_apply,cayleyNumeratorMatrix,Matrix.trace,Matrix.diag_apply,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three] <;>
    ring_nf <;> rw [hs] <;> ring

private theorem from_sides (a b : ℝ)
    (h1 : phi+a+(phi-1)*b ≤ 2) (h2 : phi+a+(phi-1)*(-b) ≤ 2)
    (h3 : phi+(-a)+(phi-1)*b ≤ 2) (h4 : phi+(-a)+(phi-1)*(-b) ≤ 2) :
    161803*|a|+100000*|b| ≤ 61804 := by
  have he : phi+|a|+(phi-1)*|b| ≤ 2 := by
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
    · rwa [abs_of_nonneg ha,abs_of_nonneg hb]
    · rwa [abs_of_nonneg ha,abs_of_nonpos hb]
    · rwa [abs_of_nonpos ha,abs_of_nonneg hb]
    · rwa [abs_of_nonpos ha,abs_of_nonpos hb]
  obtain ⟨hl,hu⟩ := phi_interval
  linarith only [hu,mul_le_mul_of_nonneg_right hl (abs_nonneg a),
    mul_le_mul_of_nonneg_left he (show 0 ≤ phi by linarith),phi_sq,
    congrArg (fun t : ℝ => t*|b|) phi_sq]

theorem in_cell (x y z : ℝ) (h : ∀ k, trace (cayleyMatrix x y z * rot k) ≤
    trace (cayleyMatrix x y z)) : Cell ![x,y,z] := by
  have hh (i : Fin 12) : side x y z i ≤ 2 := by
    have he := face_trace x y z i
    rw [cayleyNumeratorMatrix_eq_denom_smul,Matrix.smul_mul,Matrix.trace_smul,
      Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at he
    nlinarith only [he,mul_le_mul_of_nonneg_left (h (faces i)) (cayleyDenom_pos x y z).le,
      sq_nonneg (side x y z i - 2)]
  intro i
  fin_cases i
  · exact from_sides x z (hh 0) (hh 1) (hh 2) (hh 3)
  · exact from_sides y x (hh 4) (hh 5) (hh 6) (hh 7)
  · exact from_sides z y (hh 8) (hh 9) (hh 10) (hh 11)
end
end IcoChiral
end
