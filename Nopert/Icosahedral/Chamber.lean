module

public import Nopert.Icosahedral.Golden
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace Icosahedral
open scoped Matrix

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

def InChamber (n : Fin 3 → ℝ) : Prop :=
  0 ≤ n 0 ∧ 0 ≤ n 1 ∧ phi ^ 2 * n 0 + phi * n 1 ≤ n 2

noncomputable def chamberMirror : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) •
  !![1 - Real.sqrt 5, -1 - Real.sqrt 5, 2;
     -1 - Real.sqrt 5, 2, -1 + Real.sqrt 5;
     2, -1 + Real.sqrt 5, 1 + Real.sqrt 5]

def chamberScore (n : Fin 3 → ℝ) : ℝ := n 0 + n 1 + 8 * n 2

theorem chamber_of_maximal_score (n : Fin 3 → ℝ)
    (hx : chamberScore ![-n 0, n 1, n 2] ≤ chamberScore n)
    (hy : chamberScore ![n 0, -n 1, n 2] ≤ chamberScore n)
    (hz : chamberScore (chamberMirror *ᵥ n) ≤ chamberScore n) : InChamber n := by
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (23 - 9 * Real.sqrt 5) / 4 := by nlinarith
  have he : chamberScore (chamberMirror *ᵥ n) - chamberScore n =
      ((23 - 9 * Real.sqrt 5) / 4) * (phi ^ 2 * n 0 + phi * n 1 - n 2) := by
    simp [chamberScore, chamberMirror, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, phi]
    linear_combination (9 * n 0 * Real.sqrt 5 - 5 * n 0 + 18 * n 1) / 16 * hs2
  simp [chamberScore] at hx hy
  refine ⟨by linarith, by linarith, ?_⟩
  have : ((23 - 9 * Real.sqrt 5) / 4) * (phi ^ 2 * n 0 + phi * n 1 - n 2) ≤ 0 := by
    rw [← he]; linarith
  nlinarith

/-- A finite orbit closed under the three wall reflections meets the chamber.
This replaces a trigonometric angle reduction by a finite maximization. -/
theorem exists_chamber {ι : Type} [Fintype ι] [Nonempty ι] (V : ι → Fin 3 → ℝ)
    (hx : ∀ i, ∃ j, V j = ![-V i 0, V i 1, V i 2])
    (hy : ∀ i, ∃ j, V j = ![V i 0, -V i 1, V i 2])
    (hz : ∀ i, ∃ j, V j = chamberMirror *ᵥ V i) : ∃ i, InChamber (V i) := by
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => chamberScore (V i)) Finset.univ_nonempty
  refine ⟨i, chamber_of_maximal_score (V i) ?_ ?_ ?_⟩
  · obtain ⟨j, hj⟩ := hx i
    simpa only [hj] using hm j (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ := hy i
    simpa only [hj] using hm j (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ := hz i
    simpa only [hj] using hm j (Finset.mem_univ j)

theorem chamber_stereographic_bounds (n : Fin 3 → ℝ) (hc : InChamber n)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    0 ≤ n 0 / (1 + n 2) ∧ n 0 / (1 + n 2) ≤ 1 / 4 ∧
    0 ≤ n 1 / (1 + n 2) ∧ n 1 / (1 + n 2) ≤ 5 / 16 := by
  obtain ⟨hx, hy, hz⟩ := hc
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : (8 / 5 : ℝ) ≤ phi := by dsimp [phi]; nlinarith
  have hp2 : (2 : ℝ) ≤ phi ^ 2 := by nlinarith
  have hnz : 0 ≤ n 2 := by nlinarith
  have hnz1 : n 2 ≤ 1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have hd : 0 < 1 + n 2 := by linarith
  refine ⟨div_nonneg hx hd.le, ?_, div_nonneg hy hd.le, ?_⟩
  · rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hx, mul_nonneg (le_trans (by norm_num) hp) hy]
  · rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hy, mul_nonneg (sq_nonneg phi) hx]

end Icosahedral

end
