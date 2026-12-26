module

public import Nopert.Cayley.Soundness.CayleyMatrix
public import Nopert.Cayley.Checker.KGap

@[expose] public section

/-!
# Semantics of kernel boxes

A point of a kernel box `b` at normalized coordinates `t ∈ [-1,1]⁵` is
`X = (c + h t) / 2^K`.
-/

namespace Cayley

/-- The blow-up direction on cube face `face`. -/
def faceR (face : ℕ) (s0 s1 : ℝ) : Fin 3 → ℝ :=
  let sg : ℝ := if face % 2 = 0 then 1 else -1
  match face / 2 with
  | 0 => ![sg, s0, s1]
  | 1 => ![s1, sg, s0]
  | _ => ![s0, s1, sg]

/-- Charts 0 and 4 are blown up. -/
def kblow (chart : ℕ) : Bool := chart = 0 || chart = 4

/-- The Cayley vector of a box point. -/
def rOf (blowup : Bool) (face : ℕ) (X : Fin 5 → ℝ) : Fin 3 → ℝ :=
  if blowup then X 4 • faceR face (X 2) (X 3) else ![X 2, X 3, X 4]

/-- The real point of a kernel box at normalized coordinates `t`. -/
noncomputable def kpt (b : K.KBox) (t : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  ((b.c.getD i 0 : ℝ) + (b.h.getD i 0 : ℝ) * t i) / 2 ^ b.K

/-- The real points of a kernel box: `|2^K Xᵢ − cᵢ| ≤ hᵢ` in every coordinate. -/
def _root_.Cayley.K.KBox.pts (b : K.KBox) : Set (Fin 5 → ℝ) :=
  {X | ∀ i : Fin 5, |2 ^ b.K * X i - (b.c.getD i 0 : ℝ)| ≤ (b.h.getD i 0 : ℝ)}

/-- Every point of a box has normalized coordinates in `[-1,1]⁵`. -/
theorem _root_.Cayley.K.KBox.exists_kpt {b : K.KBox} {X : Fin 5 → ℝ} (hX : X ∈ b.pts) :
    ∃ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) ∧ kpt b t = X := by
  refine ⟨fun i => (2 ^ b.K * X i - (b.c.getD i 0 : ℝ)) / (b.h.getD i 0 : ℝ), fun i => ?_,
    funext fun i => ?_⟩
  · have h := hX i
    rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | hpos
    · simp only [← h0, div_zero, abs_zero, zero_le_one]
    · rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact h
  · have h := hX i
    have hU : (2 : ℝ) ^ b.K ≠ 0 := by positivity
    simp only [kpt]
    rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | hpos
    · rw [← h0] at h
      have := abs_nonpos_iff.mp h
      rw [← h0, zero_mul, add_zero, div_eq_iff hU]
      linarith
    · field_simp
      ring

/-- The outer numerator at a box point. -/
noncomputable def NoR (X : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cayleyNumeratorMatrix (X 1) (-X 0) 0

theorem p2_cast (k : ℕ) : ((K.p2 k : ℤ) : ℝ) = 2 ^ k := by simp [K.p2]

theorem kptm (b : K.KBox) (t : Fin 5 → ℝ) (i : Fin 5) :
    ((b.c.getD i 0 : ℤ) : ℝ) + ((b.h.getD i 0 : ℤ) : ℝ) * t i = 2 ^ b.K * kpt b t i := by
  show _ = 2 ^ b.K * ((((b.c.getD i 0 : ℤ) : ℝ) + ((b.h.getD i 0 : ℤ) : ℝ) * t i) / 2 ^ b.K)
  field_simp

end Cayley
