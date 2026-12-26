module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Tactic

@[expose] public section

/-! Exact integer arithmetic in ℤ[√5]. No approximate comparisons. -/

namespace Icosahedral

abbrev Golden := Zsqrtd 5

namespace Golden

def nonneg (p : Golden) : Bool :=
  if 0 ≤ p.im then decide (0 ≤ p.re ∨ p.re * p.re ≤ 5 * p.im * p.im)
  else decide (0 ≤ p.re ∧ 5 * p.im * p.im ≤ p.re * p.re)

noncomputable def valHom : Golden →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem nonneg_iff (p : Golden) : nonneg p = true ↔ 0 ≤ valHom p := by
  have hs : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set c : ℝ := p.im * Real.sqrt 5
  have hc2 : c ^ 2 = 5 * (p.im : ℝ) ^ 2 := by
    simp only [c, mul_pow, hs2]; ring
  change _ ↔ 0 ≤ (p.re : ℝ) + c
  unfold nonneg
  split_ifs with hb
  · have hb' : (0 : ℝ) ≤ p.im := by exact_mod_cast hb
    have hc : 0 ≤ c := mul_nonneg hb' hs
    simp only [decide_eq_true_eq]
    constructor
    · rintro (ha | ha)
      · have : (0 : ℝ) ≤ p.re := by exact_mod_cast ha
        linarith
      · have : (p.re : ℝ) * p.re ≤ 5 * p.im * p.im := by exact_mod_cast ha
        nlinarith
    · intro h
      by_cases ha : 0 ≤ p.re
      · exact Or.inl ha
      · right
        have ha' : (p.re : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
        have : (p.re : ℝ) * p.re ≤ 5 * p.im * p.im := by nlinarith
        exact_mod_cast this
  · have hb' : (p.im : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
    have hc : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb' hs
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hq⟩
      have ha' : (0 : ℝ) ≤ p.re := by exact_mod_cast ha
      have hq' : 5 * (p.im : ℝ) * p.im ≤ p.re * p.re := by exact_mod_cast hq
      nlinarith
    · intro h
      have ha' : (0 : ℝ) ≤ p.re := by linarith
      have hq' : 5 * (p.im : ℝ) * p.im ≤ p.re * p.re := by nlinarith
      exact ⟨by exact_mod_cast ha', by exact_mod_cast hq'⟩

end Golden
end Icosahedral
