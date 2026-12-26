module
public import Mathlib.Tactic

@[expose] public section

namespace Icosahedral.RID
open scoped Matrix

/-- The five charts used by the corner certificates cover the punctured
joint small-coordinate box. The omitted point has identity relative rotation. -/
theorem joint_corner_cover (u v r z ε : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (huε : u ≤ ε) (hvε : v ≤ ε) (hrε : r ≤ ε) (hzε : |z| ≤ ε) :
    (u = 0 ∧ v = 0 ∧ r = 0 ∧ z = 0) ∨
    ∃ h a b c d : ℝ, 0 < h ∧ h ≤ ε ∧
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ |d| ≤ 1 ∧
      u = h * a ∧ v = h * b ∧ r = h * c ∧ z = h * d ∧
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ d = -1) := by
  let w : Fin 4 → ℝ := ![u, v, r, |z|]
  have hw0 : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> simp [w, hu, hv, hr]
  have hwε : ∀ i, w i ≤ ε := by
    intro i
    fin_cases i
    · exact huε
    · exact hvε
    · exact hrε
    · exact hzε
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hm : ∀ j, w j ≤ w i := fun j => hi j (Finset.mem_univ _)
  by_cases hh : w i = 0
  · left
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
    simp [w, hh] at h0 h1 h2 h3
    exact ⟨le_antisymm h0 hu, le_antisymm h1 hv, le_antisymm h2 hr, h3⟩
  · right
    have hp : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hh)
    have h0 : u ≤ w i := hm 0
    have h1 : v ≤ w i := hm 1
    have h2 : r ≤ w i := hm 2
    have h3 : |z| ≤ w i := hm 3
    refine ⟨w i, u / w i, v / w i, r / w i, z / w i, hp, hwε i,
      div_nonneg hu hp.le, (div_le_one hp).mpr h0,
      div_nonneg hv hp.le, (div_le_one hp).mpr h1,
      div_nonneg hr hp.le, (div_le_one hp).mpr h2, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_le_one hp]; exact h3
    · field_simp
    · field_simp
    · field_simp
    · field_simp
    · fin_cases i
      · exact Or.inl (div_self hh)
      · exact Or.inr (Or.inl (div_self hh))
      · exact Or.inr (Or.inr (Or.inl (div_self hh)))
      · right; right; right
        rcases le_or_gt 0 z with hz | hz
        · left; simp only [w, abs_of_nonneg hz] at hh ⊢
          exact div_self hh
        · right
          simp [w, abs_of_neg hz, ne_of_lt hz]

end Icosahedral.RID

end
