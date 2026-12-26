module
public import Nopert.Chiral.Bounds

/-! Splitting and the six Cayley faces, shared by the chiral proofs.
Adapted from NopertTriakisTetrahedron, FD/TreeSound (Apache-2.0). -/
@[expose] public section
namespace Chiral
noncomputable section
set_option maxHeartbeats 1500000

theorem getD_set_cases (l : List ℚ) (i j : ℕ) (m : ℚ) :
    (l.set i m).getD j 0 = l.getD j 0 ∨ (j = i ∧ (l.set i m).getD j 0 = m) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · right; simp [hl]
    · left; simp [hl]
  · left; simp [h]

def UnitBox (b : Box) : Prop := ∀ i < 5, -1 ≤ (b.l i : ℝ) ∧ (b.h i : ℝ) ≤ 1

variable {b : Box} {X : ℕ → ℝ}

theorem unit_split (hu : UnitBox b) (hx : b.InBox X) (i : ℕ) :
    UnitBox (b.split i).1 ∧ UnitBox (b.split i).2 := by
  let m := (b.l i+b.h i)/2
  constructor
  · intro j hj
    refine ⟨(hu j hj).1,?_⟩
    change (((b.hi.set i m).getD j 0 : ℚ):ℝ) ≤ 1
    rcases getD_set_cases b.hi i j m with e|⟨rfl,e⟩
    · rw [e]; exact (hu j hj).2
    · rw [e]
      unfold m
      push_cast
      linarith [(hx j hj).1,(hx j hj).2,(hu j hj).2]
  · intro j hj
    refine ⟨?_,(hu j hj).2⟩
    change -1 ≤ (((b.lo.set i m).getD j 0 : ℚ):ℝ)
    rcases getD_set_cases b.lo i j m with e|⟨rfl,e⟩
    · rw [e]; exact (hu j hj).1
    · rw [e]
      unfold m
      push_cast
      linarith [(hx j hj).1,(hx j hj).2,(hu j hj).1]

theorem inBox_split {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (i : ℕ) :
    (b.split i).1.InBox x ∨ (b.split i).2.InBox x := by
  set m := (b.l i + b.h i) / 2 with hm
  rcases le_total (x i) m with h | h
  · left
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨h1, ?_⟩
    show x j ≤ ((b.hi.set i m).getD j 0 : ℚ)
    rcases getD_set_cases b.hi i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h2
    · rw [e]; exact h
  · right
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨?_, h2⟩
    show (((b.lo.set i m).getD j 0 : ℚ) : ℝ) ≤ x j
    rcases getD_set_cases b.lo i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h1
    · rw [e]; exact h

private theorem axis {v ρ : ℝ} (h : |v| ≤ ρ) : |v/ρ| ≤ 1 ∧ ρ*(v/ρ) = v := by
  have hρ := (abs_nonneg v).trans h
  rcases hρ.eq_or_lt with e|e
  · subst ρ
    have he := abs_nonpos_iff.mp h
    simp [he]
  rw [abs_div,abs_of_pos e,div_le_one e]
  exact ⟨h,by field_simp⟩

/-- Every Cayley vector has a face and two coordinates on that face.
Only the face index matters here. Each solid supplies its own box bounds. -/
theorem face_data (x y z : ℝ) :
    let ρ := max (max |x| |y|) |z|
    ∃ f < 6, ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ ∀ b : Box, b.face = f → ∀ X : ℕ → ℝ,
      X 2 = u → X 3 = v → X 4 = ρ →
      b.rR X 0 = x ∧ b.rR X 1 = y ∧ b.rR X 2 = z := by
  intro ρ
  obtain ⟨hx,ex⟩ := axis (show |x| ≤ ρ from (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hy,ey⟩ := axis (show |y| ≤ ρ from (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hz,ez⟩ := axis (show |z| ≤ ρ from le_max_right _ _)
  have hh : ρ = |x| ∨ ρ = |y| ∨ ρ = |z| := by
    rcases max_choice (max |x| |y|) |z| with e|e
    · rw [show ρ = _ from e,← or_assoc]; exact Or.inl (max_choice _ _)
    · exact Or.inr (Or.inr e)
  rcases hh with h|h|h
  · rcases le_total 0 x with ha|ha
    · refine ⟨0,by decide,_,_,hy,hz,?_⟩
      rw [abs_of_nonneg ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ey,ez]
      exact h
    · refine ⟨1,by decide,_,_,hy,hz,?_⟩
      rw [abs_of_nonpos ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ey,ez]
      linarith
  · rcases le_total 0 y with ha|ha
    · refine ⟨2,by decide,_,_,hx,hz,?_⟩
      rw [abs_of_nonneg ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ex,ez]
      exact h
    · refine ⟨3,by decide,_,_,hx,hz,?_⟩
      rw [abs_of_nonpos ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ex,ez]
      linarith
  · rcases le_total 0 z with ha|ha
    · refine ⟨4,by decide,_,_,hx,hy,?_⟩
      rw [abs_of_nonneg ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ex,ey]
      exact h
    · refine ⟨5,by decide,_,_,hx,hy,?_⟩
      rw [abs_of_nonpos ha] at h
      intro b hf X h2 h3 h4
      norm_num [Box.rR,Box.cR,hf,Box.faceSgn,h2,h3,h4,ex,ey]
      linarith

end
end Chiral
end
