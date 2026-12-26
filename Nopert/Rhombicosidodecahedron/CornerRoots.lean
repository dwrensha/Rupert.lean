module
public import Nopert.Rhombicosidodecahedron.RootBoxes
public import Nopert.Rhombicosidodecahedron.CornerCover

@[expose] public section

namespace Icosahedral.RID
open Cayley Cayley.K

namespace Corner

/-- Coordinates for the five charts of the common corner scale. -/
noncomputable def params (face chart : Nat) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let fixed := min chart 3
  let ratio (i : Nat) : ℝ := if i = fixed then (if chart = 4 then -1 else 1)
    else x ⟨(if i < fixed then i else i-1)%5, Nat.mod_lt _ (by decide)⟩
  let u := x 4 * ratio 0
  let v := x 4 * ratio 1
  let rho := x 4 * ratio 2
  let cz := x 4 * ratio 3
  fun i => if i.val = 0 then u else if i.val = 1 then v else
    if i.val = 2 then (if face < 2 then x 3 else cz) else
    if i.val = 3 then (if face < 2 then cz else x 3) else rho

end Corner

def CornerBounds (chart : Nat) (y : Fin 5 → ℝ) : Prop :=
  (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 1) ∧
  (if chart < 3 then |y 2| ≤ 1 else 0 ≤ y 2 ∧ y 2 ≤ 1) ∧
  |y 3| ≤ 1 ∧ 0 ≤ y 4 ∧ y 4 ≤ 1/16

theorem cornerRoot_cover (face chart : Nat) (y : Fin 5 → ℝ)
    (hy : CornerBounds chart y) :
    ∃ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) ∧ kpt (cornerRoot face chart) t = y := by
  let t : Fin 5 → ℝ :=
    ![2*y 0-1,2*y 1-1,if chart < 3 then y 2 else 2*y 2-1,y 3,32*y 4-1]
  refine ⟨t,?_,?_⟩
  · intro i
    rcases hy with ⟨h0,h1,h2,h3,h4⟩
    fin_cases i <;> dsimp [t]
    · rw [abs_le]; constructor <;> linarith [h0.1,h0.2]
    · rw [abs_le]; constructor <;> linarith [h1.1,h1.2]
    · split_ifs with hc
      · simpa [hc] using h2
      · simp [hc] at h2
        rw [abs_le]; constructor <;> linarith [h2.1,h2.2]
    · exact h3
    · rw [abs_le]; constructor <;> linarith [h4.1,h4.2]
  · rw [cornerRoot_point]
    funext i
    fin_cases i <;> simp [t]
    split_ifs <;> ring

/-- Select a local chart after dividing by the largest small coordinate. -/
theorem normalized_corner (face : Nat) (h a b c d free : ℝ)
    (hh : 0 < h) (hh' : h ≤ 1/16)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : |d| ≤ 1) (hf : |free| ≤ 1)
    (hfix : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ d = -1) :
    ∃ chart < 5, ∃ y : Fin 5 → ℝ, CornerBounds chart y ∧ 0 < y 4 ∧
      Corner.params face chart y =
        ![h*a,h*b,if face < 2 then free else h*d,if face < 2 then h*d else free,h*c] := by
  rcases hfix with hfix | hfix | hfix | hfix | hfix
  · refine ⟨0,by decide,![b,c,d,free,h],?_,hh,?_⟩
    · simpa [CornerBounds] using And.intro hb (And.intro hc (And.intro hd (And.intro hf (And.intro hh.le hh'))))
    · ext i; fin_cases i <;> simp [Corner.params,hfix]
  · refine ⟨1,by decide,![a,c,d,free,h],?_,hh,?_⟩
    · simpa [CornerBounds] using And.intro ha (And.intro hc (And.intro hd (And.intro hf (And.intro hh.le hh'))))
    · ext i; fin_cases i <;> simp [Corner.params,hfix]
  · refine ⟨2,by decide,![a,b,d,free,h],?_,hh,?_⟩
    · simpa [CornerBounds] using And.intro ha (And.intro hb (And.intro hd (And.intro hf (And.intro hh.le hh'))))
    · ext i; fin_cases i <;> simp [Corner.params,hfix]
  · refine ⟨3,by decide,![a,b,c,free,h],?_,hh,?_⟩
    · simpa [CornerBounds] using And.intro ha (And.intro hb (And.intro hc (And.intro hf (And.intro hh.le hh'))))
    · ext i; fin_cases i <;> simp [Corner.params,hfix]
  · refine ⟨4,by decide,![a,b,c,free,h],?_,hh,?_⟩
    · simpa [CornerBounds] using And.intro ha (And.intro hb (And.intro hc (And.intro hf (And.intro hh.le hh'))))
    · ext i; fin_cases i <;> simp [Corner.params,hfix]

/-- Every nonzero point of a corner hole is in one of the five certified roots. -/
theorem corner_roots_cover (face : Nat) (p : Fin 5 → ℝ)
    (hu : 0 ≤ p 0) (hv : 0 ≤ p 1) (hr : 0 ≤ p 4)
    (hu' : p 0 ≤ 1/16) (hv' : p 1 ≤ 1/16) (hr' : p 4 ≤ 1/16)
    (hz : |if face < 2 then p 3 else p 2| ≤ 1/16)
    (hf : |if face < 2 then p 2 else p 3| ≤ 1) :
    p 4 = 0 ∨ ∃ chart < 5, ∃ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) ∧
      0 < kpt (cornerRoot face chart) t 4 ∧
      Corner.params face chart (kpt (cornerRoot face chart) t) = p := by
  rcases joint_corner_cover (p 0) (p 1) (p 4)
      (if face < 2 then p 3 else p 2) (1/16) hu hv hr hu' hv' hr' hz with h0 | h
  · exact Or.inl h0.2.2.1
  · obtain ⟨h,a,b,c,d,hh,hh',ha,ha',hb,hb',hc,hc',hd,heu,hev,her,hez,hfix⟩ := h
    obtain ⟨chart,hchart,y,hy,hy4,he⟩ := normalized_corner face h a b c d
      (if face < 2 then p 2 else p 3) hh hh' ⟨ha,ha'⟩ ⟨hb,hb'⟩ ⟨hc,hc'⟩ hd hf hfix
    obtain ⟨t,ht,hpt⟩ := cornerRoot_cover face chart y hy
    right
    refine ⟨chart,hchart,t,ht,by simpa [hpt] using hy4,?_⟩
    rw [hpt,he,← heu,← hev,← her,← hez]
    ext i
    fin_cases i <;> simp <;> split_ifs <;> rfl

end Icosahedral.RID
end
