module
public import Nopert.Rhombicosidodecahedron.LeafSound
public import Nopert.Rhombicosidodecahedron.Separation.Tree

@[expose] public section

namespace Icosahedral.RID
open Cayley Cayley.K Cayley.Pack

theorem kpt_upper_sixteenth (b : KBox) (i : Fin 5)
    (hh : 0 ≤ b.h.getD i 0) (hc : 16*(b.c.getD i 0+b.h.getD i 0) ≤ 2^b.K)
    (t : Fin 5 → ℝ) (ht : |t i| ≤ 1) : kpt b t i ≤ 1/16 := by
  have hh' : (0:ℝ) ≤ b.h.getD i 0 := by exact_mod_cast hh
  have hc' : 16*((b.c.getD i 0:ℝ)+(b.h.getD i 0:ℝ)) ≤ (2:ℝ)^b.K := by
    exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hh'
  unfold kpt
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem kpt_abs_sixteenth (b : KBox) (i : Fin 5)
    (hh : 0 ≤ b.h.getD i 0) (hc : 16*(|b.c.getD i 0|+b.h.getD i 0) ≤ 2^b.K)
    (t : Fin 5 → ℝ) (ht : |t i| ≤ 1) : |kpt b t i| ≤ 1/16 := by
  have hh' : (0:ℝ) ≤ b.h.getD i 0 := by exact_mod_cast hh
  have hc' : 16*(|(b.c.getD i 0:ℝ)|+(b.h.getD i 0:ℝ)) ≤ (2:ℝ)^b.K := by
    exact_mod_cast hc
  have hmul := mul_le_mul_of_nonneg_left ht hh'
  have hsum := abs_add_le (b.c.getD i 0:ℝ) ((b.h.getD i 0:ℝ)*t i)
  rw [abs_mul,abs_of_nonneg hh'] at hsum
  unfold kpt
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^b.K)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem holeBounds_sound (b : KBox) (hb : Inv b) (hok : Icosahedral.RID.Sep.hole b = true)
    (hroots : ∀ f < 4, ∀ chart < 5, ∀ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) →
      CornerExcluded chart f (kpt (cornerRoot f chart) t))
    (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1) : Polyhedron.GlobalExcluded vertex b.face (kpt b t) := by
  simp only [Icosahedral.RID.Sep.hole, decide_eq_true_eq, Int.ofNat_eq_natCast, Int.natCast_natAbs] at hok
  obtain ⟨_,hf,h0,h1,h4,hz⟩ := hok
  apply corner_hole_excluded b.face (kpt b t) (hroots b.face hf)
    (kpt_upper_sixteenth b 0 (hb.hpos 0) h0 t (ht 0))
    (kpt_upper_sixteenth b 1 (hb.hpos 1) h1 t (ht 1))
    (kpt_upper_sixteenth b 4 (hb.hpos 4) h4 t (ht 4))
  split_ifs at hz ⊢ with hface
  · exact kpt_abs_sixteenth b 3 (hb.hpos 3) hz t (ht 3)
  · exact kpt_abs_sixteenth b 2 (hb.hpos 2) hz t (ht 2)

end Icosahedral.RID
end
