module
public import Nopert.SnubCube.Certificates.BlockChecks0
public import Nopert.SnubCube.Certificates.BlockChecks1
public import Nopert.SnubCube.Certificates.BlockChecks2
public import Nopert.SnubCube.Certificates.BlockChecks3
public import Nopert.SnubCube.ContactSound

/-! Cover of the exact-contact region by the 39 checked blocks.
The p,z splits are in sixty-fourths. The cases cut off by the
sloping edges of the domain follow from monotonicity of H. -/
@[expose] public section
namespace SnubCube.Contact
noncomputable section
set_option maxHeartbeats 5000000

variable {p q x y z : ℝ}

private theorem h_bound (hc : Cap p q x y z) {r a : ℝ}
    (hr : p ≤ r) (ha : a ≤ z) : H p z ≤ H r a := by
  have h1 : 0 ≤ tribonacci^2-z := by linarith [hc.hz.2,sq_bounds.1]
  have h2 : 0 ≤ r+tribonacci^2 := by linarith [hc.lo,hc.hz.1,sq_bounds.1]
  unfold H
  linarith only [mul_nonneg (sub_nonneg.mpr hr) h1,mul_nonneg (sub_nonneg.mpr ha) h2]

private theorem use_block {B : Block} (hb : B.verify = true) (hc : Cap p q x y z)
    (hm : modeOK B.m p q z)
    (sx : (B.sx = 1 ∧ 0 ≤ x) ∨ (B.sx = -1 ∧ x ≤ 0))
    (sy : (B.sy = 1 ∧ 0 ≤ y) ∨ (B.sy = -1 ∧ y ≤ 0))
    (hp : B.pl ≤ 128*p ∧ 128*p ≤ B.ph)
    (hz : B.zl ≤ 128*z ∧ 128*z ≤ B.zh) : ¬ Passage p q x y z := by
  apply block_sound hb hc hm
  refine ⟨Or.inl hp,Or.inl ?_,?_,?_,Or.inl hz,sx,sy⟩
  · norm_num; constructor <;> linarith [hc.hq.1,hc.hq.2]
  · rcases sx with ⟨h,hx⟩|⟨h,hx⟩
    · left; rw [h]; norm_num; constructor <;> linarith [(abs_le.mp hc.hx).2]
    · right; rw [h]; norm_num; constructor <;> linarith [(abs_le.mp hc.hx).1]
  · rcases sy with ⟨h,hy⟩|⟨h,hy⟩
    · left; rw [h]; norm_num; constructor <;> linarith [(abs_le.mp hc.hy).2]
    · right; rw [h]; norm_num; constructor <;> linarith [(abs_le.mp hc.hy).1]

private theorem region0 (hc : Cap p q x y z) (hm : modeOK 2 p q z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hs : 0 ≤ switch p q := by simpa [modeOK] using hm
  have hp' : p ≤ 21/64 := by
    unfold switch at hs
    obtain ⟨l,u⟩ := tribonacci_enclosure
    by_contra! he
    linarith only [hs,u, mul_pos (show 0 < 1+tribonacci by linarith) (sub_pos.mpr he),
      mul_nonneg (show 0 ≤ 1+tribonacci by linarith) (sub_nonneg.mpr hc.hq.2)]
  apply use_block checked0 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block0] <;> constructor <;> linarith

private theorem region1 (hc : Cap p q x y z) (hm : modeOK 2 p q z)
    (hx : 0 ≤ x) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hs : 0 ≤ switch p q := by simpa [modeOK] using hm
  have hp' : p ≤ 21/64 := by
    unfold switch at hs
    obtain ⟨l,u⟩ := tribonacci_enclosure
    by_contra! he
    linarith only [hs,u, mul_pos (show 0 < 1+tribonacci by linarith) (sub_pos.mpr he),
      mul_nonneg (show 0 ≤ 1+tribonacci by linarith) (sub_nonneg.mpr hc.hq.2)]
  by_cases hz1 : z ≤ 1/64
  · apply use_block checked1 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
      norm_num [block1] <;> constructor <;> linarith
  · by_cases hp19 : p ≤ 19/64
    · exfalso; linarith
    · by_cases hz2 : z ≤ 2/64
      · apply use_block checked2 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
          norm_num [block2] <;> constructor <;> linarith
      · by_cases hp20 : p ≤ 20/64
        · exfalso; linarith
        · apply use_block checked3 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block3] <;> constructor <;> linarith

private theorem region2 (hc : Cap p q x y z) (hm : modeOK 2 p q z)
    (hx : x ≤ 0) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hs : 0 ≤ switch p q := by simpa [modeOK] using hm
  have hp' : p ≤ 21/64 := by
    unfold switch at hs
    obtain ⟨l,u⟩ := tribonacci_enclosure
    by_contra! he
    linarith only [hs,u, mul_pos (show 0 < 1+tribonacci by linarith) (sub_pos.mpr he),
      mul_nonneg (show 0 ≤ 1+tribonacci by linarith) (sub_nonneg.mpr hc.hq.2)]
  apply use_block checked4 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block4] <;> constructor <;> linarith

private theorem region3 (hc : Cap p q x y z) (hm : modeOK 2 p q z)
    (hx : x ≤ 0) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hs : 0 ≤ switch p q := by simpa [modeOK] using hm
  have hp' : p ≤ 21/64 := by
    unfold switch at hs
    obtain ⟨l,u⟩ := tribonacci_enclosure
    by_contra! he
    linarith only [hs,u, mul_pos (show 0 < 1+tribonacci by linarith) (sub_pos.mpr he),
      mul_nonneg (show 0 ≤ 1+tribonacci by linarith) (sub_nonneg.mpr hc.hq.2)]
  apply use_block checked5 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
    norm_num [block5] <;> constructor <;> linarith

private theorem region4 (hc : Cap p q x y z) (hm : modeOK 1 p q z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  apply use_block checked6 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block6] <;> constructor <;> linarith

private theorem region5 (hc : Cap p q x y z) (hm : modeOK 1 p q z)
    (hx : 0 ≤ x) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hh : 0 ≤ H p z := by simpa [modeOK] using hm
  by_cases hp25 : p ≤ 25/64
  · by_cases hz6 : z ≤ 6/64
    · by_cases hp21 : p ≤ 21/64
      · by_cases hz3 : z ≤ 3/64
        · apply use_block checked7 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block7] <;> constructor <;> linarith
        · exfalso; linarith
      · by_cases hz3 : z ≤ 3/64
        · apply use_block checked8 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block8] <;> constructor <;> linarith
        · by_cases hp23 : p ≤ 23/64
          · by_cases hz4 : z ≤ 4/64
            · apply use_block checked9 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block9] <;> constructor <;> linarith
            · have h := h_bound hc (r:=23/64) (a:=4/64) (by linarith) (by linarith)
              have h' : H (23/64) (4/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
              exact (not_lt_of_ge hh (h.trans_lt h')).elim
          · apply use_block checked10 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block10] <;> constructor <;> linarith
    · have h := h_bound hc (r:=25/64) (a:=6/64) (by linarith) (by linarith)
      have h' : H (25/64) (6/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
      exact (not_lt_of_ge hh (h.trans_lt h')).elim
  · by_cases hz6 : z ≤ 6/64
    · apply use_block checked11 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
        norm_num [block11] <;> constructor <;> linarith
    · by_cases hp28 : p ≤ 28/64
      · by_cases hz9 : z ≤ 9/64
        · apply use_block checked12 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block12] <;> constructor <;> linarith
        · have h := h_bound hc (r:=28/64) (a:=9/64) (by linarith) (by linarith)
          have h' : H (28/64) (9/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
          exact (not_lt_of_ge hh (h.trans_lt h')).elim
      · by_cases hz9 : z ≤ 9/64
        · apply use_block checked13 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block13] <;> constructor <;> linarith
        · by_cases hp30 : p ≤ 30/64
          · by_cases hz10 : z ≤ 10/64
            · apply use_block checked14 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block14] <;> constructor <;> linarith
            · have h := h_bound hc (r:=30/64) (a:=10/64) (by linarith) (by linarith)
              have h' : H (30/64) (10/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
              exact (not_lt_of_ge hh (h.trans_lt h')).elim
          · apply use_block checked15 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block15] <;> constructor <;> linarith

private theorem region6 (hc : Cap p q x y z) (hm : modeOK 1 p q z)
    (hx : x ≤ 0) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  apply use_block checked16 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block16] <;> constructor <;> linarith

private theorem region7 (hc : Cap p q x y z) (hm : modeOK 1 p q z)
    (hx : x ≤ 0) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  have hh : 0 ≤ H p z := by simpa [modeOK] using hm
  by_cases hp25 : p ≤ 25/64
  · by_cases hz6 : z ≤ 6/64
    · by_cases hp21 : p ≤ 21/64
      · by_cases hz3 : z ≤ 3/64
        · by_cases hz1 : z ≤ 1/64
          · apply use_block checked17 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block17] <;> constructor <;> linarith
          · by_cases hp19 : p ≤ 19/64
            · exfalso; linarith
            · apply use_block checked18 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block18] <;> constructor <;> linarith
        · exfalso; linarith
      · by_cases hz3 : z ≤ 3/64
        · apply use_block checked19 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block19] <;> constructor <;> linarith
        · by_cases hp23 : p ≤ 23/64
          · by_cases hz4 : z ≤ 4/64
            · apply use_block checked20 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block20] <;> constructor <;> linarith
            · have h := h_bound hc (r:=23/64) (a:=4/64) (by linarith) (by linarith)
              have h' : H (23/64) (4/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
              exact (not_lt_of_ge hh (h.trans_lt h')).elim
          · apply use_block checked21 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block21] <;> constructor <;> linarith
    · have h := h_bound hc (r:=25/64) (a:=6/64) (by linarith) (by linarith)
      have h' : H (25/64) (6/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
      exact (not_lt_of_ge hh (h.trans_lt h')).elim
  · by_cases hz6 : z ≤ 6/64
    · apply use_block checked22 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
        norm_num [block22] <;> constructor <;> linarith
    · by_cases hp28 : p ≤ 28/64
      · by_cases hz9 : z ≤ 9/64
        · apply use_block checked23 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block23] <;> constructor <;> linarith
        · have h := h_bound hc (r:=28/64) (a:=9/64) (by linarith) (by linarith)
          have h' : H (28/64) (9/64) < 0 := by unfold H; linarith [sq_bounds.1,sq_bounds.2]
          exact (not_lt_of_ge hh (h.trans_lt h')).elim
      · apply use_block checked24 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
          norm_num [block24] <;> constructor <;> linarith

private theorem region8 (hc : Cap p q x y z) (hm : modeOK 0 p q z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  apply use_block checked25 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block25] <;> constructor <;> linarith

private theorem region9 (hc : Cap p q x y z) (hm : modeOK 0 p q z)
    (hx : 0 ≤ x) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  by_cases hp25 : p ≤ 25/64
  · by_cases hz6 : z ≤ 6/64
    · apply use_block checked26 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
        norm_num [block26] <;> constructor <;> linarith
    · by_cases hp21 : p ≤ 21/64
      · exfalso; linarith
      · by_cases hz9 : z ≤ 9/64
        · by_cases hp23 : p ≤ 23/64
          · exfalso; linarith
          · apply use_block checked27 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block27] <;> constructor <;> linarith
        · exfalso; linarith
  · by_cases hz6 : z ≤ 6/64
    · apply use_block checked28 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
        norm_num [block28] <;> constructor <;> linarith
    · by_cases hp28 : p ≤ 28/64
      · by_cases hz9 : z ≤ 9/64
        · apply use_block checked29 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block29] <;> constructor <;> linarith
        · by_cases hz10 : z ≤ 10/64
          · apply use_block checked30 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
              norm_num [block30] <;> constructor <;> linarith
          · exfalso; linarith
      · by_cases hz9 : z ≤ 9/64
        · apply use_block checked31 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
            norm_num [block31] <;> constructor <;> linarith
        · by_cases hp30 : p ≤ 30/64
          · by_cases hz10 : z ≤ 10/64
            · apply use_block checked32 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block32] <;> constructor <;> linarith
            · by_cases hz11 : z ≤ 11/64
              · apply use_block checked33 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                  norm_num [block33] <;> constructor <;> linarith
              · by_cases hp29 : p ≤ 29/64
                · exfalso; linarith
                · apply use_block checked34 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                    norm_num [block34] <;> constructor <;> linarith
          · by_cases hz10 : z ≤ 10/64
            · apply use_block checked35 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block35] <;> constructor <;> linarith
            · apply use_block checked36 hc hm (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
                norm_num [block36] <;> constructor <;> linarith

private theorem region10 (hc : Cap p q x y z) (hm : modeOK 0 p q z)
    (hx : x ≤ 0) (hy : 0 ≤ y) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  apply use_block checked37 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inl ⟨rfl,hy⟩) <;>
    norm_num [block37] <;> constructor <;> linarith

private theorem region11 (hc : Cap p q x y z) (hm : modeOK 0 p q z)
    (hx : x ≤ 0) (hy : y ≤ 0) : ¬ Passage p q x y z := by
  have h0 := hc.lo
  obtain ⟨hz,hz'⟩ := hc.hz
  have hp := hc.hi
  apply use_block checked38 hc hm (Or.inr ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩) <;>
    norm_num [block38] <;> constructor <;> linarith

theorem cap_sound (hc : Cap p q x y z) : ¬ Passage p q x y z := by
  rcases le_total 0 (switch p q) with hs|hs
  · have hm : modeOK 2 p q z := Or.inr (Or.inr ⟨rfl,hs⟩)
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · exact region0 hc hm hx hy
    · exact region1 hc hm hx hy
    · exact region2 hc hm hx hy
    · exact region3 hc hm hx hy
  rcases le_total 0 (H p z) with hh|hh
  · have hm : modeOK 1 p q z := Or.inr (Or.inl ⟨rfl,hh⟩)
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · exact region4 hc hm hx hy
    · exact region5 hc hm hx hy
    · exact region6 hc hm hx hy
    · exact region7 hc hm hx hy
  · have hm : modeOK 0 p q z := Or.inl ⟨rfl,hs,hh⟩
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · exact region8 hc hm hx hy
    · exact region9 hc hm hx hy
    · exact region10 hc hm hx hy
    · exact region11 hc hm hx hy

end
end SnubCube.Contact
end
