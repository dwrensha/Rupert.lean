module
public import Nopert.SnubCube.ContactGap
public import Nopert.SnubCube.Signs

@[expose] public section
namespace SnubCube.Contact
open Chiral
open Cayley FD
noncomputable section
set_option maxHeartbeats 3000000

structure Cap (p q x y z : ℝ) : Prop where
  lo : 9/32 + z ≤ p
  hi : p ≤ 1/2
  hq : 0 ≤ q ∧ q ≤ 1/64
  hx : |x| ≤ 1/128
  hy : |y| ≤ 1/128
  hz : 0 ≤ z ∧ z ≤ 3/16

variable {p q x y z : ℝ} {m : Nat} {r : Row}

/-- Two pairs can exchange order in this chart. The sign of switch
settles the comparison that was omitted from the rectangular checks. -/
theorem exceptional (hv : valid m r) (hm : modeOK m p q z) (hq : 0 ≤ q)
    (i : Fin 24) (h : skip r i = true) :
    score p q (r.a+r.b*q) r.c (vertex i) ≤ score p q (r.a+r.b*q) r.c (vertex r.j) := by
  obtain ⟨l,j,a,b,c⟩ := r
  simp only [valid] at hv
  have ht : 0 ≤ q*(tribonacci+1) := mul_nonneg hq (by linarith [tribonacci_pos])
  obtain ⟨_,hv⟩ := hv
  rcases hv with ⟨rfl,hv⟩ | ⟨rfl,rfl,hv⟩
  · simp [skip] at h
    obtain ⟨⟨hl,ha⟩,rfl⟩ := h
    subst l
    norm_num [ha] at hv
    obtain ⟨rfl,hneg,rfl,rfl⟩ := hv
    simp [modeOK] at hm
    have hn : (a:ℝ) < 0 := by exact_mod_cast hneg
    norm_num [score,vertex,vec,orbit,List.getD]
    unfold switch at hm
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn.le hm]
  · simp [modeOK] at hm
    have hs := hm.1
    unfold switch at hs
    rcases hv with ⟨rfl,rfl,h1,h2⟩|⟨rfl,rfl,h1,rfl⟩
    · norm_num [skip] at h
      subst i
      have ha : (0:ℝ) < a := by exact_mod_cast h1
      have hc : (0:ℝ) < c := by exact_mod_cast h2
      norm_num [score,vertex,vec,orbit,List.getD]
      linarith only [mul_nonpos_of_nonneg_of_nonpos ha.le hs,mul_nonneg ha.le ht,mul_nonneg hc.le ht]
    · norm_num [skip] at h
      subst i
      have ha : (a:ℝ) < 0 := by exact_mod_cast h1
      norm_num [score,vertex,vec,orbit,List.getD]
      linarith only [mul_nonneg_of_nonpos_of_nonpos ha.le hs]

theorem total_gap (L : List Row) (hv : ∀ r ∈ L, valid m r) (p q x y z : ℝ) :
    let f := fun c => (L.map fun r => entry m r p q x y z c).sum
    3*128^3*cayleyDenom x y z * (L.map fun r => gap r p q x y z).sum =
      x*f .X + y*f .Y + q*z*f .Q + factor m p z*f .H + remGap q z*f .E := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := gap_eq (hv t List.mem_cons_self) p q x y z
    linarith only [h,ih (fun r hr => hv r (List.mem_cons_of_mem _ hr))]

theorem block_sound {B : Block} (hb : B.verify = true) (hc : Cap p q x y z)
    (hm : modeOK B.m p q z) (hi : InBlock B p q x y z) : ¬ Passage p q x y z := by
  have hsign := signs hi hb
  simp only [Block.verify,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨hne,hv⟩,ha⟩,hb⟩,hd⟩,_⟩ := hb
  have hfac : 0 ≤ factor B.m p z := by
    rcases hm with ⟨he,_,hh⟩|⟨he,hh⟩|⟨he,_⟩
    · simpa [factor,he]
    · simpa [factor,he] using mul_nonneg hc.hz.1 hh
    · simpa [factor,he] using hc.hz.1
  have hrem : 0 ≤ remGap q z :=
    mul_nonneg (mul_nonneg hc.hq.1 (by linarith [tribonacci_pos]))
      (by nlinarith [hc.hz.2,sq_nonneg z])
  have he (r : Row) (c : Col) : entry B.m r p q x y z c =
      coeff B.m r c vertex (128*p) (128*q) (128*x) (128*y) (128*z) := by
    have h1 : vertex 0 1 = 1 := by simp [vertex,vec,orbit,List.getD]
    have h2 : vertex 0 0 = tribonacci := by simp [vertex,vec,orbit,List.getD]
    simp only [entry,coeff,h1,h2]
  have hgap : 0 ≤ (B.rows.map fun r => gap r p q x y z).sum := by
    have hp : 0 < 3*128^3*cayleyDenom x y z := by have := cayleyDenom_pos x y z; positivity
    apply (mul_nonneg_iff_of_pos_left hp).mp
    rw [total_gap B.rows (m:=B.m) (fun r hr => (hv r hr).1)]
    simp only [he]
    obtain ⟨hx,hy,hq,hh,hE⟩ := hsign
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hx hy)
      (mul_nonneg (mul_nonneg hc.hq.1 hc.hz.1) hq)) (mul_nonneg hfac hh)) (mul_nonneg hrem hE)
  rintro ⟨A,D,h⟩
  have neg (r : Row) (hr : r ∈ B.rows) :
      (r.a+r.b*q)*A + r.c*D + gap r p q x y z < 0 := by
    obtain ⟨hv,hs⟩ := hv r hr
    obtain ⟨i,hh⟩ := h r.i (r.a+r.b*q) r.c (Or.inr (by exact_mod_cast hv.1))
    have hu : score p q (r.a+r.b*q) r.c (vertex i) ≤
        score p q (r.a+r.b*q) r.c (vertex r.j) := by
      cases hi : skip r i with
      | true => exact exceptional hv hm hc.hq.1 i hi
      | false => exact support_corners hs hi ⟨by linarith [hc.lo,hc.hz.1],hc.hi⟩ hc.hq
    unfold gap
    linarith only [hh,hu]
  have aux (l : List Row) (hl : ∀ r ∈ l, r ∈ B.rows) (hn : l ≠ []) :
      (((l.map Row.a).sum:ℝ)+(l.map Row.b).sum*q)*A + (l.map Row.c).sum*D +
      (l.map fun r => gap r p q x y z).sum < 0 := by
    induction l with
    | nil => contradiction
    | cons t ts ih =>
      have ht := neg t (hl t List.mem_cons_self)
      simp only [List.map_cons,List.sum_cons,Int.cast_add]
      by_cases h0 : ts = []
      · simpa [h0] using ht
      · linarith only [ht,ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h0]
  have hn := aux B.rows (fun _ h => h) hne
  simp [ha,hb,hd] at hn
  exact not_lt_of_ge hgap hn

end
end SnubCube.Contact
end
