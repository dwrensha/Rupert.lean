module
public import Nopert.SnubCube.Models

@[expose] public section
namespace SnubCube.FD
open Chiral
open Cayley
noncomputable section
set_option maxHeartbeats 3000000

abbrev v₀ := orbit (1000000000000:ℤ) 1839286755214 3382975767906
abbrev v₁ := orbit (1000000000000:ℤ) 1839286755215 3382975767906
abbrev v₂ := orbit (1000000000000:ℤ) 1839286755214 3382975767907

def a : ℝ := 1000000000000*tribonacci-1839286755214
def b : ℝ := 1000000000000*tribonacci^2-3382975767906

theorem weights : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1-a-b := by
  obtain ⟨l,h⟩ := tribonacci_enclosure
  obtain ⟨i,j⟩ := sq_bounds
  unfold a b
  exact ⟨by linarith,by linarith,by linarith⟩

theorem vertex_eq (i : Fin 24) :
    (1000000000000:ℝ) • vertex i =
    (1-a-b) • V v₀ i + a • V v₁ i + b • V v₂ i := by
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [vertex,vec,V,castV,v₀,v₁,v₂,orbit,List.getD,a,b] <;> ring

def actual (i : ℕ) := vertex (Fin.ofNat 24 i)

theorem actual_eq {i : ℕ} (hi : i < 24) :
    (1000000000000:ℝ) • actual i =
    (1-a-b) • V v₀ i + a • V v₁ i + b • V v₂ i := by
  simpa [actual,Fin.ofNat,Nat.mod_eq_of_lt hi] using vertex_eq (Fin.ofNat 24 i)

theorem interpolated (p q x y z : ℝ) (ts : List Term) (j : Term → Fin 24)
    (ht : ∀ t ∈ ts, t.s < 24) :
    1000000000000 * (ts.map (diff p q x y z actual j)).sum =
    (1-a-b)*(ts.map (diff p q x y z (V v₀) j)).sum +
    a*(ts.map (diff p q x y z (V v₁) j)).sum +
    b*(ts.map (diff p q x y z (V v₂) j)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have lin (u v c : ℝ) (X Y : ℝ³) :
        score p q u v (c • X) = c * score p q u v X ∧
        score p q u v (X+Y) = score p q u v X + score p q u v Y := by
      simp [score]; constructor <;> ring
    have hs (u v c : ℝ) (X : ℝ³) := (lin u v c X X).1
    have ha (u v : ℝ) (X Y : ℝ³) := (lin u v 0 X Y).2
    have ht' := ht t List.mem_cons_self
    have hj : (j t).val < 24 := (j t).isLt
    have h : 1000000000000 * diff p q x y z actual j t =
        (1-a-b)*diff p q x y z (V v₀) j t + a*diff p q x y z (V v₁) j t +
        b*diff p q x y z (V v₂) j t := by
      unfold diff
      rw [mul_sub,← hs,← hs,← map_smul,actual_eq ht',actual_eq hj]
      simp only [map_add,map_smul,ha,hs]
      ring
    simp only [List.map_cons,List.sum_cons]
    linarith only [h,ih fun t ht' => ht _ (List.mem_cons_of_mem _ ht')]

theorem cert_sound {B : Box} {ts : List Term} (hok : certOKH B ts = true)
    {X : ℕ → ℝ} (hx : B.InBox X) :
    ¬ Passage (X 0) (X 1) (B.rR X 0) (B.rR X 1) (B.rR X 2) := by
  have hgap (vs : List V3) := Ex.nonneg_gap_eq (deg_gapE B ts vs)
  simp only [certOKH,hgap,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hne,ht⟩,hu⟩,hv⟩,hc⟩ := hok
  rintro ⟨A,D,h⟩
  let f := diff (X 0) (X 1) (B.rR X 0) (B.rR X 1) (B.rR X 2)
  have he (t : Term) : ∃ j : Fin 24, t ∈ ts →
      (t.w.1:ℝ)*A+t.w.2*D + f actual (fun _ => j) t < 0 := by
    by_cases hm : t ∈ ts
    · have hw : (t.w.1:ℝ) ≠ 0 ∨ (t.w.2:ℝ) ≠ 0 := by
        by_contra! hz
        apply (ht t hm).1
        exact Prod.ext (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)
      obtain ⟨j,hj⟩ := h (Fin.ofNat 24 t.s) _ _ hw
      refine ⟨j,fun _ => ?_⟩
      have e : Fin.ofNat 24 (j:ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      simp only [f,diff,actual,e]
      linarith
    · exact ⟨0,fun hm' => (hm hm').elim⟩
  choose j hj using he
  have ht' : ∀ t ∈ ts, t.s < 24 := fun t h => (ht t h).2
  have nonneg : 0 ≤ (ts.map (f actual j)).sum := by
    apply (mul_nonneg_iff_of_pos_left (show (0:ℝ) < 1000000000000 by norm_num)).mp
    unfold f
    rw [interpolated _ _ _ _ _ ts j ht']
    exact add_nonneg (add_nonneg
      (mul_nonneg weights.2.2 (model_ok (hc v₀ (by decide)) rfl j hx))
      (mul_nonneg weights.1 (model_ok (hc v₁ (by decide)) rfl j hx)))
      (mul_nonneg weights.2.1 (model_ok (hc v₂ (by decide)) rfl j hx))
  have aux (l : List Term) (hl : ∀ t ∈ l, t ∈ ts) (hn : l ≠ []) :
      ((l.map (·.w.1)).sum:ℤ)*A+((l.map (·.w.2)).sum:ℤ)*D +
        (l.map (f actual j)).sum < 0 := by
    induction l with
    | nil => contradiction
    | cons t l ih =>
      have hh : (t.w.1:ℝ)*A+t.w.2*D + f actual j t < 0 := hj _ (hl _ List.mem_cons_self)
      simp only [List.map_cons,List.sum_cons,Int.cast_add]
      by_cases h0 : l = []
      · simpa [h0] using hh
      · linarith only [hh,ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) h0]
  have hneg := aux ts (fun _ h => h) hne
  simp [hu,hv] at hneg
  exact not_lt_of_ge nonneg hneg
end
end SnubCube.FD
end
