module
public import Nopert.Chiral.Check
public import Nopert.Chiral.Kron

/-! A packed comparison is a simultaneous check of all support
inequalities. Proving the lane bounds first excludes carries and borrows. -/
@[expose] public section
namespace Chiral.Packed
open Finset

def small (v : V3) : Bool :=
  decide (|v.1| ≤ limit ∧ |v.2.1| ≤ limit ∧ |v.2.2| ≤ limit)

def Valid (g : Grid) : Prop :=
  g.vs.length = g.n ∧ g.px = pack g.vs (·.1) ∧ g.py = pack g.vs (·.2.1) ∧
  g.pz = pack g.vs (·.2.2) ∧ g.ones = pack g.vs (fun _ => 1) ∧ g.vs.all small = true

theorem Valid.ofList {vs : List V3} (h : vs.all small = true) : Valid (Grid.ofList vs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, h⟩

instance (g : Grid) : Decidable (Valid g) := by unfold Valid; infer_instance

def point (g : Grid) (i : ℕ) : V3 := g.vs.getD i (0,0,0)

theorem pack_eq (vs : List V3) (f : V3 → ℤ) :
    pack vs f = ∑ i ∈ range vs.length, (base:ℤ)^i * f (vs.getD i (0,0,0)) := by
  induction vs with
  | nil => simp [pack]
  | cons v vs ih =>
    change f v + (base:ℤ)*pack vs f = _
    rw [List.length_cons,sum_range_succ',ih,mul_sum]
    simp only [List.getD_cons_zero,List.getD_cons_succ,pow_zero,one_mul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private theorem high_bit (n : ℕ) (F : ℕ → ℤ)
    (hb : ∀ i < n, |F i| < bias)
    (h : let val := (∑ i ∈ range n, (base:ℤ)^i * (bias+F i)).toNat
         let mask := (∑ i ∈ range n, (base:ℤ)^i * bias).toNat
         (val &&& mask) = mask)
    (i : ℕ) (hi : i < n) : 0 ≤ F i := by
  let f := fun i => if i < n then (bias+F i).toNat else 0
  have hf (i : ℕ) : f i < base := by
    unfold f
    split
    · rename_i hi
      have := (abs_lt.mp (hb i hi)).2
      unfold bias at *
      unfold base
      omega
    · decide
  have he : (∑ i ∈ range n, (base:ℤ)^i * (bias+F i)).toNat =
      ∑ i ∈ range n, base^i*f i := by
    suffices (∑ i ∈ range n, (base:ℤ)^i * (bias+F i)) = ↑(∑ i ∈ range n, base^i*f i) by
      rw [this,Int.toNat_natCast]
    push_cast
    apply sum_congr rfl
    intro i hi
    have h := (abs_lt.mp (hb i (mem_range.mp hi))).1
    simp [f,mem_range.mp hi,Int.toNat_of_nonneg (show 0 ≤ bias+F i by linarith)]
  have hm : (∑ i ∈ range n, (base:ℤ)^i * bias).toNat =
      ∑ i ∈ range n, base^i*(2^143) := by
    unfold bias
    norm_cast
  have hand (u v : ℕ) : (u &&& v) / base^i % base = (u / base^i % base &&& v / base^i % base) := by
    simp only [base,← pow_mul,DP.and_div_pow,Nat.and_mod_two_pow]
  dsimp only at h
  rw [he,hm] at h
  have hk := congrArg (fun u => u / base^i % base) h
  rw [hand, DP.digsum_digit base i n f hf hi,
    DP.digsum_digit base i n (fun _ => 2^143) (fun _ => by decide) hi] at hk
  have hu : 2^143 ≤ f i := hk ▸ Nat.and_le_left
  simp only [f,hi,ite_true,bias] at hu
  omega

theorem test_sound {g : Grid} (hg : Valid g) {t : Term} (ht : t.s < g.n)
    {d p q h : ℤ} (hok : test g t d p q h = true) {i : ℕ} (hi : i < g.n) :
    let v := point g i
    (-t.w.1*p-t.w.2*q)*v.1 + t.w.1*d*v.2.1 + t.w.2*d*v.2.2 +
      (if i = t.s then 0 else 4*mass t*d) ≤ h := by
  intro v
  let a := -t.w.1*p - t.w.2*q
  let b := t.w.1*d
  let c := t.w.2*d
  let E := 4*mass t*d
  let F := fun j => h-E-a*(point g j).1-b*(point g j).2.1-c*(point g j).2.2+
    (if j = t.s then E else 0)
  obtain ⟨hn,hx,hy,hz,ho,hs⟩ := hg
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hok
  have hbound : |h| + |E| + limit*(|a|+|b|+|c|) < bias := by
    simpa only [Int.natCast_natAbs] using hok.1
  have hb (j : ℕ) (hj : j < g.n) : |F j| < bias := by
    have hm : point g j ∈ g.vs := by
      have h' := hn.symm ▸ hj
      simp [point,List.getD,show j < g.vs.length from h']
    have hl := List.all_eq_true.mp hs _ hm
    simp only [small,decide_eq_true_eq] at hl
    have ha := mul_le_mul_of_nonneg_left hl.1 (abs_nonneg a)
    have hb := mul_le_mul_of_nonneg_left hl.2.1 (abs_nonneg b)
    have hc := mul_le_mul_of_nonneg_left hl.2.2 (abs_nonneg c)
    rw [← abs_mul] at ha hb hc
    unfold F
    rw [abs_lt]
    split <;> constructor <;> linarith [le_abs_self h,neg_le_abs h,le_abs_self E,neg_le_abs E,
      le_abs_self (a*(point g j).1),neg_le_abs (a*(point g j).1),
      le_abs_self (b*(point g j).2.1),neg_le_abs (b*(point g j).2.1),
      le_abs_self (c*(point g j).2.2),neg_le_abs (c*(point g j).2.2),abs_nonneg E]
  have he : (∑ j ∈ range g.n, (base:ℤ)^j*(bias+F j)) =
      (bias+h-E)*g.ones-a*g.px-b*g.py-c*g.pz+E*(base:ℤ)^t.s := by
    rw [ho,hx,hy,hz,pack_eq,pack_eq,pack_eq,pack_eq,hn,mul_sum,mul_sum,mul_sum,mul_sum]
    have he : E*(base:ℤ)^t.s =
        ∑ j ∈ range g.n, (base:ℤ)^j*(if j = t.s then E else 0) := by
      simp [mul_ite,ht,mul_comm]
    rw [he,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold F point
    ring
  have hm : (∑ j ∈ range g.n, (base:ℤ)^j*bias) = bias*g.ones := by
    rw [ho,pack_eq,hn,mul_sum]
    simp [mul_comm]
  have hnn := high_bit g.n F hb (by dsimp only; rw [he,hm]; exact hok.2) i hi
  dsimp only [F,a,b,c,E] at hnn
  unfold v
  split <;> rename_i heq <;> simp only [heq,ite_true,ite_false] at hnn ⊢ <;> linarith only [hnn]

end Chiral.Packed
end
