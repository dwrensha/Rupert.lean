module

public import Nopert.Chiral.Expressions
public import Nopert.Chiral.DPolySound
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic

/- Adapted from NopertTriakisTetrahedron, Noperts/Triakis/FD/Kron.lean (Apache-2.0). -/
@[expose] public section

/-!
# Soundness of the Kronecker-packed sign tests

`Ex.nonneg e` (in `Expressions.lean`) reads the signs of the coefficients of the
polynomial `e` in `z₀ … z₄` off one integer. Here `zᵢ = tᵢ / (1 - tᵢ)`, so that
`∏ (1 - tᵢ)^{dᵢ} · e(z)` is `e` in tensor Bernstein form; it extends continuously to the closed
cube, where it is nonnegative once the coefficients are.
-/

namespace Chiral

/-- The real value of a polynomial expression. -/
noncomputable def Ex.real (z : ℕ → ℝ) : Ex → ℝ
  | .c k => k
  | .aff i lo w => lo + w * z i
  | .add a b => a.real z + b.real z
  | .mul a b => a.real z * b.real z
  | .smul k a => k * a.real z


namespace DP

open Finset

/-! ### Generic facts about `zipAdd` and `convMul` -/

theorem length_zipAdd {α : Type} (f : α → α → α) :
    ∀ l m : List α, (zipAdd f l m).length = max l.length m.length
  | [], m => by simp [zipAdd]
  | a :: l, [] => by simp [zipAdd]
  | a :: l, b :: m => by simp [zipAdd, length_zipAdd f l m]

theorem forall_zipAdd {α : Type} (f : α → α → α) (P : α → Prop)
    (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ l m : List α, (∀ c ∈ l, P c) → (∀ c ∈ m, P c) → ∀ c ∈ zipAdd f l m, P c
  | [], m, _, hm => by simpa [zipAdd] using hm
  | a :: l, [], hl, _ => by simpa [zipAdd] using hl
  | a :: l, b :: m, hl, hm => by
    simp only [zipAdd, List.mem_cons, forall_eq_or_imp] at hl hm ⊢
    exact ⟨hf _ _ hl.1 hm.1, forall_zipAdd f P hf l m hl.2 hm.2⟩

theorem length_convMul {α : Type} (z : α) (fa fm : α → α → α) :
    ∀ l m : List α, (convMul z fa fm l m).length ≤ l.length + (m.length - 1)
  | [], m => by simp [convMul]
  | a :: l, m => by
    have := length_convMul z fa fm l m
    simp only [convMul, length_zipAdd, List.length_map, List.length_cons]
    omega

theorem forall_convMul {α : Type} (z : α) (fa fm : α → α → α) (P : α → Prop) (hz : P z)
    (hfa : ∀ a b, P a → P b → P (fa a b)) (m : List α) :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ m, P (fm a b)) → ∀ c ∈ convMul z fa fm l m, P c
  | [], _ => by simp [convMul]
  | a :: l, h => by
    simp only [convMul]
    apply forall_zipAdd fa P hfa
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      exact h a List.mem_cons_self b hb
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hz
      · exact forall_convMul z fa fm P hz hfa m l
          (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) c hc

theorem getD_ind {n : ℕ} (P : DP n → Prop) (l : List (DP n)) (k : ℕ) (hz : P (zero n))
    (hl : ∀ c ∈ l, P c) : P (l.getD k (zero n)) := by
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hz

/-! ### The sum of the absolute values of the coefficients -/

def norm1L {α : Type} (f : α → ℕ) (l : List α) : ℕ := (l.map f).sum

def norm1 : (n : ℕ) → DP n → ℕ
  | 0, a => (toZ a).natAbs
  | n + 1, a => norm1L (norm1 n) (toL a)

@[simp] theorem norm1L_nil {α : Type} (f : α → ℕ) : norm1L f [] = 0 := rfl
@[simp] theorem norm1L_cons {α : Type} (f : α → ℕ) (a : α) (l : List α) :
    norm1L f (a :: l) = f a + norm1L f l := rfl

theorem norm1_succ (n : ℕ) (a : DP (n + 1)) : norm1 (n + 1) a = norm1L (norm1 n) (toL a) := rfl

theorem le_norm1L {α : Type} (f : α → ℕ) : ∀ (l : List α), ∀ c ∈ l, f c ≤ norm1L f l
  | [], c, h => by simp at h
  | a :: l, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_norm1L f l c h
      simp only [norm1L_cons]; omega

theorem norm1_zero : ∀ n : ℕ, norm1 n (zero n) = 0
  | 0 => by simp [norm1, zero]
  | _ + 1 => rfl

theorem norm1_const : ∀ (n : ℕ) (c : ℤ), norm1 n (const n c) = c.natAbs
  | 0, c => by simp [norm1, const]
  | n + 1, c => by simp [norm1_succ, const, norm1_const n]

theorem norm1L_zipAdd {α : Type} (N : α → ℕ) (f : α → α → α)
    (ih : ∀ a b, N (f a b) ≤ N a + N b) :
    ∀ l m : List α, norm1L N (zipAdd f l m) ≤ norm1L N l + norm1L N m
  | [], m => by simp [zipAdd]
  | a :: l, [] => by simp [zipAdd]
  | a :: l, b :: m => by
    have h1 := norm1L_zipAdd N f ih l m
    have h2 := ih a b
    simp only [zipAdd, norm1L_cons]; omega

theorem norm1_add : ∀ (n : ℕ) (a b : DP n), norm1 n (add n a b) ≤ norm1 n a + norm1 n b
  | 0, a, b => by simp only [norm1, add, toZ_ofZ]; omega
  | n + 1, a, b => by
    simp only [norm1_succ, add, toL_ofL]
    exact norm1L_zipAdd _ _ (norm1_add n) _ _

theorem norm1_smul : ∀ (n : ℕ) (c : ℤ) (a : DP n), norm1 n (smul n c a) = c.natAbs * norm1 n a
  | 0, c, a => by simp [norm1, smul, Int.natAbs_mul]
  | n + 1, c, a => by
    simp only [norm1_succ, smul, toL_ofL]
    induction toL a with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, norm1L_cons, ih, norm1_smul n]; ring

theorem norm1L_map_mul {α : Type} (N : α → ℕ) (f : α → α → α) (a : α)
    (ih : ∀ b, N (f a b) ≤ N a * N b) :
    ∀ m : List α, norm1L N (m.map (f a)) ≤ N a * norm1L N m
  | [] => by simp
  | b :: m => by
    simp only [List.map_cons, norm1L_cons, Nat.mul_add]
    exact Nat.add_le_add (ih b) (norm1L_map_mul N f a ih m)

theorem norm1_mul : ∀ (n : ℕ) (a b : DP n), norm1 n (mul n a b) ≤ norm1 n a * norm1 n b
  | 0, a, b => by simp [norm1, mul, Int.natAbs_mul]
  | n + 1, a, b => by
    simp only [norm1_succ, mul, toL_ofL]
    induction toL a with
    | nil => simp [convMul]
    | cons c l ih =>
      have h1 := norm1L_zipAdd (norm1 n) (add n) (norm1_add n) ((toL b).map (mul n c))
        (zero n :: convMul (zero n) (add n) (mul n) l (toL b))
      have h2 := norm1L_map_mul (norm1 n) (mul n) c (norm1_mul n c) (toL b)
      simp only [norm1L_cons, norm1_zero, zero_add] at h1
      simp only [convMul, norm1L_cons, Nat.add_mul]
      omega

theorem norm1_X : ∀ (n i : ℕ), norm1 n (X n i) ≤ 1
  | 0, _ => by simp [norm1, X]
  | n + 1, 0 => by simp [norm1_succ, X, norm1_zero, norm1_const]
  | n + 1, i + 1 => by simpa [norm1_succ, X] using norm1_X n i

theorem norm1_affine (n i : ℕ) (lo w : ℤ) :
    norm1 n (affine n i lo w) ≤ lo.natAbs + w.natAbs := by
  have h1 := norm1_add n (const n lo) (smul n w (X n i))
  rw [norm1_const, norm1_smul] at h1
  have h2 := Nat.mul_le_mul_left w.natAbs (norm1_X n i)
  simp only [affine]; omega

/-! ### Degree bounds -/

def degLE : (n : ℕ) → DP n → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | n + 1, a, ds => (toL a).length ≤ ds 0 + 1 ∧ ∀ c ∈ toL a, degLE n c (fun i => ds (i + 1))

theorem degLE_mono : ∀ (n : ℕ) (p : DP n) (ds ds' : ℕ → ℕ), (∀ i, ds i ≤ ds' i) →
    degLE n p ds → degLE n p ds'
  | 0, _, _, _, _, _ => trivial
  | n + 1, p, ds, ds', h, hp =>
    ⟨le_trans hp.1 (by have := h 0; omega),
      fun c hc => degLE_mono n c _ _ (fun i => h (i + 1)) (hp.2 c hc)⟩

theorem degLE_zero : ∀ (n : ℕ) (ds : ℕ → ℕ), degLE n (zero n) ds
  | 0, _ => trivial
  | n + 1, ds => ⟨by simp [zero], by simp [zero]⟩

theorem degLE_const : ∀ (n : ℕ) (c : ℤ) (ds : ℕ → ℕ), degLE n (const n c) ds
  | 0, _, _ => trivial
  | n + 1, c, ds => ⟨by simp [const], by simpa [const] using degLE_const n c _⟩

theorem degLE_add : ∀ (n : ℕ) (a b : DP n) (ds : ℕ → ℕ), degLE n a ds → degLE n b ds →
    degLE n (add n a b) ds
  | 0, _, _, _, _, _ => trivial
  | n + 1, a, b, ds, ha, hb => by
    refine ⟨?_, ?_⟩
    · simp only [add, toL_ofL, length_zipAdd]; exact max_le ha.1 hb.1
    · simp only [add, toL_ofL]
      exact forall_zipAdd (add n) (fun c => degLE n c (fun i => ds (i + 1)))
        (fun x y hx hy => degLE_add n x y _ hx hy) _ _ ha.2 hb.2

theorem degLE_smul : ∀ (n : ℕ) (c : ℤ) (a : DP n) (ds : ℕ → ℕ), degLE n a ds →
    degLE n (smul n c a) ds
  | 0, _, _, _, _ => trivial
  | n + 1, c, a, ds, ha => by
    refine ⟨by simpa [smul] using ha.1, ?_⟩
    intro x hx
    simp only [smul, toL_ofL] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact degLE_smul n c y _ (ha.2 y hy)

theorem degLE_mul : ∀ (n : ℕ) (a b : DP n) (ds ds' : ℕ → ℕ), degLE n a ds → degLE n b ds' →
    degLE n (mul n a b) (fun i => ds i + ds' i)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, a, b, ds, ds', ha, hb => by
    refine ⟨?_, ?_⟩
    · have := length_convMul (zero n) (add n) (mul n) (toL a) (toL b)
      have h1 := ha.1
      have h2 := hb.1
      simp only [mul, toL_ofL]; omega
    · simp only [mul, toL_ofL]
      exact forall_convMul (zero n) (add n) (mul n)
        (fun c => degLE n c (fun i => ds (i + 1) + ds' (i + 1))) (degLE_zero n _)
        (fun x y hx hy => degLE_add n x y _ hx hy) _ _
        (fun x hx y hy => degLE_mul n x y _ _ (ha.2 x hx) (hb.2 y hy))

theorem degLE_X : ∀ (n i : ℕ) (ds : ℕ → ℕ), (i < n → 1 ≤ ds i) → degLE n (X n i) ds
  | 0, _, _, _ => trivial
  | n + 1, 0, ds, h => by
    have := h (by omega)
    refine ⟨by simp only [X, toL_ofL, List.length_cons, List.length_nil]; omega, ?_⟩
    intro c hc
    simp only [X, toL_ofL, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact degLE_zero n _
    · exact degLE_const n 1 _
  | n + 1, i + 1, ds, h => by
    refine ⟨by simp [X], ?_⟩
    intro c hc
    simp only [X, toL_ofL, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact degLE_X n i _ (fun hi => h (by omega))

theorem degLE_affine (n i : ℕ) (lo w : ℤ) (ds : ℕ → ℕ) (h : i < n → 1 ≤ ds i) :
    degLE n (affine n i lo w) ds :=
  degLE_add n _ _ ds (degLE_const n lo ds) (degLE_smul n w _ ds (degLE_X n i ds h))

/-! ### Coefficient predicates -/

/-- Every coefficient has absolute value `< H`. -/
def small (H : ℕ) : (n : ℕ) → DP n → Prop
  | 0, a => (toZ a).natAbs < H
  | n + 1, a => ∀ c ∈ toL a, small H n c

theorem small_of_norm1 (H : ℕ) : ∀ (n : ℕ) (p : DP n), norm1 n p < H → small H n p
  | 0, _, h => h
  | n + 1, p, h => fun c hc =>
    small_of_norm1 H n c (lt_of_le_of_lt (le_norm1L (norm1 n) (toL p) c hc) h)

theorem small_zero {H : ℕ} (hH : 0 < H) : ∀ n : ℕ, small H n (zero n)
  | 0 => by simpa [small, zero] using hH
  | n + 1 => by simp [small, zero]

/-- Every coefficient is `≥ 0`. -/
def nonnegC : (n : ℕ) → DP n → Prop
  | 0, a => 0 ≤ toZ a
  | n + 1, a => ∀ c ∈ toL a, nonnegC n c

/-! ### Base-`B` digits -/

theorem digsum_lt (B : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < B) :
    ∀ m : ℕ, ∑ k ∈ range m, B ^ k * f k < B ^ m
  | 0 => by simp
  | m + 1 => by
    have h1 := digsum_lt B f hf m
    have h2 : B ^ m * f m + B ^ m ≤ B ^ m * B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (hf m)
    rw [sum_range_succ, pow_succ]; omega

theorem digsum_digit (B : ℕ) : ∀ (k m : ℕ) (f : ℕ → ℕ), (∀ k, f k < B) → k < m →
    (∑ i ∈ range m, B ^ i * f i) / B ^ k % B = f k
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, m + 1, f, hf, _ => by
    rw [sum_range_succ']
    have : ∑ i ∈ range m, B ^ (i + 1) * f (i + 1) = B * ∑ i ∈ range m, B ^ i * f (i + 1) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [this]
    simp [Nat.mod_eq_of_lt (hf 0)]
  | k + 1, m + 1, f, hf, h => by
    rw [sum_range_succ']
    have : ∑ i ∈ range m, B ^ (i + 1) * f (i + 1) = B * ∑ i ∈ range m, B ^ i * f (i + 1) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, one_mul,
      Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0), add_zero]
    exact digsum_digit B k m (fun i => f (i + 1)) (fun i => hf (i + 1)) (by omega)

theorem offK_succ (T H n : ℕ) (ds : ℕ → ℕ) :
    offK T H (n + 1) ds = ∑ k ∈ range (ds 0 + 1),
      (T ^ blk n (fun i => ds (i + 1))) ^ k * offK T H n (fun i => ds (i + 1)) := by
  simp only [offK]
  generalize ds 0 + 1 = m
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem kron_ge (T : ℕ) : ∀ (n : ℕ) (ds : ℕ → ℕ) (i : ℕ), n ≤ i → kron T n ds i = 0
  | 0, _, _, _ => rfl
  | n + 1, _, 0, h => absurd h (by omega)
  | n + 1, ds, i + 1, h => by simp only [kron]; exact kron_ge T n _ i (by omega)

/-- The packed value of `p`: the digit of each coefficient `c` is `c + H`. -/
def dig (T H : ℕ) : (n : ℕ) → DP n → (ℕ → ℕ) → ℕ
  | 0, a, _ => (toZ a + H).toNat
  | n + 1, a, ds => ∑ k ∈ range (ds 0 + 1), (T ^ blk n (fun i => ds (i + 1))) ^ k *
      dig T H n ((toL a).getD k (zero n)) (fun i => ds (i + 1))

theorem dig_succ (T H n : ℕ) (a : DP (n + 1)) (ds : ℕ → ℕ) :
    dig T H (n + 1) a ds = ∑ k ∈ range (ds 0 + 1), (T ^ blk n (fun i => ds (i + 1))) ^ k *
      dig T H n ((toL a).getD k (zero n)) (fun i => ds (i + 1)) := rfl

section
variable {T H : ℕ} (hT : T = 2 * H) (hH : 0 < H)
include hT hH

theorem dig_lt : ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ), small H n p →
    dig T H n p ds < T ^ blk n ds
  | 0, a, _, hs => by
    simp only [small] at hs
    simp only [dig, blk, pow_one]; omega
  | n + 1, a, ds, hs => by
    have h := digsum_lt (T ^ blk n (fun i => ds (i + 1)))
      (fun k => dig T H n ((toL a).getD k (zero n)) (fun i => ds (i + 1)))
      (fun k => dig_lt n _ _ (getD_ind (small H n) _ k (small_zero hH n) hs)) (ds 0 + 1)
    rw [dig_succ]
    simp only [blk]
    rw [mul_comm, pow_mul]; exact h

theorem dig_digit (n : ℕ) (a : DP (n + 1)) (ds : ℕ → ℕ) (hs : small H (n + 1) a) (k : ℕ)
    (hk : k < ds 0 + 1) :
    dig T H (n + 1) a ds / (T ^ blk n (fun i => ds (i + 1))) ^ k %
        (T ^ blk n (fun i => ds (i + 1))) =
      dig T H n ((toL a).getD k (zero n)) (fun i => ds (i + 1)) := by
  rw [dig_succ]
  exact digsum_digit _ k _
    (fun k => dig T H n ((toL a).getD k (zero n)) (fun i => ds (i + 1)))
    (fun k => dig_lt hT hH n _ _ (getD_ind (small H n) _ k (small_zero hH n) hs)) hk

omit hT in
theorem dig_cast : ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ), degLE n p ds → small H n p →
    ((dig T H n p ds : ℕ) : ℝ) =
      eval n p (fun i => ((kron T n ds i : ℤ) : ℝ)) + (offK T H n ds : ℝ)
  | 0, a, _, _, hs => by
    simp only [small] at hs
    have h : (((toZ a + H).toNat : ℕ) : ℤ) = toZ a + H := Int.toNat_of_nonneg (by omega)
    have h' := congrArg (Int.cast (R := ℝ)) h
    push_cast at h'
    simp only [dig, eval, offK]; exact h'
  | n + 1, a, ds, hd, hs => by
    have htail : tail (fun i => ((kron T (n + 1) ds i : ℤ) : ℝ)) =
        fun i => ((kron T n (fun i => ds (i + 1)) i : ℤ) : ℝ) := rfl
    rw [eval_succ, evalL_eq_sum, offK_succ, dig_succ, htail]
    have hsub := Finset.sum_subset (Finset.range_mono hd.1)
      (f := fun j => eval n ((toL a).getD j (zero n))
        (fun i => ((kron T n (fun i => ds (i + 1)) i : ℤ) : ℝ)) *
        (fun i => ((kron T (n + 1) ds i : ℤ) : ℝ)) 0 ^ j)
      (fun j _ hj => by
        have : (toL a).length ≤ j := by simpa using hj
        simp only [List.getD_eq_default _ _ this, eval_zero, zero_mul])
    rw [hsub]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [dig_cast n _ _ (getD_ind (fun c => degLE n c (fun i => ds (i + 1))) _ k
      (degLE_zero n _) hd.2) (getD_ind (small H n) _ k (small_zero hH n) hs)]
    simp only [kron]
    push_cast
    ring

omit hT hH in
theorem and_div_pow (u v r : ℕ) :
    (u &&& v) / 2^r = (u / 2^r &&& v / 2^r) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]

omit hT in
theorem dig_zero (n : ℕ) (ds : ℕ → ℕ) :
    dig T H n (zero n) ds = offK T H n ds := by
  have hz := dig_cast (T := T) hH n (zero n) ds (degLE_zero _ _) (small_zero hH _)
  rw [eval_zero, zero_add] at hz
  exact_mod_cast hz

/-- The offset is exactly the mask of digit sign bits when T is a power of two.
Division by a block size and reduction modulo it commute with bitwise AND. -/
theorem nnK_dig (hpow : ∃ w : ℕ, T = 2^w) :
    ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ), degLE n p ds → small H n p →
    nnK T H n ds (dig T H n p ds) = true → nonnegC n p
  | 0, a, _, _, hs, h => by
    simp only [nnK, dig, offK, beq_iff_eq] at h
    have hl := Nat.and_le_left (n := (toZ a + H).toNat) (m := H)
    rw [h] at hl
    simp only [small] at hs
    simp only [nonnegC]; omega
  | n + 1, a, ds, hd, hs, h => by
    rw [nnK, beq_iff_eq, ← dig_zero hH] at h
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < ds 0 + 1 := lt_of_lt_of_le hk hd.1
    let B := T ^ blk n (fun i => ds (i + 1))
    have hand : ∀ u v : ℕ, (u &&& v) / B^k % B = (u / B^k % B &&& v / B^k % B) := by
      obtain ⟨w, hw⟩ := hpow
      intro u v
      simp only [B, hw, ← pow_mul, and_div_pow, Nat.and_mod_two_pow]
    have h' := congrArg (fun z => z / B^k % B) h
    rw [hand] at h'
    unfold B at h'
    rw [dig_digit hT hH n a ds hs k hk',
      dig_digit hT hH n (zero _) ds (small_zero hH _) k hk', List.getD_eq_getElem _ _ hk] at h'
    simp only [zero, toL_ofL, List.getD_nil] at h'
    apply nnK_dig hpow n _ _ (hd.2 _ (List.getElem_mem hk)) (hs _ (List.getElem_mem hk))
    rw [nnK, beq_iff_eq, ← dig_zero hH]
    exact h'

end

/-! ### The Bernstein form -/

noncomputable def evalB : (n : ℕ) → DP n → (ℕ → ℕ) → (ℕ → ℝ) → ℝ
  | 0, a, _, _ => ((toZ a : ℤ) : ℝ)
  | n + 1, a, ds, t => ∑ i ∈ range (toL a).length, t 0 ^ i * (1 - t 0) ^ (ds 0 - i) *
      evalB n ((toL a).getD i (zero n)) (fun i => ds (i + 1)) (tail t)

theorem evalB_succ (n : ℕ) (a : DP (n + 1)) (ds : ℕ → ℕ) (t : ℕ → ℝ) :
    evalB (n + 1) a ds t = ∑ i ∈ range (toL a).length, t 0 ^ i * (1 - t 0) ^ (ds 0 - i) *
      evalB n ((toL a).getD i (zero n)) (fun i => ds (i + 1)) (tail t) := rfl

theorem evalB_eq : ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ) (t : ℕ → ℝ), degLE n p ds →
    (∀ i < n, t i ≠ 1) →
    evalB n p ds t = (∏ i ∈ range n, (1 - t i) ^ ds i) * eval n p (fun i => t i / (1 - t i))
  | 0, a, _, _, _, _ => by simp [evalB, eval]
  | n + 1, a, ds, t, hd, ht => by
    have htail : tail (fun i => t i / (1 - t i)) = fun i => tail t i / (1 - tail t i) := rfl
    rw [evalB_succ, eval_succ, evalL_eq_sum, prod_range_succ', mul_sum, htail]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ ds 0 := by have := mem_range.mp hj; have := hd.1; omega
    have h1 : 1 - t 0 ≠ 0 := sub_ne_zero.mpr (ht 0 (by omega)).symm
    rw [evalB_eq n _ _ (tail t) (getD_ind (fun c => degLE n c (fun i => ds (i + 1))) _ j
      (degLE_zero n _) hd.2) (fun i hi => ht (i + 1) (by omega))]
    have h2 : (1 - t 0) ^ ds 0 = (1 - t 0) ^ (ds 0 - j) * (1 - t 0) ^ j := by
      rw [← pow_add]; congr 1; omega
    simp only [tail]
    rw [h2, div_pow]
    field_simp

theorem continuous_tail : Continuous tail :=
  continuous_pi fun i => continuous_apply (i + 1)

theorem continuous_evalB : ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ),
    Continuous (fun t => evalB n p ds t)
  | 0, _, _ => by simp only [evalB]; exact continuous_const
  | n + 1, a, ds => by
    simp only [evalB_succ]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((continuous_apply 0).pow _).mul ((continuous_const.sub (continuous_apply 0)).pow _)).mul
      ((continuous_evalB n _ _).comp continuous_tail)

theorem evalB_nonneg : ∀ (n : ℕ) (p : DP n) (ds : ℕ → ℕ) (t : ℕ → ℝ), nonnegC n p →
    (∀ i < n, 0 ≤ t i ∧ t i ≤ 1) → 0 ≤ evalB n p ds t
  | 0, a, _, _, h, _ => by simp only [evalB]; exact_mod_cast h
  | n + 1, a, ds, t, h, ht => by
    rw [evalB_succ]
    apply sum_nonneg
    intro i hi
    have h0 := ht 0 (by omega)
    have h1 : 0 ≤ 1 - t 0 := by linarith
    have := mem_range.mp hi
    rw [List.getD_eq_getElem _ _ this]
    exact mul_nonneg (mul_nonneg (pow_nonneg h0.1 _) (pow_nonneg h1 _))
      (evalB_nonneg n _ _ _ (h _ (List.getElem_mem this)) (fun i hi => ht (i + 1) (by omega)))

theorem eval_X_ge : ∀ (n i : ℕ), n ≤ i → ∀ x : ℕ → ℝ, eval n (X n i) x = 0
  | 0, _, _, _ => by simp [eval, X]
  | n + 1, 0, h, _ => absurd h (by omega)
  | n + 1, i + 1, h, x => by
    rw [eval_succ]; simp [X, eval_X_ge n i (by omega)]

end DP

open DP Finset Filter Topology

/-! ### The polynomial of an expression -/

def Ex.poly : Ex → DP 5
  | .c k => DP.const 5 k
  | .aff i lo w => DP.affine 5 i lo w
  | .add a b => DP.add 5 a.poly b.poly
  | .mul a b => DP.mul 5 a.poly b.poly
  | .smul k a => DP.smul 5 k a.poly

theorem Ex.eval_poly (z : ℕ → ℝ) : ∀ e : Ex,
    DP.eval 5 e.poly z = e.real (fun i => if i < 5 then z i else 0)
  | .c k => by simp [Ex.poly, Ex.real]
  | .aff i lo w => by
    by_cases h : i < 5
    · simp [Ex.poly, Ex.real, eval_affine 5 i h, h]
    · simp [Ex.poly, Ex.real, affine, eval_X_ge 5 i (by omega), h]
  | .add a b => by simp [Ex.poly, Ex.real, Ex.eval_poly z a, Ex.eval_poly z b]
  | .mul a b => by simp [Ex.poly, Ex.real, Ex.eval_poly z a, Ex.eval_poly z b]
  | .smul k a => by simp [Ex.poly, Ex.real, Ex.eval_poly z a]

theorem Ex.norm1_poly : ∀ e : Ex, norm1 5 e.poly ≤ e.nrm
  | .c k => by simp [Ex.poly, Ex.nrm, norm1_const]
  | .aff i lo w => norm1_affine 5 i lo w
  | .add a b => le_trans (norm1_add 5 _ _) (Nat.add_le_add a.norm1_poly b.norm1_poly)
  | .mul a b => le_trans (norm1_mul 5 _ _) (Nat.mul_le_mul a.norm1_poly b.norm1_poly)
  | .smul k a => by
    simp only [Ex.poly, Ex.nrm, norm1_smul]
    exact Nat.mul_le_mul_left _ a.norm1_poly

theorem Ex.degLE_poly : ∀ e : Ex, degLE 5 e.poly (fun i => e.deg i)
  | .c k => degLE_const 5 k _
  | .aff j lo w => degLE_affine 5 j lo w _ (fun _ => by simp [Ex.deg])
  | .add a b => by
    show degLE 5 _ (fun i => max (a.deg i) (b.deg i))
    exact degLE_add 5 _ _ _
      (degLE_mono 5 _ _ _ (fun i => le_max_left _ _) a.degLE_poly)
      (degLE_mono 5 _ _ _ (fun i => le_max_right _ _) b.degLE_poly)
  | .mul a b => degLE_mul 5 _ _ _ _ a.degLE_poly b.degLE_poly
  | .smul k a => degLE_smul 5 k _ _ a.degLE_poly

theorem Ex.val_cast (Z : ℕ → ℤ) : ∀ e : Ex, ((e.val Z : ℤ) : ℝ) = e.real (fun i => (Z i : ℝ))
  | .c k => by simp [Ex.val, Ex.real]
  | .aff i lo w => by simp [Ex.val, Ex.real]
  | .add a b => by simp [Ex.val, Ex.real, Ex.val_cast Z a, Ex.val_cast Z b]
  | .mul a b => by simp [Ex.val, Ex.real, Ex.val_cast Z a, Ex.val_cast Z b]
  | .smul k a => by simp [Ex.val, Ex.real, Ex.val_cast Z a]

theorem Ex.lt_bias (e : Ex) : e.nrm < e.bias := by
  unfold bias
  split
  · assumption
  · exact Nat.lt_log2_self

theorem Ex.bias_pos (e : Ex) : 0 < e.bias := lt_of_le_of_lt (Nat.zero_le _) e.lt_bias

theorem Ex.base_pow (e : Ex) : ∃ w : ℕ, 2 * e.bias = 2^w := by
  unfold bias
  split <;> exact ⟨_ + 1, (pow_succ' _ _).symm⟩

/-- The packed integer of the checker is the packed value of `e.poly`. -/
theorem Ex.dig_eq (e : Ex) {H : ℕ} (h : e.nrm < H) :
    ((dig (2 * H) H 5 e.poly (fun i => e.deg i) : ℕ) : ℤ) =
      e.val (kron (2 * H) 5 (fun i => e.deg i)) +
        (offK (2 * H) H 5 (fun i => e.deg i) : ℕ) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h := dig_cast (T := 2 * H) (lt_of_le_of_lt (Nat.zero_le _) h) 5 e.poly
    (fun i => e.deg i) e.degLE_poly
    (small_of_norm1 _ 5 _ (e.norm1_poly.trans_lt h))
  rw [h, Ex.val_cast, Ex.eval_poly]
  congr 2
  funext i
  split
  · rfl
  · rw [kron_ge _ 5 _ i (by omega)]; simp

theorem Ex.small_poly (e : Ex) {H : ℕ} (h : e.nrm < H) : small H 5 e.poly :=
  small_of_norm1 _ 5 _ (e.norm1_poly.trans_lt h)

theorem Ex.nonnegC_of_nonneg {e : Ex} (he : e.nonneg = true) : nonnegC 5 e.poly := by
  simp only [Ex.nonneg, Ex.nonnegWithDegrees, Bool.and_eq_true, decide_eq_true_eq] at he
  have h := he.2
  rw [← e.dig_eq e.lt_bias, Int.toNat_natCast] at h
  exact nnK_dig rfl e.bias_pos e.base_pow 5 _ _ e.degLE_poly (e.small_poly e.lt_bias) h

/-! ### Variables beyond the fifth do not matter -/

/-- `e` as a polynomial in `zⱼ`, the other variables being fixed. -/
noncomputable def Ex.toP (j : ℕ) (z : ℕ → ℝ) : Ex → Polynomial ℝ
  | .c k => Polynomial.C (k : ℝ)
  | .aff i lo w => if i = j then Polynomial.C (lo : ℝ) + Polynomial.C (w : ℝ) * Polynomial.X
      else Polynomial.C ((lo : ℝ) + w * z i)
  | .add a b => a.toP j z + b.toP j z
  | .mul a b => a.toP j z * b.toP j z
  | .smul k a => Polynomial.C (k : ℝ) * a.toP j z

theorem Ex.eval_toP (j : ℕ) (z : ℕ → ℝ) (s : ℝ) : ∀ e : Ex,
    (e.toP j z).eval s = e.real (Function.update z j s)
  | .c k => by simp [Ex.toP, Ex.real]
  | .aff i lo w => by
    by_cases h : i = j
    · subst h; simp [Ex.toP, Ex.real]
    · simp [Ex.toP, Ex.real, h]
  | .add a b => by simp [Ex.toP, Ex.real, Ex.eval_toP j z s a, Ex.eval_toP j z s b]
  | .mul a b => by simp [Ex.toP, Ex.real, Ex.eval_toP j z s a, Ex.eval_toP j z s b]
  | .smul k a => by simp [Ex.toP, Ex.real, Ex.eval_toP j z s a]

/-- A bound for the indices of the variables. -/
def Ex.vars : Ex → ℕ
  | .c _ => 0
  | .aff i _ _ => i + 1
  | .add a b => max a.vars b.vars
  | .mul a b => max a.vars b.vars
  | .smul _ a => a.vars

theorem Ex.real_congr (z z' : ℕ → ℝ) : ∀ e : Ex, (∀ i < e.vars, z i = z' i) →
    e.real z = e.real z'
  | .c k, _ => rfl
  | .aff i lo w, h => by simp [Ex.real, h i (by simp [Ex.vars])]
  | .add a b, h => by
    simp only [Ex.real]
    rw [Ex.real_congr z z' a (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      Ex.real_congr z z' b (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | .mul a b, h => by
    simp only [Ex.real]
    rw [Ex.real_congr z z' a (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
      Ex.real_congr z z' b (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | .smul k a, h => by
    simp only [Ex.real]
    rw [Ex.real_congr z z' a h]

/-- `zᵢ = tᵢ / (1 - tᵢ)` -/
noncomputable def hz (t : ℕ → ℝ) : ℕ → ℝ := fun i => t i / (1 - t i)

/-- `t` with `N` coordinates from the fifth on set to zero. -/
noncomputable def zN (N : ℕ) (t : ℕ → ℝ) : ℕ → ℝ := fun i => if 5 ≤ i ∧ i < 5 + N then 0 else t i

section
variable {e : Ex} (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
  (h : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
    F t = (∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i) * e.real (fun i => t i / (1 - t i)))
include hF h

/-- Since `F` is continuous at `tⱼ = 1`, the polynomial `e` cannot depend on `zⱼ` for `j ≥ 5`. -/
theorem Ex.real_update_zero (t : ℕ → ℝ) (ht : ∀ i < 5, 0 ≤ t i ∧ t i < 1) (j : ℕ) (hj : 5 ≤ j) :
    e.real (Function.update (hz t) j 0) = e.real (hz t) := by
  set Q := e.toP j (hz t) with hQdef
  set P0 := ∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i with hP0def
  have hP0 : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    pow_ne_zero _ (sub_pos.mpr (ht i (mem_range.mp hi)).2).ne'
  have hkey : ∀ τ : ℝ, F (Function.update t j τ) = P0 * Q.eval (τ / (1 - τ)) := by
    intro τ
    rw [h (Function.update t j τ) (fun i hi => by
      rw [Function.update_of_ne (by omega)]; exact ht i hi), hQdef, Ex.eval_toP]
    congr 1
    · apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (by have := mem_range.mp hi; omega)]
    · congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hz, hij]
  have hcont : Continuous (fun τ : ℝ => F (Function.update t j τ)) :=
    hF.comp (continuous_const.update j continuous_id)
  have hτ : ∀ n : ℕ, ((n : ℝ) / (n + 1)) / (1 - (n : ℝ) / (n + 1)) = n := by
    intro n
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have h1 : Tendsto (fun n : ℕ => F (Function.update t j ((n : ℝ) / (n + 1)))) atTop
      (𝓝 (F (Function.update t j 1))) :=
    (hcont.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
  by_cases hdeg : 0 < Q.degree
  · have h2 : Tendsto (fun n : ℕ => |Q.eval (n : ℝ)|) atTop atTop :=
      (Q.abs_tendsto_atTop hdeg).comp tendsto_natCast_atTop_atTop
    have h3 := (h1.div_const P0).abs
    have heq : (fun n : ℕ => |F (Function.update t j ((n : ℝ) / (n + 1))) / P0|) =
        fun n : ℕ => |Q.eval (n : ℝ)| := by
      funext n
      rw [hkey, mul_div_cancel_left₀ _ hP0, hτ n]
    rw [heq] at h3
    exact absurd h2 (not_tendsto_atTop_of_tendsto_nhds h3)
  · have hQ := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have hc : ∀ s : ℝ, Q.eval s = Q.coeff 0 := fun s => by
      conv_lhs => rw [hQ]
      simp
    rw [← Ex.eval_toP, ← hQdef, hc, ← hc (hz t j), hQdef, Ex.eval_toP, Function.update_eq_self]

theorem Ex.real_zN : ∀ (N : ℕ) (t : ℕ → ℝ), (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
    e.real (hz (zN N t)) = e.real (hz t)
  | 0, t, _ => by
    have : zN 0 t = t := by funext i; simp [zN]
    rw [this]
  | N + 1, t, ht => by
    have hD : ∀ i < 5, 0 ≤ zN N t i ∧ zN N t i < 1 := by
      intro i hi
      simpa [zN, show ¬ 5 ≤ i by omega] using ht i hi
    have : hz (zN (N + 1) t) = Function.update (hz (zN N t)) (5 + N) 0 := by
      funext i
      by_cases hi : i = 5 + N
      · subst hi; simp [hz, zN]
      · have hiff : (5 ≤ i ∧ i < 5 + (N + 1)) ↔ (5 ≤ i ∧ i < 5 + N) := by omega
        simp [hz, zN, hiff, hi]
    rw [this, Ex.real_update_zero F hF h (zN N t) hD (5 + N) (by omega),
      Ex.real_zN N t ht]

/-- On the half-open cube, `F` is the Bernstein form of `e.poly`. -/
theorem Ex.F_eq_evalB_of_lt (t : ℕ → ℝ) (ht : ∀ i < 5, 0 ≤ t i ∧ t i < 1) :
    F t = evalB 5 e.poly (fun i => e.deg i) t := by
  rw [evalB_eq 5 _ _ t e.degLE_poly (fun i hi => (ht i hi).2.ne), Ex.eval_poly, h t ht]
  congr 1
  show e.real (hz t) = _
  rw [← Ex.real_zN F hF h e.vars t ht]
  apply Ex.real_congr
  intro i hi
  by_cases h5 : i < 5
  · simp [hz, zN, h5, show ¬ 5 ≤ i by omega]
  · simp [hz, zN, h5, show 5 ≤ i ∧ i < 5 + e.vars by omega]

/-- By continuity, also on the closed cube. -/
theorem Ex.F_eq_evalB (t : ℕ → ℝ) (ht : ∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) :
    F t = evalB 5 e.poly (fun i => e.deg i) t := by
  have hc : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 1)) • t) atTop (𝓝 t) := by
    have := hc.smul_const t
    simpa using this
  have hD : ∀ n : ℕ, F (((1 : ℝ) - 1 / ((n : ℝ) + 1)) • t) =
      evalB 5 e.poly (fun i => e.deg i) (((1 : ℝ) - 1 / ((n : ℝ) + 1)) • t) := by
    intro n
    apply Ex.F_eq_evalB_of_lt F hF h
    intro i hi
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨h0, h1⟩ := ht i hi
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg (by linarith) h0
    · nlinarith
  have h1 := (hF.tendsto t).comp hlim
  have h2 := ((continuous_evalB 5 e.poly (fun i => e.deg i)).tendsto t).comp hlim
  exact tendsto_nhds_unique h1 (h2.congr (fun n => (hD n).symm))

end

/-- A continuous function that is the Bernstein form of `e` on the half-open cube is
nonnegative on the closed cube when `e.nonneg`. -/
theorem Ex.nonneg_sound {e : Ex} (he : e.nonneg = true) (F : (ℕ → ℝ) → ℝ) (hF : Continuous F)
    (h : ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i < 1) →
      F t = (∏ i ∈ Finset.range 5, (1 - t i) ^ e.deg i) * e.real (fun i => t i / (1 - t i))) :
    ∀ t : ℕ → ℝ, (∀ i < 5, 0 ≤ t i ∧ t i ≤ 1) → 0 ≤ F t := by
  intro t ht
  rw [Ex.F_eq_evalB F hF h t ht]
  exact evalB_nonneg 5 _ _ t (Ex.nonnegC_of_nonneg he) ht


end Chiral
