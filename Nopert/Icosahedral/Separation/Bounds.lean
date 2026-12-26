module
public import Nopert.Icosahedral.Separation.Check
public import Mathlib.Tactic

@[expose] public section
namespace Icosahedral.Sep
noncomputable section

def Span.Has (s : Span) (x : ℝ) := (s.lo : ℝ) ≤ x ∧ x ≤ s.hi
def Span.End (s : Span) (i : ℤ) := i = s.lo ∨ i = s.hi

theorem ends_iff (s : Span) (f : ℤ → Bool) :
    s.ends f = true ↔ ∀ i, s.End i → f i = true := by
  simp only [Span.ends, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨l,h⟩ i (rfl|rfl)
    · exact l
    · exact h.elim (fun e => e ▸ l) id
  · exact fun h => ⟨h _ (.inl rfl),.inr (h _ (.inr rfl))⟩

/-- To bound a separately concave quadratic from below we can move one
coordinate at a time to an endpoint. Here `k` bounds the concavity of `f`. -/
theorem extreme {s : Span} {x : ℝ} (hx : s.Has x) (f : ℝ → ℝ)
    (k : ℝ) (hk : 0 ≤ k)
    (shape : ∀ a b : ℝ, (b-x)*(f x-f a) - (x-a)*(f b-f x) = k*(b-a)*(x-a)*(b-x)) :
    ∃ i, s.End i ∧ f i ≤ f x := by
  rcases hx with ⟨ha,hb⟩
  rcases ha.eq_or_lt with h|ha
  · exact ⟨_, .inl rfl, h ▸ le_rfl⟩
  by_cases h : f s.lo ≤ f x
  · exact ⟨_, .inl rfl,h⟩
  refine ⟨_, .inr rfl, le_of_not_gt fun h' => ?_⟩
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr (ha.le.trans hb)))
    (sub_nonneg.mpr ha.le)) (sub_nonneg.mpr hb)
  rw [← shape] at hn
  exact (not_lt_of_ge hn) (sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr (le_of_not_ge h)))
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr h'))))

theorem affine {s : Span} {x : ℝ} (hx : s.Has x) (f : ℝ → ℝ)
    (shape : ∀ a b : ℝ, (b-x)*(f x-f a) - (x-a)*(f b-f x) = 0) :
    ∃ i, s.End i ∧ f i ≤ f x :=
  extreme hx f 0 le_rfl (by simpa only [zero_mul] using shape)

theorem radial {s : Span} {x : ℝ} (hx : s.Has x) (h0 : 0 ≤ (s.lo : ℝ))
    (A B E : ℝ)
    (ok : ∀ i : ℤ, s.End i → 0 ≤ A+i*B ∧ E ≤ i*(A+i*B)) :
    E ≤ x*(A+x*B) := by
  rcases le_total B 0 with h|h
  · obtain ⟨i,hi,hb⟩ := extreme hx (fun t => t*(A+t*B)) (-B) (neg_nonneg.mpr h)
      (by intros; ring)
    exact (ok i hi).2.trans hb
  · have l := ok _ (.inl rfl)
    exact l.2.trans (mul_le_mul hx.1 (by gcongr; exact hx.1) l.1 (h0.trans hx.1))

def lift3 (S : Triple ℤ) : Triple ℝ := (S.1,S.2.1,S.2.2)

structure Inside (c : Cell) (u v x y z r h : ℝ) : Prop where
  hu : c.u.Has u
  hv : c.v.Has v
  hx : c.x.Has x
  hy : c.y.Has y
  hz : c.z.Has z
  hr : c.r.Has r
  hh : c.h.Has h

structure Positive (c : Cell) : Prop where
  U : 0 < (c.U : ℝ)
  h : 0 ≤ (c.h.lo : ℝ)
  u : 0 ≤ (c.u.lo : ℝ)
  v : 0 ≤ (c.v.lo : ℝ)
  r : 0 ≤ (c.r.lo : ℝ)

variable {c : Cell} {u v x y z r h : ℝ}

theorem view_bound (hp : Positive c) (hc : Inside c u v x y z r h)
    (a b d : ℤ) (ok : viewTest c a b d = true) :
    0 < 2*(c.U:ℝ)^3*(a*u+b*v) + d*((c.U:ℝ)^4-h*h*(u*u+v*v)) := by
  have lin {s : Span} {p : ℝ} (hi : s.Has p) (k : ℤ) :
      (min (k*s.lo) (k*s.hi) : ℤ) ≤ (k:ℝ)*p := by
    obtain ⟨i,e,le⟩ := affine hi (fun t => (k:ℝ)*t) (by intros; ring)
    refine le_trans ?_ le
    rcases e with rfl|rfl <;> simp
  have hU := hp.U
  have ha := mul_le_mul_of_nonneg_left (add_le_add (lin hc.hu a) (lin hc.hv b))
    (show 0 ≤ 2*(c.U:ℝ)^3 by positivity)
  have hu := hp.u.trans hc.hu.1
  have hv := hp.v.trans hc.hv.1
  have hh := hp.h.trans hc.hh.1
  simp only [viewTest, decide_eq_true_eq] at ok
  apply lt_of_lt_of_le (Int.cast_pos.mpr ok : (0:ℝ) < _)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  refine add_le_add ha ?_
  split_ifs with hd
  · apply mul_le_mul_of_nonpos_left _ (Int.cast_nonpos.mpr hd.le)
    exact sub_le_sub_left (mul_le_mul
      (mul_self_le_mul_self hp.h hc.hh.1)
      (add_le_add (mul_self_le_mul_self hp.u hc.hu.1) (mul_self_le_mul_self hp.v hc.hv.1))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) _
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (le_of_not_gt hd))
    exact sub_le_sub_left (mul_le_mul
      (mul_self_le_mul_self hh hc.hh.2)
      (add_le_add (mul_self_le_mul_self hu hc.hu.2) (mul_self_le_mul_self hv hc.hv.2))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) _

end
end Icosahedral.Sep
end
