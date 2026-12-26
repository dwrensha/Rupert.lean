module
public import Nopert.Icosahedral.Contact.Transfer
public import Nopert.Icosahedral.Contact.Interval
public import Nopert.Icosahedral.Separation.Charts

@[expose] public section
namespace Icosahedral.Contact
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

open Cayley.K

variable {b : KBox} {p : Fin 5 → ℝ}

theorem inside (hp : p ∈ b.pts) (h : p2 b.K * scale b = unit) (i : Fin 5) :
    (rangeI b i).Has (p i) := by
  obtain ⟨l,u⟩ := Sep.coord hp i
  have pos : 0 ≤ (scale b : ℝ) := by unfold scale; positivity
  unfold I.Has rangeI
  dsimp
  rw [← h,Int.cast_mul,Int.cast_mul,Int.cast_mul]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right l pos,mul_le_mul_of_nonneg_right u pos]

theorem slope_bound {u d : I} {x y : ℝ} {l h : ℤ} (hu : u.Has x) (hd : d.Has y)
    (hy : 0 < y) (ok : slopes u d l h = true) :
    l/1000 ≤ 2*x/y ∧ 2*x/y ≤ h/1000 := by
  simp only [slopes,decide_eq_true_eq] at ok
  have le := ((point 2000 |>.mul hu).add ((point l).mul hd).neg).nonneg ok.1
  have ge := ((point h |>.mul hd).add ((point 2000).mul hu).neg).nonneg ok.2
  rw [le_div_iff₀ hy,div_le_iff₀ hy]
  norm_num at le ge
  constructor <;> linarith

end
end Icosahedral.Contact
end
