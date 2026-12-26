module

public import Nopert.DeltoidalHexecontahedron.Points
public import Nopert.DeltoidalHexecontahedron.Geometry

@[expose] public section

namespace Icosahedral.DH.Points
open scoped Matrix

theorem coord_correct : ∀ (upper : Bool) (i : Fin 62) (k : Fin 3),
    coord upper k.val i.val = (vZ i k).re * denominator +
      (vZ i k).im * (lower + if upper then 1 else 0) := by
  decide +kernel

theorem sqrt_bounds : (lower : ℝ) < denominator * Real.sqrt 5 ∧
    (denominator : ℝ) * Real.sqrt 5 < lower + 1 := by
  have hd : (0 : ℝ) < denominator := by norm_num [denominator]
  have hl : (0 : ℝ) ≤ lower := by norm_num [lower]
  have h1 : lower * lower < 5 * denominator * denominator := by decide +kernel
  have h2 : 5 * denominator * denominator < (lower + 1) * (lower + 1) := by decide +kernel
  have h1' : (lower : ℝ) * lower < 5 * denominator * denominator := by exact_mod_cast h1
  have h2' : 5 * (denominator : ℝ) * denominator < (lower + 1) * (lower + 1) := by exact_mod_cast h2
  have hs : ((denominator : ℝ) * Real.sqrt 5) ^ 2 = 5 * (denominator : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  have hn : 0 ≤ (denominator : ℝ) * Real.sqrt 5 := mul_nonneg hd.le (Real.sqrt_nonneg _)
  constructor <;> nlinarith

noncomputable def weight : ℝ := denominator * Real.sqrt 5 - lower

theorem weight_bounds : 0 ≤ weight ∧ weight ≤ 1 := by
  have h := sqrt_bounds
  unfold weight
  constructor <;> linarith

noncomputable def point (upper : Bool) (i : Fin 62) : ℝ³ :=
  WithLp.toLp 2 (fun k => (coord upper k.val i.val : ℝ) / (132 * denominator))

theorem vertex_interpolate (i : Fin 62) :
    Icosahedral.DH.vertex i = (1 - weight) • point false i + weight • point true i := by
  have hd : (denominator : ℝ) ≠ 0 := by norm_num [denominator]
  ext k
  simp [Icosahedral.DH.vertex, point, weight, coord_correct, Golden.valHom,
    Zsqrtd.toReal_apply]
  field_simp
  ring

end Icosahedral.DH.Points

end
