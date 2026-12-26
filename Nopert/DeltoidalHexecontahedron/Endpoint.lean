module

public import Nopert.DeltoidalHexecontahedron.Points
public import Nopert.DeltoidalHexecontahedron.Geometry
public import Nopert.Icosahedral.Endpoint

@[expose] public section

namespace Icosahedral.DH.Points
open Icosahedral.Endpoint

theorem coord_correct : ∀ (upper : Bool) (i : Fin 62) (k : Fin 3),
    coord upper k.val i.val = (vZ i k).re * denominator +
      (vZ i k).im * (lower + if upper then 1 else 0) := by
  decide +kernel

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
