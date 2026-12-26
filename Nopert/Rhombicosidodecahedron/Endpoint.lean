module
public import Nopert.Rhombicosidodecahedron.EndpointData
public import Nopert.Rhombicosidodecahedron.Geometry
public import Nopert.Icosahedral.Endpoint

@[expose] public section

namespace Icosahedral.RID.Endpoint
open Icosahedral.Endpoint
open scoped Matrix

theorem coord_correct : ∀ (upper : Bool) (i : Fin 60) (k : Fin 3),
    coord upper k.val i.val = (vZ i k).re * denominator +
      (vZ i k).im * (lower + if upper then 1 else 0) := by
  decide +kernel

theorem coord_bound : ∀ (upper : Bool) (i : Fin 60) (k : Fin 3),
    (coord upper k.val i.val).natAbs < 2^161 := by decide +kernel

noncomputable def point (upper : Bool) (i : Fin 60) : ℝ³ :=
  WithLp.toLp 2 (fun k => (coord upper k.val i.val : ℝ) / (80 * denominator))

theorem vertex_interpolate (i : Fin 60) :
    Icosahedral.RID.vertex i = (1 - weight) • point false i + weight • point true i := by
  have hd : (denominator : ℝ) ≠ 0 := by norm_num [denominator]
  ext k
  simp [Icosahedral.RID.vertex, point, weight, coord_correct, Golden.valHom,
    Zsqrtd.toReal_apply]
  field_simp
  ring

end Icosahedral.RID.Endpoint

end
