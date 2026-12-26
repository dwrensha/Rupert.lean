module
public import Nopert.Icosahedral.GroupEndpointData
public import Nopert.Icosahedral.Endpoint
public import Nopert.Icosahedral.Rotations
public import Nopert.Cayley.Soundness.KDomPoly
@[expose] public section
namespace Icosahedral.Endpoint
open Cayley.Pack
open scoped Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem groupCoord_correct : ∀ (upper : Bool) (i : Fin 60) (j k : Fin 3),
    groupCoord upper i.val (3*j.val+k.val) = (gZ i k j).re * denominator +
      (gZ i k j).im * (lower + if upper then 1 else 0) := by
  decide +kernel

noncomputable def rotation (upper : Bool) (i : Fin 60) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (4 * (denominator : ℝ))) • (imat (groupTranspose upper i.val))ᵀ

theorem rotation_apply (upper : Bool) (i : Fin 60) (j k : Fin 3) :
    rotation upper i j k =
      ((gZ i j k).re * (denominator : ℝ) + (gZ i j k).im *
        (lower + if upper then 1 else 0)) / (4 * denominator) := by
  have he := groupCoord_correct upper i k j
  fin_cases j <;> fin_cases k <;>
    simp [rotation, imat, groupTranspose]
    <;> norm_num at he <;> rw [he] <;> push_cast <;> ring

theorem rotation_interpolate (i : Fin 60) :
    rot i = (1 - weight) • rotation false i + weight • rotation true i := by
  have hd : (denominator : ℝ) ≠ 0 := by norm_num [denominator]
  ext j k
  simp [Matrix.smul_apply, rotation_apply, rot, evalM, weight, Golden.valHom, Zsqrtd.toReal_apply]
  field_simp
  ring

end Icosahedral.Endpoint
end
