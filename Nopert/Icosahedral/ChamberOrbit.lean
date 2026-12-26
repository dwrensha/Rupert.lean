module
public import Nopert.Icosahedral.Rotations
public import Nopert.Icosahedral.Chamber

@[expose] public section

namespace Icosahedral
open scoped Matrix

theorem rot_x : rot 5 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  rw [rot, gZ_x]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalM, Golden.valHom, Zsqrtd.toReal_apply, RingHom.mapMatrix_apply]

theorem rot_y : rot 59 = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  rw [rot, gZ_y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalM, Golden.valHom, Zsqrtd.toReal_apply, RingHom.mapMatrix_apply]

theorem rot_z : rot 54 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  rw [rot, gZ_z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalM, Golden.valHom, Zsqrtd.toReal_apply, RingHom.mapMatrix_apply]

theorem rot_mirror : -rot 26 = chamberMirror := by
  rw [rot, gZ_mirror]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalM, Golden.valHom, Zsqrtd.toReal_apply, RingHom.mapMatrix_apply,
      chamberMirror] <;> ring

noncomputable def viewOrbit (n : Fin 3 → ℝ) (i : Bool × Fin 60) : Fin 3 → ℝ :=
  if i.1 then -(rot i.2 *ᵥ n) else rot i.2 *ᵥ n

theorem viewOrbit_neg_rot (n : Fin 3 → ℝ) (k : Fin 60) (i : Bool × Fin 60) :
    viewOrbit n (!i.1, productIndex k i.2) = -rot k *ᵥ viewOrbit n i := by
  rcases i with ⟨b, i⟩
  cases b <;> simp [viewOrbit, ← rot_product, Matrix.mulVec_mulVec,
    Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Every view direction has a representative in the certified chamber.
The sign corresponds to reversal of the screen's viewing direction. -/
theorem viewOrbit_meets_chamber (n : Fin 3 → ℝ) :
    ∃ i : Bool × Fin 60, InChamber (viewOrbit n i) := by
  apply exists_chamber (viewOrbit n)
  · intro i
    refine ⟨(!i.1, productIndex 5 i.2), ?_⟩
    rw [viewOrbit_neg_rot, rot_x]
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro i
    refine ⟨(!i.1, productIndex 59 i.2), ?_⟩
    rw [viewOrbit_neg_rot, rot_y]
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro i
    exact ⟨(!i.1, productIndex 26 i.2), by rw [viewOrbit_neg_rot, rot_mirror]⟩

end Icosahedral

end
