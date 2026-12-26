module
public import Nopert.Icosahedral.RotationData
public import Rupert.Vertices

@[expose] public section

namespace Icosahedral
open scoped Matrix

noncomputable def evalM : Matrix (Fin 3) (Fin 3) Golden →+*
    Matrix (Fin 3) (Fin 3) ℝ := Golden.valHom.mapMatrix

theorem evalM_apply (M : Matrix (Fin 3) (Fin 3) Golden) (i j : Fin 3) :
    evalM M i j = Golden.valHom (M i j) := rfl

theorem evalM_smul (c : Golden) (A : Matrix (Fin 3) (Fin 3) Golden) :
    evalM (c • A) = Golden.valHom c • evalM A := by
  ext i j
  exact Golden.valHom.map_mul c (A i j)

theorem evalM_transpose (A : Matrix (Fin 3) (Fin 3) Golden) :
    evalM Aᵀ = (evalM A)ᵀ := rfl

noncomputable def rot (i : Fin 60) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • evalM (gZ i)

theorem rot_identity : rot identityIndex = 1 := by
  simp [rot, group_identity, evalM_smul, smul_smul, Golden.valHom, Zsqrtd.toReal_apply]

theorem rot_inverse (i : Fin 60) : rot (inverseIndex i) = (rot i)ᵀ := by
  simp [rot, group_transpose, evalM_transpose, Matrix.transpose_smul]

theorem rot_generator_product (i : Fin 2) (j : Fin 60) :
    rot (generatorIndex i) * rot j = rot (stepProduct i j) := by
  simp only [rot, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, generator_product,
    evalM_smul, map_ofNat, smul_smul]
  norm_num [Golden.valHom, Zsqrtd.toReal_apply]

theorem rot_word_product (w : List (Fin 2)) (j : Fin 60) :
    rot (wordStep w identityIndex) * rot j = rot (wordStep w j) := by
  induction w with
  | nil => simp [wordStep, rot_identity]
  | cons a w ih =>
    simp only [wordStep]
    rw [← rot_generator_product, Matrix.mul_assoc, ih, rot_generator_product]

theorem rot_product (i j : Fin 60) : rot i * rot j = rot (productIndex i j) := by
  simpa only [word_complete, productIndex] using rot_word_product (word i) j

theorem rot_orthogonal (i : Fin 60) : rot i * (rot i)ᵀ = 1 := by
  simp only [rot, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← evalM_transpose, ← map_mul, group_orthogonal, evalM_smul, map_ofNat,
    map_one, smul_smul]
  norm_num

theorem rot_mem_SO3 (i : Fin 60) : rot i ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨rot_orthogonal i, ?_⟩
  simp only [rot, Matrix.det_smul, Fintype.card_fin]
  change (1 / 4 : ℝ) ^ 3 * (Golden.valHom.mapMatrix (gZ i)).det = 1
  rw [← RingHom.map_det, group_determinant]
  norm_num [Golden.valHom, Zsqrtd.toReal_apply]

end Icosahedral

end
