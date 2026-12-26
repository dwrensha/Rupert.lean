module

public import Nopert.DeltoidalHexecontahedron.Geometry
public import Nopert.Icosahedral.Shadow
public import Nopert.Cayley.Soundness.Moves
public import Nopert.Cayley.Soundness.Pose

@[expose] public section

namespace Icosahedral.DH
open Noperthedron Real
open Cayley (RxPi RxPi_mem_SO3 ZR screen screen_mul screen_apply)
open scoped Matrix

noncomputable abbrev shadow := Polyhedron.shadow vertex
def RupPair (Ro Ri : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  shadow Ri ⊆ interior (shadow Ro)

/-- An orthogonal matrix whose third row is `±e_z` can be applied to both rotations of a
Rupert pair. -/
theorem rupPair_left {Ro Ri L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h20 : L 2 0 = 0) (h21 : L 2 1 = 0)
    (h : RupPair Ro Ri) : RupPair (L * Ro) (L * Ri) := by
  obtain ⟨e, he⟩ := Cayley.exists_screen_isometry hL h20 h21
  have hsh (R : Matrix (Fin 3) (Fin 3) ℝ) : shadow (L * R) = e '' shadow R := by
    show Polyhedron.shadow vertex (L * R) = e '' Polyhedron.shadow vertex R
    rw [Polyhedron.shadow, Polyhedron.shadow, Set.image_image]
    exact Set.image_congr fun x _ => he R x
  rw [RupPair, hsh, hsh]
  exact (Set.image_mono h).trans (e.toHomeomorph.image_interior _).subset

/-- Two rotations with the same view (third row) differ by a left factor that fixes the
z-axis. -/
theorem rupPair_of_row2_eq {Ro Ri S : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ SO3) (hS : S ∈ SO3)
    (hrow : ∀ j, S 2 j = Ro 2 j) (h : RupPair Ro Ri) : RupPair S (S * Roᵀ * Ri) := by
  have hL := Submonoid.mul_mem _ hS (Cayley.SO3_transpose_mem hRo)
  have hrow2 : ∀ j, (S * Roᵀ) 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := by
    intro j
    rw [← Cayley.SO3_mul_transpose hRo]
    simp [Matrix.mul_apply, Fin.sum_univ_three, hrow]
  have h' := rupPair_left (Matrix.mem_specialOrthogonalGroup_iff.mp hL).1 (hrow2 0) (hrow2 1) h
  rwa [Matrix.mul_assoc, Cayley.SO3_transpose_mul hRo, Matrix.mul_one] at h'

theorem rupPair_RxPi {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ} (h : RupPair Ro Ri) :
    RupPair (RxPi * Ro) (RxPi * Ri) :=
  rupPair_left (Matrix.mem_specialOrthogonalGroup_iff.mp RxPi_mem_SO3).1 (by simp [RxPi])
    (by simp [RxPi]) h

theorem shadow_mul_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 60) :
    shadow (R * rot i) = shadow R := by
  change screen (R * rot i) '' hull = screen R '' hull
  conv_rhs => rw [← rot_hull i]
  rw [Set.image_image]
  exact Set.image_congr fun p _ => screen_mul R (rot i) p

theorem shadow_halfturn (R : Matrix (Fin 3) (Fin 3) ℝ) : shadow (ZR * R) = shadow R := by
  have hneg : ∀ p : ℝ³, screen (ZR * R) p = -screen R p := by
    intro p
    rw [screen_mul, screen_apply]
    ext i; fin_cases i <;> simp [screen_apply, ZR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  show Polyhedron.shadow vertex (ZR * R) = Polyhedron.shadow vertex R
  rw [← neg_image_eq_if_pointsym _ (Polyhedron.shadow_pointSym vertex hull_pointSym R),
    Polyhedron.shadow, Polyhedron.shadow, Set.image_image]
  exact Set.image_congr fun p _ => hneg p

theorem rupPair_inner_rot {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ} (i : Fin 60)
    (h : RupPair Ro Ri) : RupPair Ro (Ri * rot i) := by
  unfold RupPair at *
  rwa [shadow_mul_rot]

theorem rupPair_outer_rot {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ} (i : Fin 60)
    (h : RupPair Ro Ri) : RupPair (Ro * rot i) Ri := by
  unfold RupPair at *
  rwa [shadow_mul_rot]

theorem rupPair_inner_halfturn {Ro Ri : Matrix (Fin 3) (Fin 3) ℝ}
    (h : RupPair Ro Ri) : RupPair Ro (ZR * Ri) := by
  unfold RupPair at *
  rwa [shadow_halfturn]

end Icosahedral.DH

end
