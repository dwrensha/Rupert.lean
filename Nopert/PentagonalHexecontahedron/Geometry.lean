module
public import Nopert.SnubDodecahedron.Geometry
public import Nopert.PentagonalHexecontahedron.Grid

/-! The three orbits of facet poles of the snub dodecahedron. We use
one pole over a general triangle, one on a threefold axis and one on a
fivefold axis. Grid.poles lists one representative for each distinct image. -/
@[expose] public section
namespace PentagonalHexecontahedron
open IcoChiral Chiral.Packed
open Icosahedral (phi rot gZ Golden evalM)
open SnubDodecahedron (xi seed seedI seed_has xi_has xiI)
open scoped Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- The third point of the triangular face through (x,y,z) and (-x,-y,z).
These explicit coordinates make the pole independent of the rotation numbering. -/
def neighbor : ℝ³ :=
  let x := seed 0
  let y := seed 1
  let z := seed 2
  !₂[((1-phi)*x-phi*y+z)/2, (phi*x-y+(1-phi)*z)/2, (x+(phi-1)*y+phi*z)/2]

theorem vertex23 : SnubDodecahedron.vertex 23 = neighbor := by
  ext k
  fin_cases k <;>
    norm_num [SnubDodecahedron.vertex, neighbor, rot, gZ, Icosahedral.groupData,
      evalM, Icosahedral.Golden.valHom, Zsqrtd.toReal_apply, RingHom.mapMatrix_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, phi] <;> ring

theorem neighbor_has (k : Fin 3) : (rotate 23 seedI k).Has (neighbor k) := by
  rw [← vertex23]
  exact rotate_has seed_has 23 k

/-- The first two points force the pole to have the form (yd,-xd,1/z).
Taking the dot product with the third point determines d. -/
def slope : ℝ :=
  let q := neighbor
  (1-q 2*xi⁻¹)*(q 0*seed 1-q 1*seed 0)⁻¹

def height : ℝ := (seed 1+phi*seed 2)⁻¹

def pole : Fin 3 → ℝ³ :=
  ![!₂[seed 1*slope,-seed 0*slope,xi⁻¹],
    !₂[2-phi,0,1],!₂[0,height,height*phi]]

def vertex (i : Fin 92) : ℝ³ := (rot (poles i).2).toEuclideanLin (pole (poles i).1)
def vertices := IcoChiral.image vertex

def slopeI : I :=
  let q := rotate 23 seedI
  (pt 1-q 2*xiI.inv)*(q 0*seedI 1-q 1*seedI 0).inv

def heightI : I := (seedI 1+phiI*seedI 2).inv

def poleI : Fin 3 → Triple :=
  ![![seedI 1*slopeI,-seedI 0*slopeI,xiI.inv],
    ![pt 2-phiI,pt 0,pt 1],![pt 0,heightI,heightI*phiI]]

theorem pole_has (i k : Fin 3) : (poleI i k).Has (pole i k) := by
  have h := neighbor_has
  have hi := xi_has.inv (by decide)
  have hd : slopeI.Has slope :=
    (one_has.sub ((h 2).mul hi)).mul
      ((((h 0).mul (seed_has 1)).sub ((h 1).mul (seed_has 0))).inv (by decide +kernel))
  have hh : heightI.Has height :=
    ((seed_has 1).add (phi_has.mul (seed_has 2))).inv (by decide +kernel)
  have hz : (pt 0).Has 0 := by simpa using pt_has 0
  fin_cases i <;> fin_cases k
  · exact (seed_has 1).mul hd
  · exact (seed_has 0).neg.mul hd
  · exact hi
  · exact two_has.sub phi_has
  · exact hz
  · exact one_has
  · exact hz
  · exact hh
  · exact hh.mul phi_has

theorem grid_valid : Valid grid := by decide +kernel

theorem close : Close grid (scaled (cloud vertex)) := by
  refine grid_close rfl (fun i => rotate (poles i).2 (poleI (poles i).1))
    (fun i => rotate_has (pole_has _) _) ?_
  decide +kernel

theorem card_vertices : vertices.card = 92 := by
  apply card_image (n:=92) (g:=grid) rfl close
  decide +kernel

/-- Twice the direction of the threefold or fivefold axis, over ℤ[√5]. -/
def axis (j : Fin 3) : Fin 3 → Golden :=
  if j = 1 then ![⟨3,-1⟩,0,2] else ![0,2,⟨1,1⟩]

def factor (j : Fin 3) := if j = 1 then (1/2:ℝ) else height/2

theorem pole_axis (j : Fin 3) (hj : j ≠ 0) : pole j =
    WithLp.toLp 2 (factor j • (Icosahedral.Golden.valHom ∘ axis j)) := by
  ext k
  fin_cases j <;> simp at hj <;> fin_cases k <;>
    norm_num [pole,axis,factor,Icosahedral.Golden.valHom,Zsqrtd.toReal_apply,phi] <;> ring

def Same (j : Fin 3) (i k : Fin 60) : Prop :=
  if j = 0 then i = k else (gZ i *ᵥ axis j) = (gZ k *ᵥ axis j)

instance (j : Fin 3) (i k : Fin 60) : Decidable (Same j i k) := by unfold Same; infer_instance

theorem same_pole {j : Fin 3} {i k : Fin 60} (h : Same j i k) :
    (rot i).toEuclideanLin (pole j) = (rot k).toEuclideanLin (pole j) := by
  unfold Same at h
  split at h
  · rw [h]
  · rename_i hj
    have e : evalM (gZ i) *ᵥ (Icosahedral.Golden.valHom ∘ axis j) =
        evalM (gZ k) *ᵥ (Icosahedral.Golden.valHom ∘ axis j) := by
      change (gZ i).map Icosahedral.Golden.valHom *ᵥ _ =
        (gZ k).map Icosahedral.Golden.valHom *ᵥ _
      funext l
      rw [← Icosahedral.Golden.valHom.map_mulVec,← Icosahedral.Golden.valHom.map_mulVec,h]
    rw [pole_axis j hj]
    simp only [rot,Matrix.toLpLin_apply,Matrix.smul_mulVec,
      Matrix.mulVec_smul,e]

def rep : Fin 3 → Fin 60 → Fin 92 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59],
    ![60, 61, 62, 63, 64, 65, 66, 67, 63, 64, 68, 69, 67, 62, 64, 70, 71, 66, 61, 63, 72, 73, 69, 60, 62, 74, 75, 68, 65, 67, 76, 73, 71, 60, 61, 77, 75, 70, 65, 66, 78, 74, 72, 68, 69, 79, 77, 76, 70, 71, 79, 78, 76, 72, 73, 79, 78, 77, 74, 75],
    ![80, 81, 82, 83, 84, 85, 83, 86, 87, 82, 86, 88, 84, 80, 87, 89, 81, 85, 87, 84, 88, 90, 82, 81, 87, 91, 85, 88, 84, 82, 90, 80, 89, 87, 83, 89, 91, 83, 86, 84, 91, 86, 90, 82, 80, 90, 91, 81, 85, 83, 91, 88, 89, 80, 81, 89, 90, 85, 88, 86]]

theorem representatives : ∀ j i, (poles (rep j i)).1 = j ∧ Same j i (poles (rep j i)).2 := by
  decide +kernel

theorem mem_vertices (X : ℝ³) :
    X ∈ vertices ↔ ∃ j i, (rot i).toEuclideanLin (pole j) = X := by
  simp only [vertices,IcoChiral.image,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨(poles k).1,(poles k).2,rfl⟩
  · rintro ⟨j,i,rfl⟩
    refine ⟨rep j i,?_⟩
    rw [vertex,(representatives j i).1,← same_pole (representatives j i).2]

theorem symmetry : Invariant vertices := invariant_orbit pole mem_vertices

end
end PentagonalHexecontahedron
end
