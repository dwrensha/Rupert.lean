module
public import Nopert.SnubCube.Geometry

/- Octahedral group data and chamber argument adapted from
NopertTriakisTetrahedron (Apache-2.0). All 24 rotations preserve this orbit. -/
@[expose] public section
namespace SnubCube
open Chiral
open scoped Matrix

abbrev SymIndex := Fin 24

def symMatrix : SymIndex → Matrix (Fin 3) (Fin 3) ℚ := ![
  !![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1, 0; 0, 0, -1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
  !![0, 1, 0; 0, 0, 1; 1, 0, 0],
  !![0, 1, 0; 0, 0, -1; -1, 0, 0],
  !![0, -1, 0; 0, 0, 1; -1, 0, 0],
  !![0, -1, 0; 0, 0, -1; 1, 0, 0],
  !![0, 0, 1; 1, 0, 0; 0, 1, 0],
  !![0, 0, 1; -1, 0, 0; 0, -1, 0],
  !![0, 0, -1; 1, 0, 0; 0, -1, 0],
  !![0, 0, -1; -1, 0, 0; 0, 1, 0],
  !![1, 0, 0; 0, 0, 1; 0, -1, 0],
  !![1, 0, 0; 0, 0, -1; 0, 1, 0],
  !![-1, 0, 0; 0, 0, 1; 0, 1, 0],
  !![-1, 0, 0; 0, 0, -1; 0, -1, 0],
  !![0, 1, 0; 1, 0, 0; 0, 0, -1],
  !![0, 1, 0; -1, 0, 0; 0, 0, 1],
  !![0, -1, 0; 1, 0, 0; 0, 0, 1],
  !![0, -1, 0; -1, 0, 0; 0, 0, -1],
  !![0, 0, 1; 0, 1, 0; -1, 0, 0],
  !![0, 0, 1; 0, -1, 0; 1, 0, 0],
  !![0, 0, -1; 0, 1, 0; 1, 0, 0],
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]]

def symMul : SymIndex → SymIndex → SymIndex := ![
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22],
  ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21],
  ![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20],
  ![4, 7, 5, 6, 8, 11, 9, 10, 0, 3, 1, 2, 21, 22, 20, 23, 13, 14, 12, 15, 17, 18, 16, 19],
  ![5, 6, 4, 7, 9, 10, 8, 11, 1, 2, 0, 3, 20, 23, 21, 22, 12, 15, 13, 14, 16, 19, 17, 18],
  ![6, 5, 7, 4, 10, 9, 11, 8, 2, 1, 3, 0, 23, 20, 22, 21, 15, 12, 14, 13, 19, 16, 18, 17],
  ![7, 4, 6, 5, 11, 8, 10, 9, 3, 0, 2, 1, 22, 21, 23, 20, 14, 13, 15, 12, 18, 17, 19, 16],
  ![8, 10, 11, 9, 0, 2, 3, 1, 4, 6, 7, 5, 18, 16, 17, 19, 22, 20, 21, 23, 14, 12, 13, 15],
  ![9, 11, 10, 8, 1, 3, 2, 0, 5, 7, 6, 4, 19, 17, 16, 18, 23, 21, 20, 22, 15, 13, 12, 14],
  ![10, 8, 9, 11, 2, 0, 1, 3, 6, 4, 5, 7, 16, 18, 19, 17, 20, 22, 23, 21, 12, 14, 15, 13],
  ![11, 9, 8, 10, 3, 1, 0, 2, 7, 5, 4, 6, 17, 19, 18, 16, 21, 23, 22, 20, 13, 15, 14, 12],
  ![12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11],
  ![13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10],
  ![14, 15, 13, 12, 18, 19, 17, 16, 22, 23, 21, 20, 3, 2, 0, 1, 7, 6, 4, 5, 11, 10, 8, 9],
  ![15, 14, 12, 13, 19, 18, 16, 17, 23, 22, 20, 21, 2, 3, 1, 0, 6, 7, 5, 4, 10, 11, 9, 8],
  ![16, 18, 17, 19, 20, 22, 21, 23, 12, 14, 13, 15, 8, 10, 9, 11, 0, 2, 1, 3, 4, 6, 5, 7],
  ![17, 19, 16, 18, 21, 23, 20, 22, 13, 15, 12, 14, 9, 11, 8, 10, 1, 3, 0, 2, 5, 7, 4, 6],
  ![18, 16, 19, 17, 22, 20, 23, 21, 14, 12, 15, 13, 10, 8, 11, 9, 2, 0, 3, 1, 6, 4, 7, 5],
  ![19, 17, 18, 16, 23, 21, 22, 20, 15, 13, 14, 12, 11, 9, 10, 8, 3, 1, 2, 0, 7, 5, 6, 4],
  ![20, 23, 22, 21, 12, 15, 14, 13, 16, 19, 18, 17, 6, 5, 4, 7, 10, 9, 8, 11, 2, 1, 0, 3],
  ![21, 22, 23, 20, 13, 14, 15, 12, 17, 18, 19, 16, 7, 4, 5, 6, 11, 8, 9, 10, 3, 0, 1, 2],
  ![22, 21, 20, 23, 14, 13, 12, 15, 18, 17, 16, 19, 4, 7, 6, 5, 8, 11, 10, 9, 0, 3, 2, 1],
  ![23, 20, 21, 22, 15, 12, 13, 14, 19, 16, 17, 18, 5, 6, 7, 4, 9, 10, 11, 8, 1, 2, 3, 0]]

theorem symMatrix_mul :
    ∀ g h, symMatrix g * symMatrix h = symMatrix (symMul g h) := by
  decide +kernel

theorem symMatrix_mul_transpose :
    ∀ g, symMatrix g * (symMatrix g)ᵀ = 1 := by
  decide +kernel

theorem symMatrix_det (g : SymIndex) : (symMatrix g).det = 1 := by
  rw [Matrix.det_fin_three]
  revert g
  decide +kernel

noncomputable def symReal (g : SymIndex) : Matrix (Fin 3) (Fin 3) ℝ :=
  (symMatrix g).map (Rat.castHom ℝ)

theorem symReal_mul (g h : SymIndex) :
    symReal g * symReal h = symReal (symMul g h) := by
  rw [symReal, symReal, ← Matrix.map_mul, symMatrix_mul]
  rfl

theorem symReal_mem_SO3 (g : SymIndex) :
    symReal g ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [symReal, ← Matrix.transpose_map, ← Matrix.map_mul,
      symMatrix_mul_transpose, Matrix.map_one _ (map_zero _) (map_one _)]
  · change ((Rat.castHom ℝ).mapMatrix (symMatrix g)).det = 1
    rw [← RingHom.map_det, symMatrix_det, map_one]

abbrev screenHalfTurn : SymIndex := 3

theorem symReal_screenHalfTurn :
    symReal screenHalfTurn = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  have h : symMatrix screenHalfTurn = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symReal, h]

/-- The (unnormalized) chamber of outer viewing directions. -/
def InChamber (w : Fin 3 → ℝ) : Prop :=
  w 1 ≤ w 0 ∧ w 2 ≤ w 1 ∧ 0 ≤ w 2

/-- The signed transposed action on views: `w ↦ σ • gᵀ w`. -/
noncomputable def viewAct (g : SymIndex) (s : Bool) (w : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  (if s then -1 else 1 : ℝ) • ((symReal g)ᵀ *ᵥ w)

theorem viewAct_symMul (g k : SymIndex) (s t : Bool) (w : Fin 3 → ℝ) :
    viewAct (symMul g k) (s ^^ t) w = viewAct k t (viewAct g s w) := by
  simp only [viewAct, ← symReal_mul, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul]
  congr 1
  cases s <;> cases t <;> norm_num

private def chamberScore (w : Fin 3 → ℝ) : ℝ := 3 * w 0 + 2 * w 1 + w 2

private theorem symReal_19 :
    symReal 19 = !![0, -1, 0; -1, 0, 0; 0, 0, -1] := by
  have h : symMatrix 19 = !![0, -1, 0; -1, 0, 0; 0, 0, -1] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symReal, h]

private theorem symReal_15 :
    symReal 15 = !![-1, 0, 0; 0, 0, -1; 0, -1, 0] := by
  have h : symMatrix 15 = !![-1, 0, 0; 0, 0, -1; 0, -1, 0] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symReal, h]

theorem exists_viewAct_inChamber (w : Fin 3 → ℝ) :
    ∃ g : SymIndex, ∃ s : Bool, InChamber (viewAct g s w) := by
  obtain ⟨⟨g, s⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun gs : SymIndex × Bool => chamberScore (viewAct gs.1 gs.2 w))
    Finset.univ_nonempty
  refine ⟨g, s, ?_⟩
  set u := viewAct g s w
  have hcmp : ∀ k : SymIndex, chamberScore (viewAct k true u) ≤
      chamberScore u := by
    intro k
    rw [← viewAct_symMul]
    exact hmax (symMul g k, s ^^ true) (Finset.mem_univ _)
  have h19 := hcmp 19
  have h15 := hcmp 15
  have h3 := hcmp screenHalfTurn
  simp only [viewAct, symReal_19, symReal_15, symReal_screenHalfTurn,
    chamberScore, ite_true] at h19 h15 h3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h19 h15 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith


/-- Reindex the rotation table in the coordinate order of `FD.orbit`. -/
def slot : SymIndex → Fin 24 :=
  ![0,1,2,3,13,12,15,14,18,19,16,17,5,4,7,6,8,9,10,11,22,23,20,21]

set_option maxHeartbeats 0 in
theorem vertex_slot (i : SymIndex) : vertex (slot i) =
    (symReal i).toEuclideanLin (vertex 0) := by
  ext k
  fin_cases i <;> fin_cases k <;>
    norm_num [vertex,slot,FD.orbit,vec,List.getD,symReal,symMatrix,
      Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem vertex_image (g : SymIndex) :
    (symReal g).toEuclideanLin '' (vertices : Set ℝ³) = (vertices : Set ℝ³) := by
  have hs : Function.Surjective slot := by unfold Function.Surjective; decide +kernel
  have hg : ∀ g : SymIndex, Function.Surjective (symMul g) := by
    unfold Function.Surjective
    decide +kernel
  have e (i : SymIndex) : (symReal g).toEuclideanLin (vertex (slot i)) =
      vertex (slot (symMul g i)) := by
    rw [vertex_slot, vertex_slot (symMul g i), ← symReal_mul]
    simp [Matrix.toLpLin_apply,Matrix.mulVec_mulVec]
  simp only [vertices,Finset.coe_image,Finset.coe_univ,Set.image_univ]
  ext w
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨k,rfl⟩ := hs i
    exact ⟨_,(e k).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := hs i
    obtain ⟨j,rfl⟩ := hg g k
    exact ⟨_,⟨_,rfl⟩,e j⟩

end SnubCube
end
