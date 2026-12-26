module
public import Nopert.DeltoidalHexecontahedron.Geometry

@[expose] public section
namespace Icosahedral.DH
open Matrix
open scoped Matrix
noncomputable section

/-- McCooey's generators for the deltoidal hexecontahedron. -/
def seeds : Fin 5 → Fin 3 → ℝ :=
  let r := Real.sqrt 5
  ![![0,0,r], ![0,(15+r)/22,(25+9*r)/22], ![(5+r)/6,0,(5+3*r)/6],
    ![(5-r)/4,r/2,(5+r)/4], ![(5+4*r)/11,(5+4*r)/11,(5+4*r)/11]]

abbrev Index := Fin 5 × Fin 3 × Fin 8

def signedCycle {R : Type} [Neg R] (v : Fin 5 → Fin 3 → R) (i : Index) (j : Fin 3) :=
  let z := v i.1 (i.2.1 + j)
  if i.2.2.val.testBit j.val then -z else z

def standardPoint (i : Index) : ℝ³ := WithLp.toLp 2 (signedCycle seeds i)

def deltoidalHexecontahedron : Finset ℝ³ := Finset.univ.image standardPoint

/- The symmetry tables use the same axes as the chamber reduction. Swap x and y
and negate z to return to the standard frame by a proper rotation. -/
private def changeAxes : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0;1,0,0;0,0,-1]

private theorem proper : changeAxes ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [changeAxes,Matrix.mul_apply,Fin.sum_univ_three]
  · norm_num [changeAxes,Matrix.det_fin_three]

private def scaled : Fin 5 → Fin 3 → Golden :=
  ![![0,0,⟨0,132⟩], ![0,⟨90,6⟩,⟨150,54⟩], ![⟨110,22⟩,0,⟨110,66⟩],
    ![⟨165,-33⟩,⟨0,66⟩,⟨165,33⟩], ![⟨60,48⟩,⟨60,48⟩,⟨60,48⟩]]

private def oriented (j : Fin 62) := ![vZ j 1,vZ j 0,-vZ j 2]

set_option maxHeartbeats 0 in
private theorem catalogue :
    (∀ j : Fin 62, ∃ i : Index, oriented j = signedCycle scaled i) ∧
    (∀ i : Index, ∃ j : Fin 62, oriented j = signedCycle scaled i) := by
  decide +kernel

private theorem eval_scaled (i : Fin 5) (j : Fin 3) : Golden.valHom (scaled i j)/132 = seeds i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [scaled,seeds,Golden.valHom,Zsqrtd.toReal_apply] <;> ring

private theorem match_point (j : Fin 62) (i : Index) (eq : oriented j = signedCycle scaled i) :
    changeAxes.toEuclideanLin (vertex j) = standardPoint i := by
  have he : changeAxes.toEuclideanLin (vertex j) =
      WithLp.toLp 2 (fun k => Golden.valHom (oriented j k)/132) := by
    ext k
    fin_cases k <;>
      simp [vertex,oriented,changeAxes,Matrix.toLpLin_apply,neg_div,dotProduct,Fin.sum_univ_three]
  rw [he,eq]
  ext k
  change Golden.valHom (signedCycle scaled i k)/132 = signedCycle seeds i k
  unfold signedCycle
  dsimp only
  split <;> simp [neg_div,eval_scaled]

private theorem axes_image : changeAxes.toEuclideanLin '' (vertices : Set ℝ³) = (deltoidalHexecontahedron : Set ℝ³) := by
  rw [vertices_coe,deltoidalHexecontahedron,Finset.coe_image,Finset.coe_univ,Set.image_univ]
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    obtain ⟨i,h⟩ := catalogue.1 j
    exact ⟨i,(match_point j i h).symm⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,h⟩ := catalogue.2 i
    exact ⟨_,⟨j,rfl⟩,match_point j i h⟩

/-- Independent signs produce duplicate points when a coordinate vanishes. -/
theorem card_deltoidalHexecontahedron : deltoidalHexecontahedron.card = 62 := by
  have sep : ∀ i j, vZ i = vZ j → i = j := by decide +kernel
  have field : Function.Injective Golden.valHom := by
    apply Zsqrtd.toReal_injective
    intro n eq
    have h : -2 ≤ n ∧ n ≤ 2 := by
      constructor <;> by_contra! he <;> nlinarith
    obtain ⟨_,_⟩ := h
    interval_cases n <;> norm_num at eq
  have inj : Function.Injective vertex := by
    intro i j eq
    apply sep
    funext k
    apply field
    have h := congrArg (fun p : ℝ³ => p k) eq
    change Golden.valHom (vZ i k)/132 = Golden.valHom (vZ j k)/132 at h
    linarith
  have rotInj : Function.Injective changeAxes.toEuclideanLin := by
    have hu : IsUnit changeAxes := by
      rw [Matrix.isUnit_iff_isUnit_det,(Matrix.mem_specialOrthogonalGroup_iff.mp proper).2]
      exact isUnit_one
    intro x y eq
    exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.mpr hu
      (congrArg WithLp.ofLp eq))
  have h : deltoidalHexecontahedron = vertices.image changeAxes.toEuclideanLin := by
    apply Finset.coe_injective
    rw [Finset.coe_image,axes_image]
  rw [h,Finset.card_image_of_injective _ rotInj,vertices,Finset.card_image_of_injective _ inj]
  simp

theorem centrally_symmetric : PointSym (deltoidalHexecontahedron : Set ℝ³) := by
  rw [← axes_image,vertices_coe]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨_,⟨negativeIndex i,rfl⟩,by rw [vertex_antipode,map_neg]⟩

theorem standard_of_table (h : ¬ IsRupertFinset vertices) : ¬ IsRupertFinset deltoidalHexecontahedron := by
  rintro ⟨I,hI,t,O,hO,inc⟩
  apply h
  refine ⟨I * changeAxes,Submonoid.mul_mem _ hI proper,t,
    O * changeAxes,Submonoid.mul_mem _ hO proper,?_⟩
  have eq : convexHull ℝ (deltoidalHexecontahedron : Set ℝ³) =
      changeAxes.toEuclideanLin '' convexHull ℝ (vertices : Set ℝ³) := by
    rw [LinearMap.image_convexHull,axes_image]
  dsimp only at inc ⊢
  rw [eq] at inc
  simpa only [Set.mem_image,Set.mem_ofPred_eq,exists_exists_and_eq_and,
    Matrix.toLpLin_apply,Matrix.mulVec_mulVec,WithLp.ofLp_toLp] using inc

end
end Icosahedral.DH
end
