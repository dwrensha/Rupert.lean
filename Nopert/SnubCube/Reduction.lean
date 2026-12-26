module

public import Nopert.SnubCube.Symmetry
public import Nopert.Cayley.Soundness.Pose

/-! Reduction to a projective view, a short Cayley vector and two
translation coordinates. No symmetry that reverses chirality is used. -/
@[expose] public section
namespace SnubCube
open Chiral
open Matrix Cayley
open scoped Matrix RealInnerProductSpace
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def shadowAt (R : Mat) := screen R '' convexHull ℝ (vertices : Set ℝ³)

theorem reindex (R : Mat) (g : SymIndex) : shadowAt (R * symReal g) = shadowAt R := by
  have e : screen (R * symReal g) = (screen R : ℝ³ → ℝ²) ∘ (symReal g).toEuclideanLin := by
    funext v; exact screen_mul _ _ _
  unfold shadowAt
  rw [e,Set.image_comp,LinearMap.image_convexHull,vertex_image]

theorem chamber (R : Mat) (hR : R ∈ SO3) :
    ∃ g : SymIndex, ∃ p q : ℝ, 0 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧
      (R * symReal g) 2 1 = p * (R * symReal g) 2 0 ∧
      (R * symReal g) 2 2 = q * (R * symReal g) 2 0 := by
  obtain ⟨g,s,h⟩ := exists_viewAct_inChamber (R 2)
  let A := R * symReal g
  let k := if s then (-1:ℝ) else 1
  have hk : k ≠ 0 := by simp [k]; split <;> norm_num
  have e : viewAct g s (R 2) = k • A 2 := by
    funext i
    simp [viewAct,k,A,Matrix.mul_apply,mulVec,dotProduct,mul_comm]
  rw [e] at h
  obtain ⟨h1,h2,h3⟩ := h
  simp only [Pi.smul_apply,smul_eq_mul] at h1 h2 h3
  have hp : 0 < k*A 2 0 := by
    by_contra! h0
    have hz (j : Fin 3) : A 2 j = 0 := by
      have he : k*A 2 j = 0 := by
        fin_cases j
        · change k*A 2 0 = 0; linarith
        · change k*A 2 1 = 0; linarith
        · change k*A 2 2 = 0; linarith
      exact (mul_eq_zero.mp he).resolve_left hk
    have ha : A ∈ SO3 := Submonoid.mul_mem _ hR (symReal_mem_SO3 g)
    have he := congrArg (fun M : Mat => M 2 2) (SO3_mul_transpose ha)
    simp [Matrix.mul_apply,hz] at he
  refine ⟨g,k*A 2 1/(k*A 2 0),k*A 2 2/(k*A 2 0),div_nonneg h3 hp.le,
    (div_le_div_iff_of_pos_right hp).mpr h2,(div_le_one hp).mpr h1,?_,?_⟩
  all_goals
    have hn := right_ne_zero_of_mul hp.ne'
    change A 2 _ = _ * A 2 0
    field_simp

set_option maxHeartbeats 0 in
theorem short_rotation (R : Mat) (hR : R ∈ SO3) :
    ∃ g : SymIndex, ∃ x y z : ℝ, R * symReal g = cayleyMatrix x y z ∧
      |x| ≤ 27/64 ∧ |y| ≤ 27/64 ∧ |z| ≤ 27/64 := by
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ
    (fun g => trace (R * symReal g)) Finset.univ_nonempty
  let A := R * symReal g
  have h (i : SymIndex) : trace (A * symReal i) ≤ trace A := by
    unfold A; rw [Matrix.mul_assoc,symReal_mul]; exact hg _ (Finset.mem_univ _)
  have ht : 0 ≤ trace A := by
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    norm_num [symReal,symMatrix,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,Matrix.mul_apply] at h1 h2 h3 ⊢
    linarith
  obtain ⟨x,y,z,_,ha⟩ := exists_cayleyMatrix_of_trace_nonneg A
    (Submonoid.mul_mem _ hR (symReal_mem_SO3 g)) ht
  refine ⟨g,x,y,z,ha,?_⟩
  rw [ha] at h
  have hd := cayleyDenom_pos x y z
  have h1 := h 12
  have h2 := h 13
  have h3 := h 20
  have h4 := h 22
  have h5 := h 17
  have h6 := h 18
  norm_num [symReal,symMatrix,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,cayleyMatrix] at h1 h2 h3 h4 h5 h6
  field_simp at h1 h2 h3 h4 h5 h6
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (x-27/64),sq_nonneg (x+27/64),
      sq_nonneg (y-27/64),sq_nonneg (y+27/64),sq_nonneg (z-27/64),sq_nonneg (z+27/64)]

theorem strict_support {R : Mat} {X : ℝ³} (hR : R ∈ SO3) {p q : ℝ}
    (hp : R 2 1 = p*R 2 0) (hq : R 2 2 = q*R 2 0)
    (h : screen R X ∈ interior (shadowAt R)) (u v : ℝ) (hne : u ≠ 0 ∨ v ≠ 0) :
    ∃ j, score p q u v X < score p q u v (vertex j) := by
  let W := ![-u*p-v*q,u,v]
  let w := R *ᵥ W
  have hw : w 2 = 0 := by
    simp [w,W,mulVec,dotProduct,Fin.sum_univ_three,hp,hq]; ring
  have he : Rᵀ *ᵥ w = W := by unfold w; rw [mulVec_mulVec,SO3_transpose_mul hR,one_mulVec]
  let f : ℝ² →L[ℝ] ℝ := innerSL ℝ !₂[w 0,w 1]
  have hf (Y : ℝ³) : f (screen R Y) = score p q u v Y := by
    calc
      _ = w ⬝ᵥ (R *ᵥ Y.ofLp) := by
        simp [f,screen_apply,inner,Fin.sum_univ_two,dotProduct,Fin.sum_univ_three,hw,mul_comm]
      _ = W ⬝ᵥ Y.ofLp := by rw [dotProduct_mulVec,← mulVec_transpose,he]
      _ = _ := by simp [score,W,dotProduct,Fin.sum_univ_three]
  have hf0 : f ≠ 0 := by
    intro hz
    have z1 := hf !₂[0,1,0]
    have z2 := hf !₂[0,0,1]
    simp [hz,score] at z1 z2
    exact hne.elim (fun hu => hu z1.symm) (fun hv => hv z2.symm)
  by_contra! hle
  let c := score p q u v X
  have hhalf : shadowAt R ⊆ f ⁻¹' Set.Iic c := by
    rw [shadowAt, Set.image_subset_iff]
    refine convexHull_min ?_ ((convex_Iic c).is_linear_preimage (f ∘L screen R).isLinear)
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf _).trans_le (hle j)
  have hint : f '' interior (shadowAt R) ⊆ Set.Iio c := by
    rw [← interior_Iic]
    exact interior_maximal (Set.image_subset_iff.2 (interior_subset.trans hhalf))
      (f.isOpenMap_of_ne_zero hf0 _ isOpen_interior)
  exact lt_irrefl c ((hf X).symm.trans_lt (hint ⟨_,h,rfl⟩))

theorem reduction (h : IsRupertFinset vertices) :
    ∃ p q x y z : ℝ, 0 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧
      |x| ≤ 27/64 ∧ |y| ≤ 27/64 ∧ |z| ≤ 27/64 ∧ Passage p q x y z := by
  obtain ⟨I,hI,o,O,hO,h⟩ := h
  obtain ⟨g,p,q,hq0,hqp,hp1,hp,hq⟩ := chamber O hO
  let R := O * symReal g
  have hR : R ∈ SO3 := Submonoid.mul_mem _ hO (symReal_mem_SO3 g)
  obtain ⟨k,x,y,z,he,hx,hy,hz⟩ := short_rotation (Rᵀ * I)
    (Submonoid.mul_mem _ (SO3_transpose_mem hR) hI)
  have hi : I * symReal k = R * cayleyMatrix x y z := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,SO3_mul_transpose hR,Matrix.one_mul]
  let U : ℝ³ := !₂[o 0,o 1,0]
  let T := (Rᵀ).toEuclideanLin U
  have ho : screen R T = o := by
    rw [← screen_mul,SO3_mul_transpose hR]
    ext j; fin_cases j <;> simp [screen_apply,U]
  have hs : ∀ w ∈ shadowAt I, o + w ∈ interior (shadowAt O) := by
    rintro _ ⟨a,ha,rfl⟩
    have hm := h (show o + proj_xy (I.toEuclideanLin a) ∈ _ from ⟨a,ha,rfl⟩)
    simpa [shadowAt,screen,Set.image,proj_xy_eq_proj_xyL] using hm
  rw [← reindex I k, hi, ← reindex O g] at hs
  refine ⟨p,q,x,y,z,hq0,hqp,hp1,hx,hy,hz,T 1-p*T 0,T 2-q*T 0,?_⟩
  intro i u v hn
  have hm : screen R (T + (cayleyMatrix x y z).toEuclideanLin (vertex i)) ∈
      interior (shadowAt R) := by
    rw [map_add,ho,← screen_mul]
    exact hs _ ⟨_,subset_convexHull ℝ _ (show vertex i ∈ vertices by simp [vertices]),rfl⟩
  obtain ⟨j,hj⟩ := strict_support hR hp hq hm u v hn
  refine ⟨j,?_⟩
  simp only [score,PiLp.add_apply] at hj ⊢
  linarith

end
end SnubCube
end
