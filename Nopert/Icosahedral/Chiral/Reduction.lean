module
public import Nopert.Icosahedral.Chiral.Cell
public import Nopert.Cayley.Soundness.Pose

/-! A translated passage implies the balanced support inequalities
in the reduced chamber. No central symmetry or reflection is used. -/
@[expose] public section
namespace IcoChiral
open Chiral Chiral.Packed
open Cayley Matrix Icosahedral
open scoped Matrix RealInnerProductSpace
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def Invariant (S : Finset ℝ³) : Prop :=
  ∀ i, (rot i).toEuclideanLin '' (S : Set ℝ³) = S

def Lists (n : ℕ) (V : Cloud) (S : Finset ℝ³) : Prop :=
  ∀ X : ℝ³, X ∈ S ↔ ∃ i < n, V i = X

def scaled (v : Cloud) : Cloud := fun i => (scale:ℝ) • v i

def shadow (S : Finset ℝ³) (R : Mat) := screen R '' convexHull ℝ (S : Set ℝ³)

theorem reindex {S : Finset ℝ³} (hs : Invariant S) (R : Mat) (g : Fin 60) :
    shadow S (R * rot g) = shadow S R := by
  have e : screen (R * rot g) = (screen R : ℝ³ → ℝ²) ∘ (rot g).toEuclideanLin := by
    funext v; exact screen_mul _ _ _
  unfold shadow
  rw [e,Set.image_comp,LinearMap.image_convexHull,hs]

private theorem cycle : rot 14 = !![0,0,1; 1,0,0; 0,1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rot,gZ,groupData,evalM,Golden.valHom,Zsqrtd.toReal_apply,RingHom.mapMatrix_apply]

private theorem view_chamber (R : Mat) (hR : R ∈ SO3) :
    ∃ g : Fin 60, ∃ p q : ℝ, Chamber p q ∧
      (R * rot g) 2 1 = p * (R * rot g) 2 0 ∧
      (R * rot g) 2 2 = q * (R * rot g) 2 0 := by
  obtain ⟨⟨s,i⟩,hh⟩ := viewOrbit_meets_chamber (R 2)
  let g := productIndex (inverseIndex i) (inverseIndex 14)
  let A := R * rot g
  let k := if s then (-1:ℝ) else 1
  have hk : k ≠ 0 := by unfold k; split <;> norm_num
  have he : viewOrbit (R 2) (s,i) = ![k*A 2 1,k*A 2 2,k*A 2 0] := by
    have ea : A = (R * (rot i)ᵀ) * (rot 14)ᵀ := by
      unfold A g; rw [← rot_product,rot_inverse,rot_inverse,Matrix.mul_assoc]
    rw [ea,cycle]
    funext j
    fin_cases j <;> cases s <;>
      simp [viewOrbit,k,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  rw [he] at hh
  obtain ⟨ha,hb,hc⟩ := hh
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at ha hb hc
  change _ ≤ k * A 2 0 at hc
  have hl := phi_interval.1
  have hq := mul_le_mul_of_nonneg_right hl hb
  have hp := mul_le_mul_of_nonneg_right (show 261803/100000 ≤ phi^2 by linarith [phi_sq]) ha
  have h0 : 0 < k*A 2 0 := by
    by_contra! hn
    have hz (j : Fin 3) : A 2 j = 0 := by
      have h : k*A 2 j = 0 := by
        fin_cases j
        · change k*A 2 0 = 0; linarith
        · change k*A 2 1 = 0; linarith
        · change k*A 2 2 = 0; linarith
      exact (mul_eq_zero.mp h).resolve_left hk
    have hA : A ∈ SO3 := Submonoid.mul_mem _ hR (rot_mem_SO3 g)
    have h := congrArg (fun M : Mat => M 2 2) (SO3_mul_transpose hA)
    simp [Matrix.mul_apply,hz] at h
  refine ⟨g,k*A 2 1/(k*A 2 0),k*A 2 2/(k*A 2 0),
    ⟨div_nonneg ha h0.le,div_nonneg hb h0.le,?_⟩,?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h0]
    linarith
  all_goals
    have hn := right_ne_zero_of_mul h0.ne'
    change A 2 _ = _ * A 2 0
    field_simp

private theorem short (Q : Mat) (hQ : Q ∈ SO3) :
    ∃ g : Fin 60, ∃ x y z : ℝ, Q * rot g = cayleyMatrix x y z ∧ Cell ![x,y,z] := by
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ
    (fun g => trace (Q * rot g)) Finset.univ_nonempty
  have h (i : Fin 60) : trace (Q * rot g * rot i) ≤ trace (Q * rot g) := by
    rw [Matrix.mul_assoc,rot_product]; exact hg _ (Finset.mem_univ _)
  obtain ⟨r,he,_⟩ := maximal_trace_cayley (Q * rot g)
    (Submonoid.mul_mem _ hQ (rot_mem_SO3 g)) h
  rw [he] at h
  exact ⟨g,r 0,r 1,r 2,he,in_cell _ _ _ h⟩

private theorem strict_support {S : Finset ℝ³} {cloud : Cloud} {n : ℕ} (hv : Lists n cloud S) {R : Mat} {X : ℝ³} (hR : R ∈ SO3) {p q : ℝ}
    (hp : R 2 1 = p*R 2 0) (hq : R 2 2 = q*R 2 0)
    (h : screen R X ∈ interior (shadow S R)) (u v : ℝ) (hne : u ≠ 0 ∨ v ≠ 0) :
    ∃ j < n, score p q u v X < score p q u v (cloud j) := by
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
  have hhalf : shadow S R ⊆ f ⁻¹' Set.Iic c := by
    rw [shadow, Set.image_subset_iff]
    refine convexHull_min ?_ ((convex_Iic c).is_linear_preimage (f ∘L screen R).isLinear)
    intro y hy
    obtain ⟨j,hj,rfl⟩ := (hv y).mp hy
    exact (hf _).trans_le (hle j hj)
  have hint : f '' interior (shadow S R) ⊆ Set.Iio c := by
    rw [← interior_Iic]
    exact interior_maximal (Set.image_subset_iff.2 (interior_subset.trans hhalf))
      (f.isOpenMap_of_ne_zero hf0 _ isOpen_interior)
  exact lt_irrefl c ((hf X).symm.trans_lt (hint ⟨_,h,rfl⟩))

theorem reduction {S : Finset ℝ³} {v : Cloud} {n : ℕ}
    (hsym : Invariant S) (hv : Lists n v S) (h : IsRupertFinset S) :
    ∃ p q x y z : ℝ, Chamber p q ∧ Cell ![x,y,z] ∧ Passage n (scaled v) p q x y z := by
  obtain ⟨I,hI,o,O,hO,h⟩ := h
  obtain ⟨g,p,q,hc,hp,hq⟩ := view_chamber O hO
  let R := O * rot g
  have hR : R ∈ SO3 := Submonoid.mul_mem _ hO (rot_mem_SO3 g)
  obtain ⟨k,x,y,z,he,hr⟩ := short (Rᵀ * I)
    (Submonoid.mul_mem _ (SO3_transpose_mem hR) hI)
  have hi : I * rot k = R * cayleyMatrix x y z := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,SO3_mul_transpose hR,Matrix.one_mul]
  let U : ℝ³ := !₂[o 0,o 1,0]
  let T := (Rᵀ).toEuclideanLin U
  have ho : screen R T = o := by
    rw [← screen_mul,SO3_mul_transpose hR]
    ext j; fin_cases j <;> simp [screen_apply,U]
  have hs : ∀ w ∈ shadow S I, o + w ∈ interior (shadow S O) := by
    rintro _ ⟨a,ha,rfl⟩
    have hm := h (show o + proj_xy (I.toEuclideanLin a) ∈ _ from ⟨a,ha,rfl⟩)
    simpa [shadow,screen,Set.image,proj_xy_eq_proj_xyL] using hm
  rw [← reindex hsym I k, hi, ← reindex hsym O g] at hs
  refine ⟨p,q,x,y,z,hc,hr,scale*(T 1-p*T 0),scale*(T 2-q*T 0),?_⟩
  intro i hi u w hn
  have hm : screen R (T + (cayleyMatrix x y z).toEuclideanLin (v i)) ∈
      interior (shadow S R) := by
    rw [map_add,ho,← screen_mul]
    exact hs _ ⟨_,subset_convexHull ℝ _ ((hv _).mpr ⟨i,hi,rfl⟩),rfl⟩
  obtain ⟨j,hj,hle⟩ := strict_support hv hR hp hq hm u w hn
  refine ⟨j,hj,?_⟩
  have hpos : (0:ℝ) < scale := by norm_num [scale]
  have hlt := mul_lt_mul_of_pos_left hle hpos
  simp only [scaled,map_smul,score,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hlt ⊢
  linarith only [hlt]

theorem exclude {S : Finset ℝ³} {v : Cloud} {g : Grid}
    (hsym : Invariant S) (hv : Lists g.n v S)
    (hg : Valid g) (hc : Close g (scaled v)) (roots : ∀ f < 6, Checked g (root f)) :
    ¬ IsRupertFinset S := by
  intro h
  obtain ⟨_,_,_,_,_,hp,hr,pass⟩ := reduction hsym hv h
  exact no_passage hg hc roots hp hr pass

end
end IcoChiral
end
