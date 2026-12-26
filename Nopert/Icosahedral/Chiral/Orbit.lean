module
public import Nopert.Icosahedral.Chiral.Interval
public import Nopert.Icosahedral.Chiral.Reduction

/-! Constructing an exact vertex set from one or more icosahedral
orbits. A shorter list may be used when some stabilizers are nontrivial. -/
@[expose] public section
namespace IcoChiral
open Chiral Chiral.Packed
open Icosahedral Matrix

def coord (p : V3) : Fin 3 → ℤ := ![p.1,p.2.1,p.2.2]

def fits (x : I) (k : ℤ) : Prop :=
  (k-1)*unit ≤ scale*x.lo ∧ scale*x.hi ≤ (k+1)*unit

instance (x : I) (k : ℤ) : Decidable (fits x k) := by unfold fits; infer_instance

theorem fits_bound {x : I} {k : ℤ} {y : ℝ} (hy : x.Has y) (h : fits x k) :
    |(scale:ℝ)*y-k| ≤ 1 := by
  have h1 : ((k:ℝ)-1)*unit ≤ (scale:ℝ)*x.lo := by exact_mod_cast h.1
  have h2 : (scale:ℝ)*x.hi ≤ ((k:ℝ)+1)*unit := by exact_mod_cast h.2
  have hs : 0 ≤ (scale:ℝ) := by norm_num [scale]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ posUnit <;>
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hy.1 hs,mul_le_mul_of_nonneg_left hy.2 hs]

def apart (x y : V3) : Bool :=
  decide (2 < |x.1-y.1| ∨ 2 < |x.2.1-y.2.1| ∨ 2 < |x.2.2-y.2.2|)

noncomputable section
variable {n : ℕ} [NeZero n]

def cloud (v : Fin n → ℝ³) : Cloud := fun i => v (Fin.ofNat n i)

def image (v : Fin n → ℝ³) : Finset ℝ³ := Finset.univ.image v

theorem cloud_fin (v : Fin n → ℝ³) (i : Fin n) : cloud v i = v i := by
  unfold cloud
  rw [show Fin.ofNat n (i:ℕ) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem lists_image (v : Fin n → ℝ³) : Lists n (cloud v) (image v) := by
  intro X
  simp only [image,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.isLt,cloud_fin v i⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨Fin.ofNat n i,rfl⟩

theorem grid_close {g : Grid} {v : Fin n → ℝ³} (hg : g.n = n)
    (T : Fin n → Triple) (hT : ∀ i k, (T i k).Has (v i k))
    (h : ∀ (i : Fin n) k, fits (T i k) (coord (point g i) k)) :
    Close g (scaled (cloud v)) := by
  intro i hi k
  let j : Fin n := ⟨i,hg ▸ hi⟩
  have hf := fits_bound (hT j k) (h j k)
  change |delta g (scaled (cloud v)) j k| ≤ 1
  simp only [delta,scaled,cloud_fin,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases k <;> simpa [coord,point,V,Chiral.vec,Chiral.castV] using hf

theorem card_image {g : Grid} {v : Fin n → ℝ³} (hg : g.n = n)
    (hc : Close g (scaled (cloud v)))
    (ha : ∀ i j : Fin n, i ≠ j → apart (point g i) (point g j) = true) :
    (image v).card = n := by
  have bound (i : Fin n) (k : Fin 3) :
      |(scale:ℝ)*v i k - coord (point g i) k| ≤ 1 := by
    have h := hc i (by rw [hg]; exact i.isLt) k
    simp only [delta,scaled,cloud_fin,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at h
    fin_cases k <;> simpa [coord,point,V,Chiral.vec,Chiral.castV] using h
  have inj : Function.Injective v := by
    intro i j he
    by_contra hn
    have h (k : Fin 3) : |coord (point g i) k - coord (point g j) k| ≤ 2 := by
      have h1 := abs_le.mp (bound i k)
      rw [he] at h1
      have h2 := abs_le.mp (bound j k)
      have : |(coord (point g i) k:ℝ) - coord (point g j) k| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      exact_mod_cast this
    have h' := ha i j hn
    simp only [apart,decide_eq_true_eq] at h'
    exact h'.elim (not_lt_of_ge (h 0)) (fun h' => h'.elim (not_lt_of_ge (h 1))
      (not_lt_of_ge (h 2)))
  simp [image,Finset.card_image_of_injective _ inj]

theorem invariant_orbit {S : Finset ℝ³} {m : ℕ} (seed : Fin m → ℝ³)
    (hS : ∀ X, X ∈ S ↔ ∃ j i, (rot i).toEuclideanLin (seed j) = X) : Invariant S := by
  have closed (g : Fin 60) (X : ℝ³) (hX : X ∈ S) : (rot g).toEuclideanLin X ∈ S := by
    obtain ⟨j,i,rfl⟩ := (hS X).mp hX
    apply (hS _).mpr
    refine ⟨j,productIndex g i,?_⟩
    rw [← rot_product]
    simp [Matrix.toLpLin_apply,Matrix.mulVec_mulVec]
  intro g
  ext X
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact closed _ _ hY
  · intro hX
    refine ⟨_,closed (inverseIndex g) X hX,?_⟩
    rw [rot_inverse]
    simp [Matrix.toLpLin_apply,Matrix.mulVec_mulVec,rot_orthogonal g]

end
end IcoChiral
end
