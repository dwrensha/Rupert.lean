module
public import Nopert.SnubCube.Global
public import Nopert.SnubCube.Leaf
public import Nopert.Chiral.Leaf

/-! The packed support test only requires a cloud of vertices with certified
coordinate error. The snub cube's own symmetry reduction supplies the poses. -/
@[expose] public section
namespace SnubCube.FD
open Chiral
noncomputable section

theorem grid_valid : Chiral.Packed.Valid grid := Chiral.Packed.Valid.ofList (by decide)

def scaledVertex (i : ℕ) : ℝ³ := (10^16 : ℝ) • actual i

theorem grid_close : Chiral.Packed.Close grid scaledVertex := by
  obtain ⟨l,h⟩ := tribonacci_fine_enclosure
  have ht : |10^16*tribonacci - 18392867552141611| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hu : |10^16*tribonacci^2 - 33829757679062375| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [tribonacci_pos]
  have hn (x n : ℝ) (h : |10^16*x-n| ≤ 1) : |10^16 * -x - -n| ≤ 1 := by
    rw [show 10^16 * -x - -n = -(10^16*x-n) by ring,abs_neg]; exact h
  have ht' := hn _ _ ht
  have hu' := hn _ _ hu
  intro i hi k
  change i < 24 at hi
  suffices aux : ∀ j : Fin 24, |Chiral.Packed.delta grid scaledVertex j k| ≤ 1 from aux ⟨i,hi⟩
  intro j
  have hj : Fin.ofNat 24 (j:ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [Chiral.Packed.delta,scaledVertex,actual,hj,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  norm_num at ht hu ht' hu'
  fin_cases j <;> fin_cases k <;>
    norm_num [grid,Chiral.Packed.Grid.ofList,points,vertex,vec,V,castV,orbit,List.getD] <;> assumption

theorem packed_sound {b : Box} {x : ℕ → ℝ} {rs : List Chiral.Packed.Row}
    (hx : b.InBox x) (hu : Chiral.UnitBox b) (hρ : 0 ≤ x 4)
    (ok : Chiral.Packed.cert grid b rs = true) :
    ¬ Passage (x 0) (x 1) (b.rR x 0) (b.rR x 1) (b.rR x 2) := by
  rintro ⟨A,B,h⟩
  apply Chiral.Packed.cert_sound grid_valid grid_close hx hu hρ ok
  let d : ℝ := 10^16
  refine ⟨d*A,d*B,?_⟩
  intro i _ u v hw
  obtain ⟨j,hj⟩ := h (Fin.ofNat 24 i) u v hw
  refine ⟨j,j.isLt,?_⟩
  have e : Fin.ofNat 24 (j:ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hs (X : ℝ³) : score (x 0) (x 1) u v (d • X) = d * score (x 0) (x 1) u v X := by
    simp [score]; ring
  unfold scaledVertex actual
  rw [e,map_smul,hs,hs]
  linarith only [mul_lt_mul_of_pos_left hj (show 0 < d by unfold d; norm_num)]

end
end SnubCube.FD
end
