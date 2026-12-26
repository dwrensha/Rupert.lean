module
public import Nopert.Icosahedral.Contact.Ranges
public import Nopert.Rhombicosidodecahedron.Contact.Anchor
public import Nopert.Rhombicosidodecahedron.Separation.Sound

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

open Cayley.K

variable {b : KBox} {p : Fin 5 → ℝ}

theorem err_has (hp : p ∈ b.pts) (h : p2 b.K * scale b = unit)
    (hf : b.face = 4 ∨ b.face = 5) :
    let d := rOf true b.face p - signed b.face q0
    (err b).Has (100 * (d ⬝ᵥ d)) := by
  have g : I.Has ⟨629397181890196,629397181890197⟩ (Real.sqrt 5) := by
    have z := enclose_has ⟨0,1⟩
    rw [golden] at z
    norm_num at z
    exact z
  have sg {a : I} {x : ℝ} (hx : a.Has x) : (signed b.face a).Has (signed b.face x) := by
    unfold signed; split
    · exact hx
    · exact hx.neg
  have r := inside hp h 4
  have x := (point 10).mul (r.mul (inside hp h 2))
  have y := ((point 10).mul (r.mul (inside hp h 3))).add (sg ((point 5).add ((point 3).mul g).neg)).neg
  have z := ((point 10).mul (sg r)).add (sg ((point 5).add g.neg)).neg
  dsimp only
  convert (x.sq.add y.sq).add z.sq using 1
  · rfl
  rcases hf with e|e <;>
    norm_num [e,rOf,faceR,signed,q0,dotProduct,Fin.sum_univ_three] <;> ring

theorem dist_bound {n : ℤ} (hn : 0 < n) {d : V} {a : I} (hd : a.Has (100 * (d ⬝ᵥ d)))
    (ok : n * a.hi ≤ 100*unit) : d ⬝ᵥ d ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ) * a.hi ≤ 100*(unit:ℝ) := by exact_mod_cast ok
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ posUnit
  linarith only [h,mul_le_mul_of_nonneg_left hd.2 hp.le]

end
end Icosahedral.RID
end
