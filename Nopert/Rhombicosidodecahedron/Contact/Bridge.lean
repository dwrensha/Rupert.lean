module
public import Nopert.Rhombicosidodecahedron.Contact.Regions
public import Nopert.Icosahedral.RootBoxes

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley
noncomputable section

open Cayley.K

theorem patch_sound (diag : Complete .diagonal) (lo : Complete .lower) (hi : Complete .upper)
    (b : KBox) (p : Fin 5 → ℝ) (hp : p ∈ b.pts) (ok : patch b = true) :
    Polyhedron.GlobalExcluded vertex b.face p := by
  intro _ _ hr hx hy hc _
  simp only [patch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨sc,pos⟩,ok⟩ := ok
  have u := inside hp sc 0
  have v := inside hp sc 1
  have hd := (point 1).add (u.sq.add v.sq).neg
  rw [Int.cast_one,← sub_eq_add_neg] at hd
  have hpos := hd.pos pos
  have hs := outerRot_mem_SO3 (p 0) (p 1)
  obtain ⟨look,ch⟩ := view_slopes _ _ hpos hc
  rcases ok with ⟨⟨⟨hf,bd⟩,a⟩,c⟩|⟨hf,w⟩
  · apply diagonal diag hs look ch (slope_bound u hd hpos a) (slope_bound v hd hpos c)
    have r : p 4 ≤ 1/32 := by
      have h : 32*((rangeI b 4).hi:ℝ) ≤ unit := by exact_mod_cast bd
      apply le_of_mul_le_mul_right _ posUnit
      exact (inside hp sc 4).2.trans (by linarith! only [h])
    have x := abs_le.mp hx
    have y := abs_le.mp hy
    have g : 1+(p 2)^2+(p 3)^2 ≤ 3 := by nlinarith
    have e : (p 4)^2 ≤ (1/32:ℝ)^2 := by nlinarith
    norm_num [hf,rOf,faceR,dotProduct,Fin.sum_univ_three]
    nlinarith only [e,mul_le_mul_of_nonneg_left g (sq_nonneg (p 4))]
  · have dist := err_has hp sc hf
    rcases w with ⟨⟨a,c⟩,e⟩|⟨⟨a,c⟩,e⟩
    · refine lower lo hs look ?_ (slope_bound v hd hpos c) (f := b.face) ?_
      · simpa using slope_bound u hd hpos a
      · exact (dist_bound (by norm_num : (0:ℤ) < 576) dist e).trans (by norm_num)
    · refine upper hi hs look ?_ (slope_bound v hd hpos c) (f := b.face) ?_
      · simpa using slope_bound u hd hpos a
      · exact (dist_bound (by norm_num : (0:ℤ) < 256) dist e).trans (by norm_num)

end
end Icosahedral.RID
end
