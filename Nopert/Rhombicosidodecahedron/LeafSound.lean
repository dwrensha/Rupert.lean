module
public import Nopert.Rhombicosidodecahedron.CornerRoots
public import Nopert.Rhombicosidodecahedron.Geometry
public import Nopert.Icosahedral.PackedDomainSound

@[expose] public section

namespace Icosahedral.RID
open Cayley Cayley.K Cayley.Pack
open scoped Matrix

def CornerExcluded (chart face : Nat) (y : Fin 5 → ℝ) : Prop :=
  let p := Corner.params face chart y
  0 < y 4 →
  (∀ (e : Bool) (j : Fin 60),
    Matrix.trace (hp (p 0) (p 1) e * cayV (rOf true face p) * rot j) ≤
      Matrix.trace (cayV (rOf true face p))) →
  ¬ RupPair (outerRot (p 0) (p 1)) (outerRot (p 0) (p 1) * cayV (rOf true face p))

theorem global_domain_leaf (b : KBox) (hc : b.chart = 0) (hb : Inv b) (code : Nat)
    (hok : Packed.domain b code = true)
    (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1) : Polyhedron.GlobalExcluded vertex b.face (kpt b t) := by
  intro _ _ _ _ _ hch hm
  apply False.elim
  apply Packed.domain_sound b code hok hb.hpos t ht hch
  simpa only [hc,kblow,decide_true,Bool.true_or] using hm

theorem not_rupPair_self (R : Matrix (Fin 3) (Fin 3) ℝ) : ¬ RupPair R R := by
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 60 => lin 1 0 (R *ᵥ (vertex j).ofLp)) Finset.univ_nonempty
  exact Polyhedron.not_rupPair_of_sep vertex R R s 1 0 (Or.inl one_ne_zero)
    (fun j => hs j (Finset.mem_univ _))

theorem zero_radius_excluded (face : Nat) (p : Fin 5 → ℝ) (h : p 4 = 0) :
    ¬ RupPair (outerRot (p 0) (p 1)) (outerRot (p 0) (p 1) * cayV (rOf true face p)) := by
  have hr : rOf true face p = 0 := by simp [rOf,h]
  have hI : cayV (0 : Fin 3 → ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cayV,cayleyMatrix,cayleyDenom,cayleyNumeratorMatrix]
  rw [hr,hI,Matrix.mul_one]
  exact not_rupPair_self _

theorem corner_hole_excluded (face : Nat) (p : Fin 5 → ℝ)
    (hroots : ∀ chart < 5, ∀ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) →
      CornerExcluded chart face (kpt (cornerRoot face chart) t))
    (hu' : p 0 ≤ 1/16) (hv' : p 1 ≤ 1/16) (hr' : p 4 ≤ 1/16)
    (hz : |if face < 2 then p 3 else p 2| ≤ 1/16) : Polyhedron.GlobalExcluded vertex face p := by
  intro hu hv hr hs0 hs1 _ hm
  have hfree : |if face < 2 then p 2 else p 3| ≤ 1 := by
    split_ifs <;> assumption
  rcases corner_roots_cover face p hu hv hr hu' hv' hr' hz hfree with h0 | h
  · exact zero_radius_excluded face p h0
  · obtain ⟨chart,hchart,t,ht,hh,he⟩ := h
    have hx := hroots chart hchart t ht
    unfold CornerExcluded at hx
    dsimp only at hx
    rw [he] at hx
    exact hx hh hm

end Icosahedral.RID
end
