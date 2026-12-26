module
public import Nopert.Rhombicosidodecahedron.Roots
public import Nopert.Icosahedral.RootBoxes
public import Nopert.Rhombicosidodecahedron.Reduction

@[expose] public section

namespace Icosahedral.RID
open Cayley Cayley.K Cayley.Pack
open scoped Matrix

theorem cornerRoot_inv (face chart : Nat) (hf : face < 6) (hc : chart < 5) :
    Inv (cornerRoot face chart) := by
  refine ⟨hc, hf, rfl, rfl, ?_, ?_⟩ <;>
    intro i <;> fin_cases i <;> simp [cornerRoot] <;> split_ifs <;> norm_num

theorem cornerRoot_point (face chart : Nat) (t : Fin 5 → ℝ) :
    kpt (cornerRoot face chart) t =
      ![(1+t 0)/2, (1+t 1)/2, if chart < 3 then t 2 else (1+t 2)/2,
        t 3, (1+t 4)/32] := by
  funext i
  fin_cases i <;> simp [kpt, cornerRoot] <;> (try split_ifs) <;> norm_num <;> ring

/-- Geometric conditions retained when a global root is subdivided. -/
def GlobalExcluded (face : Nat) (p : Fin 5 → ℝ) : Prop :=
  0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 4 → |p 2| ≤ 1 → |p 3| ≤ 1 →
  InChamber (fun k => outerRot (p 0) (p 1) 2 k) →
  (∀ (e : Bool) (j : Fin 60),
    Matrix.trace (hp (p 0) (p 1) e * cayV (rOf true face p) * rot j) ≤
      Matrix.trace (cayV (rOf true face p))) →
  ¬ RupPair (outerRot (p 0) (p 1)) (outerRot (p 0) (p 1) * cayV (rOf true face p))

theorem not_rupert_of_roots
    (hc : ∀ f < 6, ∀ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) →
      GlobalExcluded f (kpt (globalRoot f) t)) : ¬ IsRupertFinset vertices := by
  intro h
  obtain ⟨u,v,r,hu,hu',hv,hv',hch,hr,hm,hpair⟩ := reduction h
  obtain ⟨f,hf,t,ht,h0,h1,he,hρ⟩ := globalRoot_cover u v r hu hu' hv hv' hr
  have hs2 : |kpt (globalRoot f) t 2| ≤ 1 := by simpa [globalRoot_point] using ht 2
  have hs3 : |kpt (globalRoot f) t 3| ≤ 1 := by simpa [globalRoot_point] using ht 3
  have hex := hc f hf t ht
  unfold GlobalExcluded at hex
  rw [h0,h1,he] at hex
  exact hex hu hv hρ hs2 hs3 hch hm hpair

end Icosahedral.RID
end
