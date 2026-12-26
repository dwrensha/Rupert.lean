module
public import Nopert.Icosahedral.Roots
public import Nopert.Cayley.Soundness.KBoxes
public import Nopert.Icosahedral.Reduction

@[expose] public section

namespace Icosahedral
open Cayley Cayley.K Cayley.Pack
open scoped Matrix

/-- A point with normalized coordinates in `[-1,1]⁵` is a point of the box. -/
theorem kpt_mem_pts {b : KBox} (hb : Inv b) {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    kpt b t ∈ b.pts := by
  intro i
  have hU : (2 : ℝ) ^ b.K ≠ 0 := by positivity
  have hh : (0 : ℝ) ≤ (b.h.getD i 0 : ℝ) := by exact_mod_cast hb.hpos i
  have e : 2 ^ b.K * kpt b t i - (b.c.getD i 0 : ℝ) = (b.h.getD i 0 : ℝ) * t i := by
    simp only [kpt]; field_simp; ring
  rw [e, abs_mul, abs_of_nonneg hh]
  exact mul_le_of_le_one_right hh (ht i)

theorem globalRoot_inv (face : Nat) (hf : face < 6) : Inv (globalRoot face) := by
  refine ⟨by change 0 < 5; decide, hf, rfl, rfl, ?_, ?_⟩ <;>
    intro i <;> fin_cases i <;> norm_num [globalRoot]

theorem globalRoot_point (face : Nat) (t : Fin 5 → ℝ) :
    kpt (globalRoot face) t =
      ![(1+t 0)/8, 5*(1+t 1)/32, t 2, t 3, (1+t 4)/2] := by
  funext i
  fin_cases i <;> norm_num [kpt, globalRoot] <;> ring

/-- The six roots cover all Cayley vectors produced by the geometric reduction. -/
theorem globalRoot_cover (u v : ℝ) (r : Fin 3 → ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 5/16)
    (hr : ∀ i, |r i| ≤ 1) :
    ∃ f < 6, ∃ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) ∧
      kpt (globalRoot f) t 0 = u ∧ kpt (globalRoot f) t 1 = v ∧
      rOf true f (kpt (globalRoot f) t) = r ∧ 0 ≤ kpt (globalRoot f) t 4 := by
  obtain ⟨f,hf,ρ,s0,s1,hρ,hρ',hs0,hs1,he⟩ := exists_face r 1 hr
  let t : Fin 5 → ℝ := ![8*u-1,32*v/5-1,s0,s1,2*ρ-1]
  have ht : ∀ i, |t i| ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t]
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · exact hs0
    · exact hs1
    · rw [abs_le]; constructor <;> linarith
  have hp : kpt (globalRoot f) t = ![u,v,s0,s1,ρ] := by
    rw [globalRoot_point]
    funext i
    fin_cases i <;> simp [t]
    ring
  refine ⟨f,hf,t,ht,?_,?_,?_,?_⟩
  · rw [hp]; rfl
  · rw [hp]; rfl
  · simpa [hp,rOf] using he
  · simpa [hp] using hρ

namespace Polyhedron

/-- Geometric conditions retained when a global root is subdivided. -/
def GlobalExcluded {ι : Type} (V : ι → ℝ³) (face : Nat) (p : Fin 5 → ℝ) : Prop :=
  0 ≤ p 0 → 0 ≤ p 1 → 0 ≤ p 4 → |p 2| ≤ 1 → |p 3| ≤ 1 →
  InChamber (fun k => outerRot (p 0) (p 1) 2 k) →
  (∀ (e : Bool) (j : Fin 60),
    Matrix.trace (hp (p 0) (p 1) e * cayV (rOf true face p) * rot j) ≤
      Matrix.trace (cayV (rOf true face p))) →
  ¬ RupPair V (outerRot (p 0) (p 1)) (outerRot (p 0) (p 1) * cayV (rOf true face p))

/-- Excluding the six global boxes rules out every Rupert passage. -/
theorem Symmetries.not_rupert_of_roots {ι : Type} [Fintype ι] {V : ι → ℝ³}
    (symm : Symmetries V)
    (hc : ∀ f < 6, ∀ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) →
      GlobalExcluded V f (kpt (globalRoot f) t)) :
    ¬ IsRupertFinset (Finset.univ.image V) := by
  intro h
  obtain ⟨u, v, r, hu, hu', hv, hv', hch, hr, hm, hpair⟩ := symm.reduction h
  obtain ⟨f, hf, t, ht, h0, h1, he, hρ⟩ := globalRoot_cover u v r hu hu' hv hv' hr
  have hs2 : |kpt (globalRoot f) t 2| ≤ 1 := by simpa [globalRoot_point] using ht 2
  have hs3 : |kpt (globalRoot f) t 3| ≤ 1 := by simpa [globalRoot_point] using ht 3
  have hex := hc f hf t ht
  unfold GlobalExcluded at hex
  rw [h0, h1, he] at hex
  exact hex hu hv hρ hs2 hs3 hch hm hpair

end Polyhedron

end Icosahedral
end
