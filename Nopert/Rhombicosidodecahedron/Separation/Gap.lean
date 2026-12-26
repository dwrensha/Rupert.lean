module
public import Nopert.Rhombicosidodecahedron.Separation.Geometry
public import Nopert.Icosahedral.Separation.Gap

@[expose] public section
namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

variable {c : Cell} {u v x y z r h : ℝ}

theorem combine_le {a b : Bool → ℝ} (le : ∀ e, a e ≤ b e) :
    (1-Icosahedral.Endpoint.weight)*a false + Icosahedral.Endpoint.weight*a true ≤
      (1-Icosahedral.Endpoint.weight)*b false + Icosahedral.Endpoint.weight*b true :=
  add_le_add (mul_le_mul_of_nonneg_left (le false) (sub_nonneg.mpr Icosahedral.Endpoint.weight_bounds.2))
    (mul_le_mul_of_nonneg_left (le true) Icosahedral.Endpoint.weight_bounds.1)

theorem support (hp : Positive c) (hc : Inside c u v x y z r h)
    {s : ℕ} (hs : s < 60) {p : Normal} (ok : valid c s p = true) :
    let w := normal c.U p.a p.b p.d h
    let R := cayV (radiusVec c.U x y z r h)
    0 < w ⬝ᵥ (R *ᵥ (vertex (index s)).ofLp) ∧
    ∀ j, w ⬝ᵥ (vertex j).ofLp ≤ w ⬝ᵥ (R *ᵥ (vertex (index s)).ofLp) := by
  intro w R
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have both (e : Bool) : endpoint c s p e = true := by
    cases e
    · exact ok.1.2
    · exact ok.2
  have facts (e : Bool) := endpoint_sound hp hc hs ok.1.1 (both e)
  let T := index p.top
  let f := fn w
  have decomp (g : ℝ³ →ₗ[ℝ] ℝ) (i : Fin 60) : g (vertex i) =
      (1-Icosahedral.Endpoint.weight)*g (Endpoint.point false i) + Icosahedral.Endpoint.weight*g (Endpoint.point true i) := by
    rw [Endpoint.vertex_interpolate, map_add, map_smul, map_smul]; rfl
  have pt : 0 < f (vertex T) := by
    rw [decomp]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (show Icosahedral.Endpoint.weight < 1 by
        unfold Icosahedral.Endpoint.weight; linarith only [Icosahedral.Endpoint.sqrt_bounds.2])) (facts false).1)
      (mul_nonneg Icosahedral.Endpoint.weight_bounds.1 (facts true).1.le)
  have win : f (vertex T) ≤ (f.comp R.toEuclideanLin) (vertex (index s)) := by
    rw [decomp, decomp (f.comp _)]
    exact combine_le (a := fun e => f (Endpoint.point e T))
      (b := fun e => (f.comp R.toEuclideanLin) (Endpoint.point e (index s)))
      (fun e => (facts e).2.2)
  have top : ∀ j, f (vertex j) ≤ f (vertex T) := by
    apply Support.local_maximum
    intro k
    rw [decomp, decomp f T]
    exact combine_le (a := fun e => f (Endpoint.point e (Support.adjacent T k)))
      (b := fun e => f (Endpoint.point e T)) (fun e => (facts e).2.1 k)
  exact ⟨pt.trans_le win, fun j => (top j).trans win⟩

theorem gap_sound {b : K.KBox} {small : Bool} (he : c = cell b small) (hU : 0 < (c.U:ℝ))
    (hc : Inside c u v x y z r h) (hh : 0 < h) {s : ℕ} {p q : Normal}
    (ok : gap b small s p q = true) :
    let R := outer c.U u v h
    ¬ RupPair R (R * cayV (radiusVec c.U x y z r h)) := by
  intro R
  simp only [gap, ← he, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hs,hm,hu,hv,hr⟩,ha⟩,hd⟩,hp⟩,hq⟩ := ok
  have pos : Positive c := ⟨hU, by exact_mod_cast hm, by exact_mod_cast hu,
    by exact_mod_cast hv, by exact_mod_cast hr⟩
  let a := normal c.U p.a p.b p.d h
  let d := normal c.U q.a q.b q.d h
  have pa : 0 < R 2 ⬝ᵥ a := sign pos hc hh _ _ _ ha
  have pd : R 2 ⬝ᵥ d < 0 := by
    have eq : normal c.U (-q.a:ℤ) (-q.b:ℤ) (-q.d:ℤ) h = -d := by
      funext i; fin_cases i <;> simp [d,normal]
    have hn := sign pos hc hh _ _ _ hd
    rw [eq,dotProduct_neg] at hn
    exact neg_pos.mp hn
  obtain ⟨sa,ga⟩ := support pos hc hs hp
  obtain ⟨sd,gd⟩ := support pos hc hs hq
  let w := (-(R 2 ⬝ᵥ d)) • a + (R 2 ⬝ᵥ a) • d
  have hw : R 2 ⬝ᵥ w = 0 := by
    simp only [w,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have hR : R ∈ SO3 := outerRot_mem_SO3 _ _
  let Q := cayV (radiusVec c.U x y z r h)
  have pw : 0 < w ⬝ᵥ (Q *ᵥ (vertex (index s)).ofLp) := by
    simp only [w,add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact add_pos (mul_pos (neg_pos.mpr pd) sa) (mul_pos pa sd)
  refine Polyhedron.not_rupPair_of_sep vertex R (R * Q) (index s)
    ((R *ᵥ w) 0) ((R *ᵥ w) 1) ?_ ?_
  · by_contra! h
    rw [← screen_score hR w _ hw] at pw
    simp [lin,h.1,h.2] at pw
  · intro j
    rw [← mulVec_mulVec, screen_score hR w _ hw, screen_score hR w _ hw]
    simp only [w,add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ga j) (neg_nonneg.mpr pd.le))
      (mul_le_mul_of_nonneg_left (gd j) pa.le)

end
end Icosahedral.RID.Sep
end
