module
public import Nopert.DeltoidalHexecontahedron.Support
public import Nopert.DeltoidalHexecontahedron.Endpoint
public import Nopert.DeltoidalHexecontahedron.Check
public import Nopert.Icosahedral.Moves
public import Nopert.Icosahedral.Separation.Gap
@[expose] public section
namespace Icosahedral.DH
open Cayley Matrix Icosahedral.Sep
noncomputable section
variable {c : Cell} {u v x y z r h : ℝ}

def index (i : ℕ) : Fin 62 := ⟨i%62,Nat.mod_lt _ (by decide)⟩

theorem point_vec (e : Bool) (i : Fin 62) :
    Sep.vec (lift3 (Points.vertex e i.val)) = (132*(Icosahedral.Endpoint.denominator:ℝ)) •
      (Points.point e i).ofLp := by
  have hd : (Icosahedral.Endpoint.denominator:ℝ) ≠ 0 := by
    norm_num [Icosahedral.Endpoint.denominator]
  funext k
  fin_cases k <;> simp [Points.point,Points.vertex,Sep.vec,lift3] <;> field_simp

theorem endpoint_sound (hp : Positive c) (hc : Inside c u v x y z r h)
    {s : ℕ} (hs : s < 62) {p : Normal} (ht : p.top < 62) {e : Bool}
    (ok : endpoint c s p e = true) :
    let w := normal c.U p.a p.b p.d h
    let T := index p.top
    let R := cayV (radiusVec c.U x y z r h)
    0 < fn w (Points.point e T) ∧
    (∀ k : Fin 5, fn w (Points.point e (Support.adjacent T k)) ≤ fn w (Points.point e T)) ∧
    fn w (Points.point e T) ≤ fn w (R.toEuclideanLin (Points.point e (index s))) := by
  intro w T R
  simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ends_iff,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  let A : ℝ := 132*Icosahedral.Endpoint.denominator
  have hA : 0 < A := by norm_num [A, Icosahedral.Endpoint.denominator]
  let P (i : ℕ) := lift3 (Points.vertex e i)
  let f (i : ℕ) (m : ℝ) := score (c.U:ℝ) p.a p.b p.d m (P i)
  have top : T.val = p.top := Nat.mod_eq_of_lt ht
  have sc (i : Fin 62) : f i.val h = A * fn w (Points.point e i) := by
    unfold f P
    rw [← eval_score,point_vec,dotProduct_smul]
    rfl
  refine ⟨?_,?_,?_⟩
  · obtain ⟨m,hm,le⟩ := affine hc.hh (f p.top) (by intros; simp only [f,score]; ring)
    have hpos : 0 < f p.top m := by
      simp only [f,P,lift3,score]
      have hm0 := (ok.2 m hm).1.1
      unfold score at hm0
      exact_mod_cast hm0
    apply pos_of_mul_pos_right _ hA.le
    rw [← sc,top]
    exact hpos.trans_le le
  · intro k
    let j := Support.adjacent T k
    obtain ⟨m,hm,le⟩ := affine hc.hh (fun t => f p.top t - f j.val t)
      (by intros; simp only [f,score]; ring)
    have he : j.val = Support.neighbor p.top k.val := by
      change Support.neighbor T.val _ = _
      rw [top]
    have hle : f j.val m ≤ f p.top m := by
      simp only [he,f,P,lift3,score]
      have hmk := (ok.2 m hm).1.2 k.val k.isLt
      unfold score at hmk
      exact_mod_cast hmk
    apply le_of_mul_le_mul_left _ hA
    rw [← sc, ← sc,top]
    exact sub_nonneg.mp ((sub_nonneg.mpr hle).trans le)
  · have gain := endpoint_gain hp hc ok.1 (fun m hm => (ok.2 m hm).2)
    dsimp only at gain
    have hs' : (index s).val = s := Nat.mod_eq_of_lt hs
    rw [← top, ← hs', point_vec, point_vec, mulVec_smul, dotProduct_smul, dotProduct_smul] at gain
    exact le_of_mul_le_mul_left gain hA

theorem combine_le {a b : Bool → ℝ} (le : ∀ e, a e ≤ b e) :
    (1-Icosahedral.Endpoint.weight)*a false + Icosahedral.Endpoint.weight*a true ≤
      (1-Icosahedral.Endpoint.weight)*b false + Icosahedral.Endpoint.weight*b true :=
  add_le_add (mul_le_mul_of_nonneg_left (le false) (sub_nonneg.mpr Icosahedral.Endpoint.weight_bounds.2.le))
    (mul_le_mul_of_nonneg_left (le true) Icosahedral.Endpoint.weight_bounds.1.le)

theorem support (hp : Positive c) (hc : Inside c u v x y z r h)
    {s : ℕ} (hs : s < 62) {p : Normal} (ok : valid c s p = true) :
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
  have decomp (g : ℝ³ →ₗ[ℝ] ℝ) (i : Fin 62) : g (vertex i) =
      (1-Icosahedral.Endpoint.weight)*g (Points.point false i) + Icosahedral.Endpoint.weight*g (Points.point true i) := by
    rw [Points.vertex_interpolate, map_add, map_smul, map_smul]; rfl
  have pt : 0 < f (vertex T) := by
    rw [decomp]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr Icosahedral.Endpoint.weight_bounds.2) (facts false).1)
      (mul_nonneg Icosahedral.Endpoint.weight_bounds.1.le (facts true).1.le)
  have win : f (vertex T) ≤ (f.comp R.toEuclideanLin) (vertex (index s)) := by
    rw [decomp, decomp (f.comp _)]
    exact combine_le (a := fun e => f (Points.point e T))
      (b := fun e => (f.comp R.toEuclideanLin) (Points.point e (index s)))
      (fun e => (facts e).2.2)
  have top : ∀ j, f (vertex j) ≤ f (vertex T) := by
    apply Support.local_maximum
    intro k
    rw [decomp, decomp f T]
    exact combine_le (a := fun e => f (Points.point e (Support.adjacent T k)))
      (b := fun e => f (Points.point e T)) (fun e => (facts e).2.1 k)
  exact ⟨pt.trans_le win, fun j => (top j).trans win⟩

theorem gap_sound {b : K.KBox} (he : c = cell b false) (hU : 0 < (c.U:ℝ))
    (hc : Inside c u v x y z r h) (hh : 0 < h) {s : ℕ} {p q : Normal}
    (ok : gap b s p q = true) :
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
end Icosahedral.DH
end
