module
public import Nopert.Icosahedral.Separation.Geometry
public import Nopert.Rhombicosidodecahedron.Separation.Check
public import Nopert.Rhombicosidodecahedron.Support
public import Nopert.Rhombicosidodecahedron.Endpoint
public import Nopert.Rhombicosidodecahedron.Moves

@[expose] public section
namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

variable {c : Cell} {u v x y z r h : ℝ}

def index (i : ℕ) : Fin 60 := ⟨i%60,Nat.mod_lt _ (by decide)⟩

theorem point_vec (e : Bool) (i : Fin 60) :
    vec (lift3 (Endpoint.vertex e i.val)) = (80*(Icosahedral.Endpoint.denominator:ℝ)) •
      (Endpoint.point e i).ofLp := by
  have hd : (Icosahedral.Endpoint.denominator:ℝ) ≠ 0 := by norm_num [Icosahedral.Endpoint.denominator]
  funext k
  fin_cases k <;> simp [Endpoint.point,Endpoint.vertex,Icosahedral.Sep.vec,lift3] <;> field_simp

theorem endpoint_sound (hp : Positive c) (hc : Inside c u v x y z r h)
    {s : ℕ} (hs : s < 60) {p : Normal} (ht : p.top < 60) {e : Bool}
    (ok : endpoint c s p e = true) :
    let w := normal c.U p.a p.b p.d h
    let T := index p.top
    let R := cayV (radiusVec c.U x y z r h)
    0 < fn w (Endpoint.point e T) ∧
    (∀ k : Fin 4, fn w (Endpoint.point e (Support.adjacent T k)) ≤ fn w (Endpoint.point e T)) ∧
    fn w (Endpoint.point e T) ≤ fn w (R.toEuclideanLin (Endpoint.point e (index s))) := by
  intro w T R
  simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ends_iff,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  let A : ℝ := 80*Icosahedral.Endpoint.denominator
  have hA : 0 < A := by norm_num [A, Icosahedral.Endpoint.denominator]
  let P (i : ℕ) := lift3 (Endpoint.vertex e i)
  let f (i : ℕ) (m : ℝ) := score (c.U:ℝ) p.a p.b p.d m (P i)
  have top : T.val = p.top := Nat.mod_eq_of_lt ht
  have sc (i : Fin 60) : f i.val h = A * fn w (Endpoint.point e i) := by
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

end
end Icosahedral.RID.Sep
end
