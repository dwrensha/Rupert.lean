module
public import Nopert.Rhombicosidodecahedron.Certificates.ContactPlan

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley Matrix Noperthedron
noncomputable section

variable {p : Box} {v : Params ℝ} {m : Chart} {h : ℝ} {R : Icosahedral.Sep.Mat}

theorem contact_sound (hv : InBox p v) (hh : (height m).Has h) (w : Contact)
    (ok : passes m p ((makeTest m w).map enclose) = true)
    (hR : R ∈ SO3) (hr : Looks R (view m v h)) :
    ¬ RupPair R (R * (cayV (shift m v h) * base m)) := by
  simp only [passes,Test.map,Bool.and_eq_true,List.all_eq_true] at ok
  let u := cp (ev (axis m w)) (view m v h)
  let D := shift m v h
  have pos : 0 < u ⬝ᵥ (vertex w.j).ofLp := by
    have ht := (plane_has hv hh (makeTest m w).top).pos (of_decide_eq_true ok.1.2)
    simp only [makeTest,plane_eval,ev_outer,dotProduct_smul,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (by norm_num)
  have high : u ⬝ᵥ (vertex w.j).ofLp ≤ u ⬝ᵥ ((cayV D * base m) *ᵥ (vertex w.i).ofLp) := by
    have ht := (bound_has hv hh (makeTest m w).gap).nonneg (of_decide_eq_true ok.1.1)
    rw [gap_eval,dotProduct_sub] at ht
    apply sub_nonneg.mp
    have hd : 0 < denom (shift m v h) := cayleyDenom_pos _ _ _
    exact nonneg_of_mul_nonneg_right ht (by positivity)
  have top : ∀ l, u ⬝ᵥ (vertex l).ofLp ≤ u ⬝ᵥ (vertex w.j).ofLp := by
    apply Support.local_maximum (Icosahedral.Sep.fn u)
    intro k
    let g := makePlane m (axis m w) (outerPt w.j - outerPt (Support.adjacent w.j k))
    have mem : g.map enclose ∈ (makeTest m w).neighbors.map (Plane.map enclose) :=
      List.mem_map.mpr ⟨g,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,rfl⟩
    have ht := (plane_has hv hh g).nonneg (of_decide_eq_true (ok.2 _ mem))
    have sub (x y : Z) : ev (x-y) = ev x - ev y := by
      funext a; simp [ev,applyVec]
    simp only [g,plane_eval,sub,ev_outer,← smul_sub,dotProduct_smul,smul_eq_mul,dotProduct_sub] at ht
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (by norm_num))
  obtain ⟨c,hc⟩ := hr
  have perp : R 2 ⬝ᵥ u = 0 := by rw [hc,smul_dotProduct]; simp [u,cp_perp]
  refine Polyhedron.not_rupPair_of_sep vertex R _ w.i ((R *ᵥ u) 0) ((R *ᵥ u) 1) ?_ ?_
  · by_contra! h
    rw [← Icosahedral.Sep.screen_score hR u _ perp] at pos
    simp [Cayley.lin,h.1,h.2] at pos
  · intro j
    rw [← mulVec_mulVec,Icosahedral.Sep.screen_score hR u _ perp,Icosahedral.Sep.screen_score hR u _ perp]
    exact (top j).trans high

def Certified (m : Chart) (p : Box) : Prop := ∃ t, check (tests m) m p t = true

def Complete (m : Chart) : Prop := ∀ z ∈ plans m, Certified m (root z.1 z.2.1 z.2.2.1)

theorem sound (hc : Certified m p) (hv : InBox p v) (hh : (height m).Has h)
    (hd : m = .upper → delta v ≤ 0) (hR : R ∈ SO3) (hr : Looks R (view m v h)) :
    ¬ RupPair R (R * (cayV (shift m v h) * base m)) := by
  obtain ⟨t,ok⟩ := hc
  induction t generalizing p with
  | split i l r il ir =>
    simp only [check,Bool.and_eq_true] at ok
    rcases split_mem hv i with hl|hr'
    · exact il hl ok.1
    · exact ir hr' ok.2
  | switch =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e : m = .upper := by
      have ht := ok.1
      cases m <;> first | rfl | contradiction
    exact False.elim ((hd e).not_gt ((better_has hv).pos ok.2))
  | contact i =>
    simp only [check,List.getD_eq_getElem?_getD,tests,List.getElem?_map] at ok
    cases he : (contacts m)[i]? with
    | none =>
      rw [he] at ok
      change passes m p default = true at ok
      have bad : ∀ m : Chart, (plane m p (default : Plane I)).lo = 0 := by
        intro k
        have z (x : I) : (⟨0,0⟩ : I)*x = ⟨0,0⟩ := by
          change I.mul _ _ = _
          simp [I.mul]
        change (I.add ⟨0,0⟩ (height k * (⟨0,0⟩ * weight k p + ⟨0,0⟩ * p.b))).lo = _
        rw [z,z,show (⟨0,0⟩:I) + ⟨0,0⟩ = ⟨0,0⟩ from rfl]
        cases k <;> rfl
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact False.elim ((ne_of_gt ok.1.2) (bad m))
    | some w =>
      rw [he] at ok
      exact contact_sound hv hh w ok hR hr

end
end Icosahedral.RID
end
