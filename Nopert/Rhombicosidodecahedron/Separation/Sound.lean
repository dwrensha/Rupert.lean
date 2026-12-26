module
public import Nopert.Rhombicosidodecahedron.HoleBounds
public import Nopert.Rhombicosidodecahedron.Separation.Charts
public import Nopert.Rhombicosidodecahedron.Separation.Gap

@[expose] public section
namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley Cayley.K Cayley.Pack Matrix
noncomputable section

def Blocked (f : ℕ) (p : Fin 5 → ℝ) : Prop :=
  (∀ e j, trace (hp (p 0) (p 1) e * cayV (rOf true f p) * rot j) ≤
      trace (cayV (rOf true f p))) →
  ¬ RupPair (outerRot (p 0) (p 1)) (outerRot (p 0) (p 1) * cayV (rOf true f p))

variable {b : KBox} {small : Bool} {p : Fin 5 → ℝ}

theorem blocked_gap (fit : Fits (cell b small) b.face p) {s : ℕ} {a d : Normal}
    (ok : gap b small s a d = true) : Blocked b.face p := by
  obtain ⟨hU,u,v,x,y,z,r,h,hc,hh,hu,hv,hr⟩ := fit
  have hgap := gap_sound rfl hU hc hh ok
  intro _
  simpa only [outer,hu,hv,hr] using hgap

theorem blocked_turn (fit : Fits (cell b small) b.face p) (ok : turn (cell b small) = true) :
    Blocked b.face p := by
  obtain ⟨hU,u,v,x,y,z,r,h,hc,hh,hu,hv,hr⟩ := fit
  intro win
  have lose := turn_sound hU hc hh ok
  dsimp only at lose
  rw [hu,hv,hr] at lose
  exact False.elim (lose (win true 54))

/-- The inductive step is identical for the global and rescaled boxes. -/
theorem cover (P : ℕ → ℕ → (Fin 5 → ℝ) → Prop)
    (leaf : ∀ b : KBox, Inv b →
      ∀ t : Tree, (∀ d l r, t ≠ .split d l r) → check small b t = true →
      ∀ X ∈ b.pts, P b.chart b.face X)
    (hb : Inv b) (ok : Certified small b) : ∀ X ∈ b.pts, P b.chart b.face X := by
  obtain ⟨t,ok⟩ := ok
  induction t generalizing b with
  | split d l r left right =>
    simp only [check,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨hl,hr⟩ := split_inv b hb d ok.1.1
    intro X hx
    rcases split_cover b hb d ok.1.1 hx with h|h
    · simpa only [(split_fst b d).1,(split_fst b d).2] using left hl ok.1.2 X h
    · simpa only [(split_snd b d).1,(split_snd b d).2] using right hr ok.2 X h
  | _ => exact leaf b hb _ (by simp) ok

def LocalProof : Prop := ∀ f < 4, ∀ j < 5, ∀ t : Fin 5 → ℝ, (∀ i, |t i| ≤ 1) →
  CornerExcluded j f (kpt (cornerRoot f j) t)

theorem local_proof (roots : ∀ f < 4, ∀ j < 5, Certified true (cornerRoot f j)) :
    LocalProof := by
  intro f hf j hj t ht
  have hb := cornerRoot_inv f j (by omega) hj
  refine cover (fun k i X => i < 4 → CornerExcluded k i X) ?_ hb (roots f hf j hj)
    _ (kpt_mem_pts hb ht) hf
  intro c _ tree ns ok X hx hface hh
  have fit := corner_fit hx hface hh
  cases tree with
  | split d l r => exact False.elim (ns d l r rfl)
  | hole | patch => simp [check] at ok
  | gap s a d => exact blocked_gap fit ok
  | domain code => exact blocked_turn fit ok

theorem nonRupert
    (patches : ∀ b : KBox, ∀ X ∈ b.pts, RID.patch b = true → Polyhedron.GlobalExcluded vertex b.face X)
    (global : ∀ f < 6, Certified false (globalRoot f))
    (corners : ∀ f < 4, ∀ j < 5, Certified true (cornerRoot f j)) : ¬ IsRupertFinset vertices := by
  have hlocal := local_proof corners
  apply symmetries.not_rupert_of_roots
  intro f hf t ht
  have hb := globalRoot_inv f hf
  refine cover (fun k i X => k = 0 → Polyhedron.GlobalExcluded vertex i X) ?_ hb (global f hf)
    _ (kpt_mem_pts hb ht) rfl
  intro c hc tree ns ok X hx hk
  have fit := global_fit hx
  obtain ⟨s,hs,rfl⟩ := c.exists_kpt hx
  cases tree with
  | split d l r => exact False.elim (ns d l r rfl)
  | patch => exact patches c _ hx (by simpa [check] using ok)
  | hole =>
    exact holeBounds_sound c hc (by simpa [check] using ok) hlocal s hs
  | gap i a d =>
    intro _ _ _ _ _ _
    exact blocked_gap fit ok
  | domain code =>
    by_cases h : code = 115
    · intro _ _ _ _ _ _
      exact blocked_turn fit (by simpa [check,h] using ok)
    · exact global_domain_leaf c hk hc code (by simpa [check,h] using ok) s hs

end
end Icosahedral.RID.Sep
end
