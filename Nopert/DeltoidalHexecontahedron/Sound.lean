module
public import Nopert.DeltoidalHexecontahedron.Bridge
public import Nopert.DeltoidalHexecontahedron.Gap
public import Nopert.DeltoidalHexecontahedron.Standard
public import Nopert.Icosahedral.PackedDomainSound

@[expose] public section
namespace Icosahedral.DH
open Cayley Cayley.K Cayley.Pack

theorem cover (done : Local.Checked) {b : KBox} (hb : Inv b) (hk : b.chart = 0)
    (ok : Certified b) : ∀ p ∈ b.pts, Polyhedron.GlobalExcluded vertex b.face p := by
  obtain ⟨t,ok⟩ := ok
  induction t generalizing b with
  | split d l r left right =>
    simp only [check,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨hl,hr⟩ := split_inv b hb d ok.1.1
    intro p hp
    rcases split_cover b hb d ok.1.1 hp with h|h
    · simpa only [(split_fst b d).2] using left hl ((split_fst b d).1.trans hk) ok.1.2 p h
    · simpa only [(split_snd b d).2] using right hr ((split_snd b d).1.trans hk) ok.2 p h
  | localCase code =>
    exact fun _ hp => redirect_sound done hp (code := code) (by simpa [check] using ok)
  | gap i a c =>
    intro p hp _ _ _ _ _ _ _
    obtain ⟨hU,u,v,x,y,z,r,h,hc,hh,hu,hv,hr⟩ := Sep.global_fit hp
    have g := gap_sound (b := b) (s := i) (p := a) (q := c)
      rfl hU hc hh (by simpa [check] using ok)
    simpa only [Sep.outer,hu,hv,hr] using g
  | domain code =>
    intro p hp _ _ _ _ _ ch win
    by_cases h : code = 115
    · obtain ⟨hU,u,v,x,y,z,r,a,hc,hh,hu,hv,hr⟩ := Sep.global_fit hp
      have lose := Sep.turn_sound hU hc hh (by simpa [check,h] using ok)
      dsimp only at lose
      rw [hu,hv,hr] at lose
      exact False.elim (lose (win true 54))
    · obtain ⟨t,ht,rfl⟩ := b.exists_kpt hp
      apply False.elim
      apply Packed.domain_sound b code (by simpa [check,h] using ok) hb.hpos t ht ch
      simpa only [hk,kblow,decide_true,Bool.true_or] using win

theorem sound (done : Local.Checked) (roots : ∀ f < 6, Certified (globalRoot f)) :
    ¬ IsRupertFinset deltoidalHexecontahedron := by
  apply standard_of_table
  apply symmetries.not_rupert_of_roots
  intro f hf t ht
  have hb := globalRoot_inv f hf
  exact cover done hb rfl (roots f hf) _ (kpt_mem_pts hb ht)

end Icosahedral.DH
end
