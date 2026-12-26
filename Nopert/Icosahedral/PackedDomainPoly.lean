module
public import Nopert.Icosahedral.PackedDomain
public import Nopert.Cayley.Soundness.KDomPoly
@[expose] public section
namespace Icosahedral.Packed
open Cayley Cayley.K Cayley.Pack

section map
variable {R S : Type} (addR subR mulR : R → R → R) (cR : ℤ → R) (xR : Fin 5 → R)
  (addS subS mulS : S → S → S) (cS : ℤ → S) (xS : Fin 5 → S) (f : R → S)
  (hadd : ∀ a b, f (addR a b) = addS (f a) (f b)) (hsub : ∀ a b, f (subR a b) = subS (f a) (f b))
  (hmul : ∀ a b, f (mulR a b) = mulS (f a) (f b)) (hc : ∀ z, f (cR z) = cS z)
  (hx : ∀ i, f (xR i) = xS i)

include hadd hsub hmul hc hx

theorem orbitGen_map (b : KBox) (half : Bool) (C : I9) (d : Int) :
    f (orbitGen addR subR mulR cR xR b half C d) =
      orbitGen addS subS mulS cS xS b half C d := by
  have hn := numGen_map addR subR mulR cR xR addS subS mulS cS xS f hadd hsub hmul hc hx b
  have hn0 := congrArg NM.n00 hn
  have hn1 := congrArg NM.n11 hn
  have hn2 := congrArg NM.n22 hn
  simp only [NM.map] at hn0 hn1 hn2
  have hm := m3_map (addR := addR) (mulR := mulR) (cR := cR) (addS := addS) (mulS := mulS) (cS := cS)
    (f := f) (hadd := hadd) (hmul := hmul) (hc := hc)
  have hf := frob_map (addR := addR) (mulR := mulR) (addS := addS) (mulS := mulS) (f := f)
    (hadd := hadd) (hmul := hmul)
  have hh := hGen_map (addR := addR) (subR := subR) (mulR := mulR) (cR := cR) (addS := addS)
    (subS := subS) (mulS := mulS) (cS := cS) (f := f) (hadd := hadd) (hsub := hsub) (hmul := hmul) (hc := hc)
  have ht := trGen_map addR mulR cR addS mulS cS f hadd hmul hc
  cases half <;> simp only [orbitGen, Bool.false_eq_true, ite_false, ite_true,
    hadd, hsub, hmul, hc, hx, hf, hh, hm, m3t_map, ht, hn, hn0, hn1, hn2]
end map

def orbitPE (b : KBox) (half : Bool) (C : I9) (d : Int) : PE :=
  orbitGen PE.add PE.sub PE.mul PE.c PE.x b half C d

theorem orbitPE_eval {R : Type} [CommRing R] (x : Fin 5 → R) (b : KBox)
    (half : Bool) (C : I9) (d : Int) :
    (orbitPE b half C d).ev x = orbitGen (·+·) (·-·) (·*·) (fun z => (z : R)) x b half C d :=
  orbitGen_map _ _ _ _ _ _ _ _ _ _ (PE.ev x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ _

theorem orbitPE_int (x : Fin 5 → Int) (b : KBox) (half : Bool) (C : I9) (d : Int) :
    (orbitPE b half C d).ev x = orbitGen Int.add Int.sub Int.mul (fun z => z) x b half C d :=
  orbitGen_map _ _ _ _ _ _ _ _ _ _ (PE.ev x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ _

theorem orbitPE_norm (b : KBox) (half : Bool) (C : I9) (d : Int) :
    (orbitPE b half C d).nrm = orbitGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b half C d :=
  orbitGen_map _ _ _ _ _ _ _ _ _ _ PE.nrm (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ _

theorem orbitPE_degree (b : KBox) (half : Bool) (C : I9) (d : Int) :
    (fun i => (orbitPE b half C d).deg i) = orbitGen dAdd dAdd dMul dC dX b half C d := by
  exact orbitGen_map _ _ _ _ _ _ _ _ _ _ (fun p i => PE.deg i p)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _ _

def zeroMatrix : I9 := (0,0,0,0,0,0,0,0,0)

theorem orbit_degree_closed : ∀ face < 6, ∀ half : Bool, ∀ i : Fin 5,
    orbitGen dAdd dAdd dMul dC dX ⟨0, face, 0, [], []⟩ half zeroMatrix 0 i ≤
      if i.val < 2 then (if half then 4 else 0) else 2 := by
  decide +kernel

theorem orbit_degree_normalize (b : KBox) (half : Bool) (C : I9) (d : Int) :
    orbitGen dAdd dAdd dMul dC dX b half C d =
      orbitGen dAdd dAdd dMul dC dX ⟨b.chart, b.face, 0, [], []⟩ half zeroMatrix 0 := by
  obtain ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22⟩ := C
  cases half <;> rfl

theorem orbit_fits (b : KBox) (hc : b.chart = 0) (hf : b.face < 6)
    (half : Bool) (C : I9) (d : Int) : L5.Fits (orbitPE b half C d) ∧
      (half = false → L3.Fits (orbitPE b half C d)) := by
  have hd (i : Fin 5) := congrFun (orbitPE_degree b half C d) i
  rw [orbit_degree_normalize, hc] at hd
  have hb := orbit_degree_closed b.face hf half
  constructor
  · intro i
    have h := hb i
    rw [← hd] at h
    fin_cases i <;> cases half <;> norm_num [L5] at h ⊢ <;> omega
  · intro he i
    have h := hb i
    rw [← hd] at h
    fin_cases i <;> subst half <;> norm_num [L3] at h ⊢ <;> omega

theorem positive5_sound {e : PE} (hf : L5.Fits e) (hn : e.nrm < 2^390)
    (hok : 0 < qLower (e.ev fun i => qX i))
    {t : Fin 5 → ℝ} (ht : ∀ i, |t i| ≤ 1) : 0 < e.ev t := by
  have hb : e.nrm < O := lt_trans hn (by decide +kernel)
  exact lt_of_lt_of_le (by exact_mod_cast hok) (qLower_le hf hb ht)

/-- A passing orbit predicate makes the trace polynomial strictly positive. -/
theorem endpointOrbit_positive (upper : Bool) (b : KBox) (hc : b.chart = 0) (hf : b.face < 6)
    (half : Bool) (g : Nat) (hok : endpointOrbit upper b half g = true)
    (t : Fin 5 → ℝ) (ht : ∀ i, |t i| ≤ 1) :
    0 < (orbitPE b half (Endpoint.groupTranspose upper g) (4 * Endpoint.denominator)).ev t := by
  simp only [endpointOrbit, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hn, hp⟩ := hok
  have hn' : (orbitPE b half (Endpoint.groupTranspose upper g) (4 * Endpoint.denominator)).nrm < 2^390 := by
    rwa [orbitPE_norm]
  have hfit := orbit_fits b hc hf half (Endpoint.groupTranspose upper g) (4 * Endpoint.denominator)
  cases half
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hp
    have hbound := pLower_le (hfit.2 rfl) (lt_trans hn' (by decide +kernel : 2^390 < O)) ht
    rw [orbitPE_int] at hbound
    exact lt_of_lt_of_le (by exact_mod_cast hp) hbound
  · simp only [ite_true, decide_eq_true_eq] at hp
    apply positive5_sound hfit.1 hn' _ ht
    rw [orbitPE_int]
    exact hp

end Icosahedral.Packed
end
