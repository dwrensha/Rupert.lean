module
public import Nopert.DeltoidalHexecontahedron.LocalCheck

@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact
noncomputable section

variable {m : Nat} {p : Box} {v : Params ℝ} {h : ℝ}

def remainder (v : Params ℝ) (h : ℝ) (f : Gap ℝ) :=
  f.a.linear v*v.a + f.b.linear v*v.b +
    v.s*(f.base.quadratic v + h*(f.a.quadratic v*v.a + f.b.quadratic v*v.b))

def value (v : Params ℝ) (h : ℝ) (f : Gap Golden) :=
  (f.map Golden.valHom).eval v (h*v.s) (h*v.a) (h*v.b)

theorem expand (v : Params ℝ) (h : ℝ) (f : Gap Golden) :
    let g := f.map Golden.valHom
    value v h f = g.base.c + h*(g.a.c*v.a + g.b.c*v.b +
      v.s*(g.base.linear v + h*remainder v h g)) := by
  simp only [value,Gap.eval,Form.eval,remainder]
  ring

theorem rest_has (hv : InBox p v) (hh : (height m).Has h) (f : Gap Golden) :
    (rest m p (f.map enclose)).Has (remainder v h (f.map Golden.valHom)) := by
  have a := hv.2.1
  have b := hv.2.2.1
  exact (((linear_has hv f.a).mul a).add ((linear_has hv f.b).mul b)).add
    (hv.1.mul ((quad_has hv f.base).add (hh.mul (((quad_has hv f.a).mul a).add
      ((quad_has hv f.b).mul b)))))

theorem bound_has (hv : InBox p v) (hh : (height m).Has h) (f : Gap Golden) :
    (bound m p (f.map enclose)).Has (value v h f) := by
  rw [expand]
  exact (enclose_has f.base.c).add (hh.mul ((((enclose_has f.a.c).mul hv.2.1).add
    ((enclose_has f.b.c).mul hv.2.2.1)).add
      (hv.1.mul ((linear_has hv f.base).add (hh.mul (rest_has hv hh f))))))

theorem weak_le (hv : InBox p v) (hs : 0 ≤ v.s) (hn : 0 ≤ h) (f : Gap Golden)
    (ok : weak p (f.map enclose) = true) :
    h*v.s*(Golden.valHom f.base.z*v.z + h*remainder v h (f.map Golden.valHom)) ≤
      value v h f := by
  simp only [weak,Gap.map,Form.map] at ok
  replace ok := of_decide_eq_true ok
  have hc := (enclose_has _).nonneg ok.1
  have hab := (((enclose_has _).mul hv.2.1).add ((enclose_has _).mul hv.2.2.1)).nonneg ok.2.1
  have hxy := (((enclose_has _).mul hv.2.2.2.1).add
    ((enclose_has _).mul hv.2.2.2.2.1)).nonneg ok.2.2
  rw [expand]
  simp only [Form.linear,Gap.map,Form.map]
  linarith only [hc,mul_nonneg hn hab,mul_nonneg (mul_nonneg hn hs) hxy]

theorem pair_sound (hv : InBox p v) (hh : (height m).Has h) (hs : 0 ≤ v.s) (hn : 0 ≤ h)
    (f g : Gap Golden) (ok : pair m p (f.map enclose) (g.map enclose) = true) :
    0 ≤ value v h f ∨ 0 ≤ value v h g := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pf := (enclose_has f.base.z).pos ok.2.1
  have ng := (enclose_has g.base.z).neg.pos (show 0 < -(enclose g.base.z).hi by
    exact neg_pos.mpr ok.2.2.1)
  have good := (((enclose_has f.base.z).mul (rest_has hv hh g)).add
    ((enclose_has g.base.z).neg.mul (rest_has hv hh f))).nonneg ok.2.2.2
  by_contra! bad
  have l := (weak_le hv hs hn f ok.1.1).trans_lt bad.1
  have r := (weak_le hv hs hn g ok.1.2).trans_lt bad.2
  linarith only [mul_neg_of_pos_of_neg pf r,mul_neg_of_pos_of_neg ng l,
    mul_nonneg (mul_nonneg (mul_nonneg hn hs) hn) good]

theorem plane_has (hv : InBox p v) (hh : (height m).Has h) (f : Plane Golden) :
    (enclose f.c + height m*(enclose f.a*p.a + enclose f.b*p.b)).Has
      ((f.map Golden.valHom).eval (h*v.a) (h*v.b)) := by
  convert (enclose_has f.c).add (hh.mul (((enclose_has f.a).mul hv.2.1).add
    ((enclose_has f.b).mul hv.2.2.1))) using 1
  simp only [Plane.eval, Plane.map]
  ring

def turnValue (m : Nat) (v : Params ℝ) :=
  let f := (turnForm m).map Golden.valHom
  f.xx*(v.a*v.a) + f.xz*(v.b*v.b) + f.xy*v.a*v.b +
    v.s*(v.a*(f.yy*v.x + f.yz*v.y) + v.b*(f.zz*v.x + f.c*v.y))

theorem turn_has (m : Nat) (hv : InBox p v) :
    (turnI p ((turnForm m).map enclose)).Has (turnValue m v) := by
  obtain ⟨s,a,b,x,y,_⟩ := hv
  let f := turnForm m
  exact ((((enclose_has f.xx).mul a.sq).add ((enclose_has f.xz).mul b.sq)).add
    (((enclose_has f.xy).mul a).mul b)).add (s.mul
      ((a.mul (((enclose_has f.yy).mul x).add ((enclose_has f.yz).mul y))).add
       (b.mul (((enclose_has f.zz).mul x).add ((enclose_has f.c).mul y)))))

end
end Icosahedral.DH.Local
end
