module
public import Nopert.Icosahedral.Contact.Eval
public import Nopert.Rhombicosidodecahedron.Contact.Check

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact

noncomputable section

def alpha (m : Chart) (v : Params ℝ) :=
  if m == .diagonal then v.a else v.s*v.a

def delta (v : Params ℝ) :=
  -(4*(3*v.b))*v.s*v.x + v.s*v.s*v.a*(10*v.y + -(4*v.a)) + -((3*v.b)*(3*v.b))

variable {p : Box} {v : Params ℝ} {m : Chart} {h : ℝ}

theorem weight_has (m : Chart) (hv : InBox p v) : (weight m p).Has (alpha m v) := by
  unfold weight alpha
  split
  · exact hv.2.1
  · exact hv.1.mul hv.2.1

theorem plane_has (hv : InBox p v) (hh : (height m).Has h) (f : Plane Golden) :
    (plane m p (f.map enclose)).Has ((f.map Golden.valHom).eval (h*alpha m v) (h*v.b)) := by
  have := (enclose_has f.c).add (hh.mul (((enclose_has f.a).mul (weight_has m hv)).add
    ((enclose_has f.b).mul hv.2.2.1)))
  convert this using 1 <;> try rfl
  unfold Plane.eval Plane.map
  ring

theorem bound_has (hv : InBox p v) (hh : (height m).Has h) (f : Gap Golden) :
    (bound m p (f.map enclose)).Has
      ((f.map Golden.valHom).eval v (h*v.s) (h*alpha m v) (h*v.b)) := by
  have hw := weight_has m hv
  have hb := hv.2.2.1
  have hs := hv.1
  have tq := (quad_has hv f.base).add (hh.mul (((quad_has hv f.a).mul hw).add
    ((quad_has hv f.b).mul hb)))
  have tl := (linear_has hv f.base).add (hh.mul ((((linear_has hv f.a).mul hw).add
    ((linear_has hv f.b).mul hb)).add (hs.mul tq)))
  unfold bound
  dsimp only [Gap.map]
  split
  · next he =>
    have ht := (enclose_has f.base.c).add (hh.mul ((((enclose_has f.a.c).mul hv.2.1).add
      ((enclose_has f.b.c).mul hb)).add (hs.mul tl)))
    convert ht using 1 <;> try rfl
    simp only [Gap.eval,Form.eval,Form.map,alpha,he,ite_true]
    ring
  · next he =>
    have ht := (enclose_has f.base.c).add (hh.mul (((enclose_has f.b.c).mul hb).add
      (hs.mul (((enclose_has f.a.c).mul hv.2.1).add tl))))
    convert ht using 1 <;> try rfl
    simp only [Gap.eval,Form.eval,Form.map,alpha,he,Bool.false_eq_true,ite_false]
    ring

theorem better_has (hv : InBox p v) : (better p).Has (delta v) := by
  obtain ⟨s,a,b,x,y,_⟩ := hv
  have t := (point 3).mul b
  have z := ((((point 4).mul t).neg.mul s).mul x).add ((s.sq.mul a).mul
    (((point 10).mul y).add ((point 4).mul a).neg))
  simpa [delta,better] using z.add t.sq.neg

end
end Icosahedral.RID
end
