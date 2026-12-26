module
public import Nopert.Icosahedral.Contact.Interval

@[expose] public section
namespace Icosahedral.Contact

def Form.map {R S : Type} (f : R → S) (g : Form R) : Form S :=
  ⟨f g.c,f g.x,f g.y,f g.z,f g.xx,f g.xy,f g.xz,f g.yy,f g.yz,f g.zz⟩
def Gap.map {R S : Type} (f : R → S) (g : Gap R) : Gap S :=
  ⟨g.base.map f,g.a.map f,g.b.map f⟩
def Plane.map {R S : Type} (f : R → S) (p : Plane R) : Plane S := ⟨f p.c,f p.a,f p.b⟩
def Test.map {R S : Type} (f : R → S) (w : Test R) : Test S :=
  ⟨w.gap.map f,w.top.map f,w.neighbors.map (Plane.map f)⟩

def InBox (p : Box) (v : Params ℝ) : Prop :=
  p.s.Has v.s ∧ p.a.Has v.a ∧ p.b.Has v.b ∧ p.x.Has v.x ∧ p.y.Has v.y ∧ p.z.Has v.z

noncomputable section

def Form.linear (v : Params ℝ) (f : Form ℝ) := f.x*v.x + f.y*v.y + f.z*v.z
def Form.quadratic (v : Params ℝ) (f : Form ℝ) :=
  f.xx*(v.x*v.x) + f.xy*(v.x*v.y) + f.xz*(v.x*v.z) +
    f.yy*(v.y*v.y) + f.yz*(v.y*v.z) + f.zz*(v.z*v.z)
def Form.eval (v : Params ℝ) (r : ℝ) (f : Form ℝ) :=
  f.c + r*(f.linear v + r*f.quadratic v)
def Gap.eval (v : Params ℝ) (r a b : ℝ) (g : Gap ℝ) :=
  g.base.eval v r + a*g.a.eval v r + b*g.b.eval v r
def Plane.eval (a b : ℝ) (f : Plane ℝ) := f.c + a*f.a + b*f.b

variable {p : Box} {v : Params ℝ}

theorem linear_has (hv : InBox p v) (f : Form Golden) :
    (lin p (f.map enclose)).Has ((f.map Golden.valHom).linear v) :=
  (((enclose_has _).mul hv.2.2.2.1).add ((enclose_has _).mul hv.2.2.2.2.1)).add
    ((enclose_has _).mul hv.2.2.2.2.2)

theorem quad_has (hv : InBox p v) (f : Form Golden) :
    (quad p (f.map enclose)).Has ((f.map Golden.valHom).quadratic v) := by
  obtain ⟨_,_,_,x,y,z⟩ := hv
  exact ((((((enclose_has _).mul x.sq).add ((enclose_has _).mul (x.mul y))).add
    ((enclose_has _).mul (x.mul z))).add ((enclose_has _).mul y.sq)).add
      ((enclose_has _).mul (y.mul z))).add ((enclose_has _).mul z.sq)

theorem split_mem (hv : InBox p v) (i : ℕ) :
    InBox (split p i false) v ∨ InBox (split p i true) v := by
  rcases le_total (v.get i * unit) ((((p.get i).lo+(p.get i).hi)/2:ℤ):ℝ) with hi|hi
  · left
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 =>
      simp [InBox,split,Params.get,Params.set,I.Has] at *
      tauto
  · right
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 =>
      simp [InBox,split,Params.get,Params.set,I.Has] at *
      tauto

end
end Icosahedral.Contact
end
