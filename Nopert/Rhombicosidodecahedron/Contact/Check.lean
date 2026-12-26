module
public import Nopert.Icosahedral.Contact.Basic

@[expose] public section

/-!
# Certificates at the additional contact configurations of the regular RID

The view is affine in two parameters, while the numerator of a rotated
vertex is quadratic in the other three. The checker keeps these degrees
separate until the two nonnegative scale parameters have been factored out.
-/

namespace Icosahedral.RID
open Icosahedral.Contact

def height : Chart → I
  | .lower => ⟨0, -(-unit / 24)⟩
  | _ => ⟨0, unit / 16⟩

def weight (m : Chart) (p : Box) : I :=
  if m == .diagonal then p.a else p.s*p.a

def plane (m : Chart) (p : Box) (f : Plane I) : I :=
  f.c + height m*(f.a*weight m p + f.b*p.b)

def bound (m : Chart) (p : Box) (f : Gap I) : I :=
  let h := height m
  let u := weight m p
  let v := p.b
  let t := lin p f.a*u + lin p f.b*v +
    p.s*(quad p f.base + h*(quad p f.a*u + quad p f.b*v))
  let l := lin p f.base + h*t
  f.base.c + h*(if m == .diagonal then f.a.c*p.a + f.b.c*v + p.s*l
    else f.b.c*v + p.s*(f.a.c*p.a+l))

def passes (m : Chart) (p : Box) (w : Test I) : Bool :=
  decide (0 ≤ (bound m p w.gap).lo) && decide (0 < (plane m p w.top).lo) &&
    w.neighbors.all (fun f => decide (0 ≤ (plane m p f).lo))

/-- On the upper chart a half-turn about the view and an inner symmetry
give another representation. We use the one with smaller Cayley radius. -/
def better (p : Box) : I :=
  let t := pt 3*p.b;
  -(pt 4*t)*p.s*p.x + p.s.sq*p.a*(pt 10*p.y + -(pt 4*p.a)) + -(t.sq)

inductive Tree where
  | split (axis : Nat) (left right : Tree)
  | contact (index : Nat)
  | switch

def check (tests : List (Test I)) (m : Chart) (p : Box) : Tree → Bool
  | .split i l r => check tests m (split p i false) l && check tests m (split p i true) r
  | .contact i => passes m p (tests.getD i default)
  | .switch => m == .upper && decide (0 < (better p).lo)

end Icosahedral.RID
end
