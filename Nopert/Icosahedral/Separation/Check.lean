module
public import Nopert.Cayley.Checker.KTree

@[expose] public section

/-!
# Two supporting normals for a box of poses

Use the common denominator U throughout. In the global chart h = 1. In a
local chart the view parameters are h u, h v and the Cayley vector is
h r (x,y,h z). A normal has the form (a,b,h d). Keeping h explicit lets
the same test handle both kinds of chart, including their limiting faces.
-/
namespace Icosahedral.Sep
open Cayley.K

abbrev Triple (R : Type) := R × R × R

structure Normal where
  top : Nat
  a : Int
  b : Int
  d : Int
deriving Inhabited

structure Span where
  lo : Int
  hi : Int

def Span.ends (s : Span) (f : Int → Bool) : Bool :=
  f s.lo && (s.lo == s.hi || f s.hi)

def fixed (x : Int) : Span := ⟨x,x⟩

structure Cell where
  U : Int
  u : Span
  v : Span
  x : Span
  y : Span
  z : Span
  r : Span
  h : Span

def span (b : KBox) (i : Nat) : Span :=
  let c := b.c.getD i 0
  let h := b.h.getD i 0
  ⟨c-h,c+h⟩

def cell (b : KBox) (small : Bool) : Cell :=
  let U := p2 b.K
  let s := fixed (if b.face % 2 = 0 then U else -U)
  if small then
    let j := min b.chart 3
    let ratio (i : Nat) := if i = j then fixed (if b.chart = 4 then -U else U)
      else span b ((if i < j then i else i-1)%5)
    ⟨U,ratio 0,ratio 1,if b.face < 2 then s else span b 3,
      if b.face < 2 then span b 3 else s, ratio 3, ratio 2, span b 4⟩
  else
    let (x,y,z) := gFace b.face s (span b 2) (span b 3)
    ⟨U,span b 0,span b 1,x,y,z,span b 4,fixed U⟩

def viewTest (c : Cell) (a b d : Int) : Bool :=
  let U := c.U
  let u := if d < 0 then c.u.lo else c.u.hi
  let v := if d < 0 then c.v.lo else c.v.hi
  let h := if d < 0 then c.h.lo else c.h.hi
  decide (0 < 2*U^3*(min (a*c.u.lo) (a*c.u.hi) + min (b*c.v.lo) (b*c.v.hi)) +
    d*(U^4 - h*h*(u*u+v*v)))

section
variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 2]

def score (U a b d m : R) (S : Triple R) := U*(a*S.1+b*S.2.1)+m*d*S.2.2

def linear (U a b d x y z h : R) (S : Triple R) :=
  2*(U*S.2.2*(a*y-b*x) + h*(z*(b*S.1-a*S.2.1)+d*(x*S.2.1-y*S.1)))

def quad (U a b d m M x y z l : R) (S : Triple R) :=
  let X := U*x
  let Y := U*y
  let Z := l*z
  2*(U*(a*X+b*Y)+m*d*Z)*(S.1*X+S.2.1*Y+S.2.2*Z) - M*(X*X+Y*Y+Z*Z)

end

/-- Enlarge the diagonal penalty just enough to make the quadratic
separately concave in each of the face coordinates. -/
def penalty (U a b d m : Int) (S T : Triple Int) :=
  max (score U a b d m S + score U a b d m T)
    (max (2*U*a*S.1) (max (2*U*b*S.2.1) (2*m*d*S.2.2)))

def rotation (c : Cell) (a b d : Int) (S T : Triple Int) (m : Int) : Bool :=
  let U := c.U
  let M := penalty U a b d m S T
  let E := score 1 a b d 1 T - score 1 a b d 1 S
  decide (0 ≤ E) &&
  c.x.ends fun x => c.y.ends fun y => c.z.ends fun z =>
    c.h.ends fun l =>
      let J := quad U a b d m M x y z l S
      c.h.ends fun h =>
        let L := U^5 * linear U a b d x y z h S
        c.r.ends fun r =>
          let G := L + h*r*J
          decide (0 ≤ G ∧ E*U^8 ≤ r*G)

/-- The half-turn about the view followed by the z-axis symmetry improves
the trace. The common square of the corner scale cancels. -/
def turn (c : Cell) : Bool :=
  c.u.ends fun u => c.v.ends fun v => c.x.ends fun x => c.y.ends fun y =>
    c.r.ends fun r => decide (c.U*(u*u+v*v) < r*(u*y-v*x))

end Icosahedral.Sep
end
