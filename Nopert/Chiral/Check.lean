module
public import Nopert.Chiral.Expressions

/-! Packed support certificates. Each term bounds the outer support
at all four corners of the view rectangle. -/
@[expose] public section
namespace Chiral.Packed

def base : Nat := 2^144
def bias : Int := 2^143
def limit : Int := 10^17
def scale : Int := 10^16

def pack (vs : List V3) (f : V3 → Int) : Int :=
  vs.foldr (fun v acc => f v + (base:Int)*acc) 0

structure Grid where
  vs : List V3
  n : Nat
  px : Int
  py : Int
  pz : Int
  ones : Int

def Grid.ofList (vs : List V3) : Grid :=
  ⟨vs, vs.length, pack vs (·.1), pack vs (·.2.1), pack vs (·.2.2), pack vs (fun _ => 1)⟩

structure Row where
  term : Term
  h00 : Int
  h10 : Int
  h01 : Int
  h11 : Int

def mass (t : Term) : Int := t.w.1.natAbs + (t.w.2.natAbs : Int)

/-- Each lane is the slack in one support inequality, biased so the top
bit certifies its sign. Allow a coordinate error of one unit at both ends
of each comparison, except for a vertex compared with itself. -/
def test (g : Grid) (t : Term) (d p q h : Int) : Bool :=
  let a := -t.w.1*p - t.w.2*q
  let b := t.w.1*d
  let c := t.w.2*d
  let E := 4*mass t*d
  let u := (bias+h-E)*g.ones - a*g.px - b*g.py - c*g.pz + E*(base:Int)^t.s
  let mask := (bias*g.ones).toNat
  decide ((h.natAbs:Int) + (E.natAbs:Int) +
    limit*((a.natAbs:Int) + b.natAbs + c.natAbs) < bias) &&
    ((u.toNat &&& mask) == mask)

def rowOK (g : Grid) (b : Box) (r : Row) : Bool :=
  let p := b.A 0
  let q := b.A 1
  let d := (b.den:Int)
  decide (r.term.w ≠ (0,0) ∧ r.term.s < g.n) &&
  test g r.term d p q r.h00 && test g r.term d (p+b.B 0) q r.h10 &&
  test g r.term d p (q+b.B 1) r.h01 && test g r.term d (p+b.B 0) (q+b.B 1) r.h11

def outer (rs : List Row) : Ex :=
  .add (.mul (.aff 0 (rs.map Row.h00).sum (rs.map Row.h10).sum) (.aff 1 1 0))
       (.mul (.aff 0 (rs.map Row.h01).sum (rs.map Row.h11).sum) (.aff 1 0 1))

def radius (b : Box) : Ex :=
  .mul (b.hom 4) (.smul b.den (.mul (one1 2) (one1 3)))

/-- Subtract a safety margin proportional to the rotation radius. At
radius zero the two instances of the same vertex cancel exactly. -/
def gap (g : Grid) (b : Box) (rs : List Row) : Ex :=
  let ts := rs.map Row.term
  let err := Ex.smul (32*(ts.map mass).sum) (.mul b.viewH.2.2 (.mul b.liftH.1 (radius b)))
  (gapPolynomial b ts g.vs (outer rs)).sub err

def cert (g : Grid) (b : Box) (rs : List Row) : Bool :=
  !rs.isEmpty && rs.all (rowOK g b) &&
  ((rs.map (fun r => r.term.w.1)).sum == 0) && ((rs.map (fun r => r.term.w.2)).sum == 0) &&
  (gap g b rs).nonnegWithDegrees gapDegree

end Chiral.Packed
end
