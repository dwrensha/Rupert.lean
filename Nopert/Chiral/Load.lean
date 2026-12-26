module
public import Nopert.Chiral.Check
public meta import Nopert.Chiral.Check
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/- Shared term decoding and expression construction, adapted from
NopertTriakisTetrahedron's FDKernel/Prove.lean (Apache-2.0). -/
namespace Chiral.Packed
open Lean Elab

public meta section

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def listE (ty : Name) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ty) x t)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ty))

private def ratE (x : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (intE x.num) (mkRawNatLit x.den)

def boxE (b : Box) : Expr :=
  mkApp3 (mkConst ``Box.mk) (mkRawNatLit b.face)
    (listE ``Rat (b.lo.map ratE)) (listE ``Rat (b.hi.map ratE))

def termE (t : Chiral.Term) : Expr :=
  let w := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Int) (mkConst ``Int)
    (intE t.w.1) (intE t.w.2)
  mkApp2 (mkConst ``Chiral.Term.mk) w (mkRawNatLit t.s)

def rowE (r : Row) : Expr :=
  mkApp5 (mkConst ``Row.mk) (termE r.term) (intE r.h00) (intE r.h10) (intE r.h01) (intE r.h11)

def reflTrue := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

def term? (s : String) : Option Chiral.Term := do
  let [i,x,y] := s.splitOn ":" | none
  return ⟨(← x.toInt?, ← y.toInt?), ← i.toNat?⟩

/-- Guess the tight support bounds by enumeration. Only the conclusions
of the packed inequalities are used by the proof. -/
def makeRow (g : Grid) (b : Box) (t : Chiral.Term) : Row :=
  let p := b.A 0
  let q := b.A 1
  let d := (b.den : Int)
  let h := fun p q =>
    let a := -t.w.1*p-t.w.2*q
    let c := t.w.1*d
    let e := t.w.2*d
    let margin := 4*mass t*d
    g.vs.zipIdx.foldl (fun m (X,i) =>
      max m (a*X.1+c*X.2.1+e*X.2.2 + if i = t.s then 0 else margin)) 0
  ⟨t,h p q,h (p+b.B 0) q,h p (q+b.B 1),h (p+b.B 0) (q+b.B 1)⟩

end
end Chiral.Packed
