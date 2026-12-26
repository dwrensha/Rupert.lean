module
public import Nopert.SnubCube.Check
public import Mathlib.Algebra.Ring.Int.Defs

/-!
The continuous family of boundary contacts lies in the positive z chart.
A row tests vertex i against vertex j with normal (a+bq,c). We sum
rows with their weights already incorporated into a,b,c. In the two
outer regions we extract H = p*t²-1-z*(p+t²) from the gap.
-/
@[expose] public section
namespace SnubCube.Contact
open Chiral
open FD

structure Row where
  i : Fin 24
  j : Fin 24
  a : Int
  b : Int
  c : Int
deriving Repr

/-- Modes 0 and 1 have H ≤ 0 and H ≥ 0 respectively. Mode 2 is
the region p ≤ 1/t² + 2q where the left support changes. -/
def valid (m : Nat) (r : Row) : Prop :=
  r.c ≠ 0 ∧
  ((r.i = r.j ∧ (r.a = 0 ∨ r.i = 14 ∨ r.i = 13 ∨
    (m = 2 ∧ r.i = 11 ∧ r.a < 0 ∧ r.b = 0 ∧ r.c = -2*r.a))) ∨
   (m = 0 ∧ r.b = 0 ∧ ((r.i = 8 ∧ r.j = 2 ∧ 0 < r.a ∧ 0 < r.c) ∨
    (r.i = 11 ∧ r.j = 1 ∧ r.a < 0 ∧ r.c = -2*r.a))))

instance (m : Nat) (r : Row) : Decidable (valid m r) := by unfold valid; infer_instance

def skip (r : Row) (n : Fin 24) : Bool :=
  if r.i = r.j then r.i == 11 && r.a != 0 && n == 1 else r.i == n

def raw {R : Type} [CommRing R] (r : Row) (p q : R) (X : R × R × R) : R :=
  let A := 128*r.a + r.b*q
  (-A*p-128*r.c*q)*X.1 + 128*A*X.2.1 + 128*128*r.c*X.2.2

def supports (r : Row) : Bool :=
  models.all fun vs => [36,64].all fun p => [0,2].all fun q =>
    let f := fun i : Fin 24 => raw r p q (vs.getD i (0,0,0))
    (List.finRange 24).all fun i => skip r i || decide (f i ≤ f r.j)

inductive Col | X | Y | Q | H | E
deriving Repr, DecidableEq

def Row.s (r : Row) : Int := if r.i = 14 then 1 else if r.i = 13 then -1 else 0
def Row.e (r : Row) : Int := if r.i = r.j then 0 else if r.i = 8 then r.a else -r.a
def Row.k (r : Row) : Int := if r.i = r.j then 0 else if r.i = 8 then r.c else -r.c
def Row.bv (r : Row) : Int := if r.i = 14 ∨ r.i = 13 then 0 else r.b
def Row.cv (r : Row) : Int := if r.i = r.j then r.c else 0

/-- Coefficients of the gap, scaled by 3·128³. The five chart
arguments are in units of 1/128. o and t are the first two seed
coordinates, with the same scale as the vertex (u,v,w). -/
def coef {R : Type} [CommRing R] (m : Nat) (r : Row) (col : Col)
    (p q x y z o t u v w : R) : R :=
  let d : R := 128
  let A := d*r.a + r.b*q
  let J := d*v+u*z
  let G := d*(d*u-v*z)+p*J
  let δ := r.e*(d*(t-o)-(t+o)*p)-r.k*q*(o+t)
  match col with
  | .X =>
    let L := w*z+v*y
    6*(A*(d*(-d*w+u*y-v*x)-p*L) + d*r.c*(d*(J-w*x)-q*L)) + 3*d*x*δ
  | .Y =>
    let L := d*w-u*y
    6*(A*(d*w*z-p*L)+d*r.c*(d*(-d*u+z*v-w*y)-q*L)) + 3*d*y*δ
  | .Q => if m = 2 then 0 else
    d*(6*(r.bv*G+d*r.cv*J)+r.k*d*(6*(t*d+z*o)-16*d*(o+t)))
  | .H => if m = 2 then 6*(A*G+d*r.c*q*J) else
    d*(6*r.s*A*(if m = 1 then d else -z)*o+3*d*r.e*(t-o)*(d-z))
  | .E => -r.k*o*d*d*d

structure Block where
  m : Nat
  sx : Int
  sy : Int
  pl : Int
  ph : Int
  zl : Int
  zh : Int
  rows : List Row

def Block.total (B : Block) (vs : List V3) (col : Col) (p q x y z : Int) : Int :=
  (B.rows.map fun r =>
    let X := vs.getD r.i (0,0,0)
    let T := vs.getD 0 (0,0,0)
    coef B.m r col p q x y z T.2.1 T.1 X.1 X.2.1 X.2.2).sum

def Block.verify (B : Block) : Bool :=
  !B.rows.isEmpty && B.rows.all (fun r => decide (valid B.m r) && supports r) &&
  ((B.rows.map Row.a).sum == 0) && ((B.rows.map Row.b).sum == 0) &&
  ((B.rows.map Row.c).sum == 0) &&
  models.all fun vs => [B.pl,B.ph].all fun p => [0,2].all fun q =>
  [0,B.sx].all fun x => [0,B.sy].all fun y => [B.zl,B.zh].all fun z =>
  let f := fun col => B.total vs col p q x y z
  decide (0 ≤ B.sx*f .X ∧ 0 ≤ B.sy*f .Y ∧ 0 ≤ f .Q ∧ 0 ≤ f .H ∧ 0 ≤ f .E)

end SnubCube.Contact
end
