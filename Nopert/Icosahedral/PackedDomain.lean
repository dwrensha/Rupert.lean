module
public import Nopert.Icosahedral.GroupEndpointData
@[expose] public section
namespace Icosahedral.Packed
open Cayley.K

/-- Scaled trace difference for an arbitrary rational symmetry. `C` is the
transpose of the symmetry numerator, with common denominator `d`. -/
def orbitGen {R : Type} (add sub mul : R → R → R) (c : Int → R)
    (x : Fin 5 → R) (b : KBox) (half : Bool) (C : I9) (d : Int) : R :=
  let N := numGen add sub mul c x b
  let tr := add (add N.n00 N.n11) N.n22
  if half then
    let U := c (p2 b.K)
    let u := add (c (b.c.getD 0 0)) (mul (c (b.h.getD 0 0)) (x 0))
    let v := add (c (b.c.getD 1 0)) (mul (c (b.h.getD 1 0)) (x 1))
    let D := add (add (mul U U) (mul u u)) (mul v v)
    sub (frob add mul (hGen add sub mul c u v U) (m3 add mul c C (m3t N)))
      (mul (mul (c d) (mul D D)) tr)
  else sub (trGen add mul c C N) (mul (c d) tr)

def endpointOrbit (upper : Bool) (b : KBox) (half : Bool) (g : Nat) : Bool :=
  let C := Endpoint.groupTranspose upper g
  let d := 4 * Endpoint.denominator
  decide (orbitGen Nat.add Nat.add Nat.mul Int.natAbs (fun _ => 1) b half C d < 2^390) &&
    if half then decide (0 < qLower (orbitGen Int.add Int.sub Int.mul (fun z => z) qXv b half C d))
    else decide (0 < pLower (orbitGen Int.add Int.sub Int.mul (fun z => z) (fun i => pX i) b half C d))

/-- A lower-corner test for leaving the outer viewing chamber. -/
def endpointChamber (upper : Bool) (b : KBox) : Bool :=
  let u := b.c.getD 0 0 - b.h.getD 0 0
  let v := b.c.getD 1 0 - b.h.getD 1 0
  let U := p2 b.K
  let d := Endpoint.denominator
  let q := Endpoint.lower + if upper then 1 else 0
  decide (0 ≤ u ∧ 0 ≤ v) &&
    decide (0 < (3*d+q)*u*U + (d+q)*v*U + d*(u*u+v*v-U*U))

def domain (b : KBox) (code : Nat) : Bool :=
  decide (b.chart = 0 ∧ b.face < 6) &&
    if code = 0 then endpointChamber false b && endpointChamber true b
    else if code ≤ 120 then
      let half := 60 < code
      let g := (code - 1) % 60
      endpointOrbit false b half g && endpointOrbit true b half g
    else false

end Icosahedral.Packed
end
