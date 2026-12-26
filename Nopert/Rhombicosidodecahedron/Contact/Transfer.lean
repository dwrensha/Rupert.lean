module
public import Nopert.Icosahedral.Contact.Transfer

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact
open Cayley.K Icosahedral.Sep

def signed {R} [Neg R] (f : Nat) (x : R) := if f = 4 then x else -x

def err (b : KBox) : I :=
  let r := rangeI b 4
  let g : I := ⟨629397181890196,629397181890197⟩
  let x := pt 10*(r*rangeI b 2)
  let y := pt 10*(r*rangeI b 3) + -signed b.face (pt 5 + -(pt 3*g))
  let z := pt 10*signed b.face r + -signed b.face (pt 5 + -g)
  x.sq + y.sq + z.sq

/-- Redirect a box to a contact chart. The slopes use thousandths and
the squared distance is scaled by 100 to clear the anchor's denominator. -/
def patch (b : KBox) : Bool :=
  let u := rangeI b 0
  let v := rangeI b 1
  let d := pt 1 + -(u.sq + v.sq)
  decide (p2 b.K * scale b = unit ∧ 0 < d.lo) &&
    ((decide (b.face = 1 ∧ 32*(rangeI b 4).hi ≤ unit) &&
      slopes u d 239 314 && slopes v d 134 208) ||
    (decide (b.face = 4 ∨ b.face = 5) &&
      ((slopes u d 0 41 && slopes v d 61 413 && decide (576*(err b).hi ≤ 100*unit)) ||
       (slopes u d 0 45 && slopes v d 407 590 && decide (256*(err b).hi ≤ 100*unit)))))

end Icosahedral.RID
end
