module
public import Nopert.Icosahedral.Separation.Check
public import Nopert.Icosahedral.Contact.Basic

@[expose] public section
namespace Icosahedral.Contact
open Cayley.K Icosahedral.Sep

def scale (b : KBox) : Int := 2^(48-b.K)

def rangeI (b : KBox) (i : Nat) : I :=
  ⟨(span b i).lo * scale b, (span b i).hi * scale b⟩

def slopes (u d : I) (l h : Int) : Bool :=
  decide (0 ≤ (pt 2000*u + -(pt l*d)).lo ∧ 0 ≤ (pt h*d + -(pt 2000*u)).lo)

end Icosahedral.Contact
end
