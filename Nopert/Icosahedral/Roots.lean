module
public import Nopert.Cayley.Checker.KTree

@[expose] public section
namespace Icosahedral
open Cayley.K

def globalRoot (face : Nat) : KBox :=
  ⟨0, face, 5, [4,5,0,0,16], [4,5,32,32,16]⟩

end Icosahedral
end
