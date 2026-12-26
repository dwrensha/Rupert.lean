module
public import Nopert.Icosahedral.Roots

@[expose] public section
namespace Icosahedral.RID
open Cayley.K

def cornerRoot (face chart : Nat) : KBox :=
  ⟨chart, face, 5, [16,16,if chart < 3 then 0 else 16,0,1],
    [16,16,if chart < 3 then 32 else 16,32,1]⟩

end Icosahedral.RID
end
