module
public import Nopert.Icosahedral.Roots

@[expose] public section
namespace Icosahedral.RID
open Cayley.K

def cornerRoot (face chart : Nat) : KBox :=
  ⟨chart, face, 5, [16,16,if chart < 3 then 0 else 16,0,1],
    [16,16,if chart < 3 then 32 else 16,32,1]⟩

namespace Corner

/-- Coordinates for the five charts of the common corner scale. -/
def coordinates {R : Type} (mul : R → R → R) (c : Int → R) (x : Fin 5 → R)
    (face chart : Nat) : Fin 5 → R :=
  let fixed := min chart 3
  let ratio (i : Nat) := if i = fixed then c (if chart = 4 then -1 else 1)
    else x ⟨(if i < fixed then i else i-1)%5, Nat.mod_lt _ (by decide)⟩
  let u := mul (x 4) (ratio 0)
  let v := mul (x 4) (ratio 1)
  let rho := mul (x 4) (ratio 2)
  let cz := mul (x 4) (ratio 3)
  fun i => if i.val = 0 then u else if i.val = 1 then v else
    if i.val = 2 then (if face < 2 then x 3 else cz) else
    if i.val = 3 then (if face < 2 then cz else x 3) else rho

end Corner
end Icosahedral.RID
end
