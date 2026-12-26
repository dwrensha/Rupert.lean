module
public import Nopert.DeltoidalHexecontahedron.LocalCheck

@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact

/-- Lower and upper slopes in thousandths, then inverse radius. -/
def limits (m : Nat) : Int × Int × Int × Int :=
  match m with
  | 8 => (275,410,140,64)
  | 9 => (320,410,50,50)
  | 10 => (340,400,30,50)
  | _ => (290,410,100,32)

def interval (l u d : Int) : I := ⟨l*unit/d,-(-u*unit/d)⟩

def initial (m j : Nat) : Box :=
  let f : I := ⟨-unit,unit⟩
  let l : I := ⟨0,unit⟩
  if m < 8 then
    (Params.mk l l l f f f).set j (pt 1)
  else
    let (a,b,c,k) := limits m
    ⟨interval 0 1 k,interval a b 1000,interval 0 c 1000,f,f,f⟩

def root (m i j : Nat) :=
  (initial m j).set (3+i/2) (pt (if i%2 = 0 then 1 else -1))

def Complete (m : Nat) : Prop := ∀ i : Fin 6, ∀ j : Fin 3, Certified m (root m i j)

end Icosahedral.DH.Local
end
