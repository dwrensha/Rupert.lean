module
public import Nopert.DeltoidalHexecontahedron.Roots
public meta import Nopert.DeltoidalHexecontahedron.Roots
public import Nopert.Icosahedral.Contact.ToExpr

namespace Icosahedral.DH.Local
public section
deriving instance Lean.ToExpr for Tree

/-- Preorder. Digits split the box. Other characters index supporting
lines, with + for a pair and ! for switching the center. -/
private meta def decode : Nat → List Char → Option (Tree × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    if c == '!' then return (.switch,cs)
    if c == '+' then
      let i::j::xs := cs | none
      return (.both (i.toNat-97) (j.toNat-97), xs)
    if !c.isDigit then return (.single (c.toNat-97),cs)
    let (l,xs) ← decode n cs
    let (r,ys) ← decode n xs
    return (.split (c.toNat-48) l r,ys)

meta def tree (s : String) : Tree :=
  match decode 100 s.toList with
  | some (t,[]) => t
  | _ => .switch
end
end Icosahedral.DH.Local
