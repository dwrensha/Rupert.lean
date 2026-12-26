module
public import Nopert.Icosahedral.Contact.ToExpr
public import Nopert.Rhombicosidodecahedron.Contact.Check
public meta import Nopert.Rhombicosidodecahedron.Contact.Check

namespace Icosahedral.RID
open Icosahedral.Contact
public section

deriving instance Lean.ToExpr for Tree

meta def decode : Nat → List Char → Option (Tree × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    if c == '!' then return (.switch,cs)
    if !c.isDigit then return (.contact (c.toNat - 97),cs)
    let (l,xs) ← decode n cs
    let (r,ys) ← decode n xs
    return (.split (c.toNat - 48) l r,ys)

end
end Icosahedral.RID
