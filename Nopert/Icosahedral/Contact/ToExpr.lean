module
public import Lean.ToExpr
public import Nopert.Icosahedral.Contact.Basic
public import Mathlib.Tactic.Eval

namespace Icosahedral.Contact
public section
deriving instance Lean.ToExpr for I
deriving instance Lean.ToExpr for Form
deriving instance Lean.ToExpr for Gap
deriving instance Lean.ToExpr for Plane
deriving instance Lean.ToExpr for Test
deriving instance Lean.ToExpr for Params

end
end Icosahedral.Contact
