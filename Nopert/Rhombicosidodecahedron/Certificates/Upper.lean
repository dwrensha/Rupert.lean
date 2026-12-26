module
public import Nopert.Rhombicosidodecahedron.Contact.Sound
public import Nopert.Icosahedral.Contact.ToExpr
public meta import Nopert.Icosahedral.Contact.ToExpr
public meta import Nopert.Rhombicosidodecahedron.Certificates.ContactPlan

namespace Icosahedral.RID
open Icosahedral.Contact

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def upperTable : List (Test I) := eval% tests .upper
public theorem upperTable_eq : upperTable = tests .upper := by rfl

end Icosahedral.RID
