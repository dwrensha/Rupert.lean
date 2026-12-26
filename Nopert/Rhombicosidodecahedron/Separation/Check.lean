module
public import Nopert.Rhombicosidodecahedron.EndpointData
public import Nopert.Rhombicosidodecahedron.NeighborData
public import Nopert.Icosahedral.Separation.Check

@[expose] public section

namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley.K

def endpoint (c : Cell) (s : Nat) (w : Normal) (upper : Bool) : Bool :=
  let S := Endpoint.vertex upper s
  let T := Endpoint.vertex upper w.top
  let a := w.a
  let b := w.b
  let d := w.d
  (c.h.lo == c.U && c.h.hi == c.U || a*S.1+b*S.2.1 == a*T.1+b*T.2.1) &&
  c.h.ends fun m =>
    let f := score c.U a b d m
    decide (0 < f T) &&
      (List.range 4).all (fun k => decide (f (Endpoint.vertex upper
        (Support.neighbor w.top k)) ≤ f T)) &&
      rotation c a b d S T m

def valid (c : Cell) (s : Nat) (w : Normal) : Bool :=
  decide (w.top < 60) && endpoint c s w false && endpoint c s w true

def gap (b : KBox) (small : Bool) (s : Nat) (p q : Normal) : Bool :=
  let c := cell b small
  decide (s < 60 ∧ 0 ≤ c.h.lo ∧ 0 ≤ c.u.lo ∧ 0 ≤ c.v.lo ∧ 0 ≤ c.r.lo) &&
    viewTest c p.a p.b p.d && viewTest c (-q.a) (-q.b) (-q.d) &&
    valid c s p && valid c s q

end Icosahedral.RID.Sep
end
