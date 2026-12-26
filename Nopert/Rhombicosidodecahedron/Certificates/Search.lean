module
public import Nopert.Rhombicosidodecahedron.Separation.Tree
import Nopert.Icosahedral.EndpointData

/-!
# Reconstruct a pair of supporting normals from a vertex index

Only the split axes, domain codes and vertex indices are kept on disk.
Intersect the possible normals with a plane and repeatedly cut the polygon
at a violated inequality. Floating point guides the search. Every proposed
integer normal goes through the kernel checker.
-/

namespace Icosahedral.RID.Search
open Icosahedral.Sep Icosahedral.RID.Sep Cayley.K

structure V where
  x : Float
  y : Float
  z : Float
deriving Inhabited

@[inline] def V.dot (a b : V) := a.x*b.x+a.y*b.y+a.z*b.z
@[inline] def V.add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
@[inline] def V.sub (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
@[inline] def V.scale (a : V) (k : Float) : V := ⟨k*a.x,k*a.y,k*a.z⟩
@[inline] def V.atHeight (a : V) (h : Float) : V := ⟨a.x,a.y,h*a.z⟩
def V.unit (a : V) := a.scale (1 / (a.dot a).sqrt)
def V.cross (a b : V) : V := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def vertices := (Array.range 60).map fun i =>
  let f (j : Nat) := ((Endpoint.coord false j i + Endpoint.coord true j i).toFloat /
    (160 * Icosahedral.Endpoint.denominator.toFloat))
  V.mk (f 0) (f 1) (f 2)

def mirror := vertices.map fun s => Id.run do
  for t in vertices, i in [:vertices.size] do
    if s.x == t.x && s.y == t.y && s.z == -t.z then return i
  return 60

def start (small : Bool) (s : V) : Array V :=
  let (a,b,c) := if small then
      let a := (s.atHeight 0).unit
      (a,V.mk a.y (-a.x) 0,V.mk 0 0 1)
    else
      let b := (s.cross (if s.x.abs < 0.5 then ⟨1,0,0⟩ else ⟨0,1,0⟩)).unit
      (s.scale (1 / s.dot s),b,(s.cross b).unit)
  let pt (i j : Float) := (a.add (b.scale i)).add (c.scale j)
  #[pt 4 4,pt (-4) 4,pt (-4) (-4),pt 4 (-4)]

structure Box where
  small : Bool
  u : Float
  v : Float
  u' : Float
  v' : Float
  h : Array Float
  r : Array Float
  corners : Array V

def box (small : Bool) (b : KBox) : Box := Id.run do
  let c := cell b small
  let f (x : Int) := x.toFloat / c.U.toFloat
  let ends (i : Span) := if i.lo == i.hi then #[f i.lo] else #[f i.lo,f i.hi]
  let mut corners := #[]
  for x in ends c.x do
    for y in ends c.y do
      for z in ends c.z do corners := corners.push (V.mk x y z)
  return ⟨small,f c.u.lo,f c.v.lo,f c.u.hi,f c.v.hi,ends c.h,ends c.r,corners⟩

/-- Return the linear constraint with the smallest value at w. -/
def worst (b : Box) (i : Nat) (sign : Float) (w : V) : V × Nat := Id.run do
  let s := vertices[i]!
  let lo := b.h[0]!
  let hi := b.h.back!
  let u := if w.x*sign < 0 then b.u' else b.u
  let v := if w.y*sign < 0 then b.v' else b.v
  let z := if w.z*sign < 0 then 1-lo*lo*(b.u*b.u+b.v*b.v) else 1-hi*hi*(b.u'*b.u'+b.v'*b.v')
  let mut cut := (V.mk (2*u) (2*v) z).scale sign
  let high := w.atHeight hi
  let mut top := i
  if b.small then
    if high.dot vertices[mirror[i]!]! > high.dot s then top := mirror[i]!
  else
    for t in vertices, j in [:vertices.size] do
      if high.dot t > high.dot vertices[top]! then top := j
  let t := vertices[top]!
  let e := t.sub s
  if b.small then
    for k in [:4] do
      let j := Support.neighbor top k
      let d := t.sub vertices[j]!
      if w.dot (d.atHeight hi) < w.dot cut then cut := d.atHeight hi
      if j != mirror[top]! && w.dot (d.atHeight lo) < w.dot cut then cut := d.atHeight lo
  if w.dot cut < -0.7 then return (cut,top)
  for p in b.corners do
    let l0 := V.mk (2*s.z*p.y) (-2*s.z*p.x) 0
    let l1 := V.mk (-2*p.z*s.y) (2*p.z*s.x) (2*(p.x*s.y-p.y*s.x))
    let mut q := V.mk 0 0 0
    let mut best := 1e20
    for m in b.h do
      let mut penalty := (s.add t).atHeight m
      for a in #[V.mk (2*s.x) 0 0,V.mk 0 (2*s.y) 0,V.mk 0 0 (2*s.z*m)] do
        if w.dot a > w.dot penalty then penalty := a
      for l in b.h do
        let v := p.atHeight l
        let g := ((v.atHeight m).scale (2*s.dot v)).sub (penalty.scale (v.dot v))
        if w.dot g < best then
          best := w.dot g
          q := g
    for r in b.r do
      let slope := l1.add (q.scale r)
      let g := l0.add (slope.scale (if w.dot slope < 0 then hi else lo))
      let d := if s.z == 0 && b.small then slope else if r == 0 then g else g.sub (e.scale (1/r))
      if w.dot d < w.dot cut then cut := d
  if b.r[0]! == 0 && top != i && w.dot (s.sub t) < w.dot cut then cut := s.sub t
  return (cut,top)

def propose (b : Box) (i : Nat) (sign : Float) : Option Normal := Id.run do
  let eps := 1e-5
  let mut poly := start b.small vertices[i]!
  for _ in [:80] do
    if poly.isEmpty then break
    let w := (poly.foldl V.add ⟨0,0,0⟩).scale (1/poly.size.toUInt64.toFloat)
    let (d,top) := worst b i sign w
    if w.dot d ≥ eps-1e-12 then
      let z (x : Float) := (x*1e8).round.toInt64.toInt
      return some ⟨top,z w.x,z w.y,z w.z⟩
    let mut p := poly.back!
    let mut u := p.dot d - eps
    let mut next := #[]
    for t in poly do
      let v := t.dot d - eps
      if (u >= 0) != (v >= 0) then next := next.push (p.add ((t.sub p).scale (u/(u-v))))
      if v >= 0 then next := next.push t
      p := t
      u := v
    poly := next
  return none

public def witness (b : KBox) (small : Bool) (i : Nat) : Option Tree := do
  guard (i < 60)
  let c := box small b
  return .gap i (← propose c i 1) (← propose c i (-1))

end Icosahedral.RID.Search
