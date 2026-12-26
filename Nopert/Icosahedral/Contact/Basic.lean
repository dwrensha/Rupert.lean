module

@[expose] public section

namespace Icosahedral.Contact

def unit : Int := 2^48

structure I where
  lo : Int
  hi : Int
deriving Inhabited, BEq

def pt (x : Int) : I := ⟨x*unit,x*unit⟩
def I.add (p q : I) : I := ⟨p.lo+q.lo,p.hi+q.hi⟩
def I.neg (p : I) : I := ⟨-p.hi,-p.lo⟩
def I.mul (p q : I) : I :=
  let a := p.lo*q.lo
  let b := p.lo*q.hi
  let c := p.hi*q.lo
  let d := p.hi*q.hi
  ⟨min (min a b) (min c d) / unit, -(-max (max a b) (max c d) / unit)⟩

instance : Add I := ⟨I.add⟩
instance : Mul I := ⟨I.mul⟩
instance : Neg I := ⟨I.neg⟩

def I.sq (p : I) : I :=
  let q := p * p
  ⟨max 0 q.lo, q.hi⟩

inductive Chart where | diagonal | lower | upper
deriving Inhabited, BEq, DecidableEq

/-- On the diagonal the transverse coordinates are just the rotation.
On the two other charts the first view coordinate is transverse as well. -/
structure Params (R : Type) where
  s : R
  a : R
  b : R
  x : R
  y : R
  z : R
deriving Inhabited

abbrev Box := Params I

def Params.get {R} (p : Params R) (i : Nat) : R :=
  match i with
  | 0 => p.s | 1 => p.a | 2 => p.b | 3 => p.x | 4 => p.y | _ => p.z

def Params.set {R} (p : Params R) (i : Nat) (v : R) : Params R :=
  match i with
  | 0 => {p with s := v} | 1 => {p with a := v} | 2 => {p with b := v}
  | 3 => {p with x := v} | 4 => {p with y := v} | _ => {p with z := v}

def split (p : Box) (i : Nat) (right : Bool) : Box :=
  let l := p.get i
  let m := (l.lo+l.hi)/2
  p.set i (if right then ⟨m,l.hi⟩ else ⟨l.lo,m⟩)

structure Form (R : Type) where
  c : R
  x : R
  y : R
  z : R
  xx : R
  xy : R
  xz : R
  yy : R
  yz : R
  zz : R
deriving Inhabited

structure Gap (R : Type) where
  base : Form R
  a : Form R
  b : Form R
deriving Inhabited

structure Plane (R : Type) where
  c : R
  a : R
  b : R
deriving Inhabited

structure Test (R : Type) where
  gap : Gap R
  top : Plane R
  neighbors : List (Plane R)
deriving Inhabited

def lin (p : Box) (f : Form I) := f.x*p.x + f.y*p.y + f.z*p.z
def quad (p : Box) (f : Form I) :=
  f.xx*p.x.sq + f.xy*(p.x*p.y) + f.xz*(p.x*p.z) +
    f.yy*p.y.sq + f.yz*(p.y*p.z) + f.zz*p.z.sq

end Icosahedral.Contact
end
