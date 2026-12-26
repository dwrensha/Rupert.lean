module
public import Nopert.DeltoidalHexecontahedron.Check
public import Nopert.Icosahedral.Contact.Interval
public import Nopert.Icosahedral.Contact.Transfer

@[expose] public section
namespace Icosahedral.DH
open Cayley.K Icosahedral.Contact

/-- The three half-turn axes used near the threefold corner. -/
def pin (i : Nat) : Fin 3 → Golden :=
  if i = 0 then ![⟨10,-2⟩,⟨-10,6⟩,20]
  else if i = 1 then ![⟨10,-2⟩,⟨10,-6⟩,20]
  else ![⟨20,-4⟩,0,⟨0,8⟩]

abbrev IV := Fin 3 → I
def crossI (a b : IV) : IV :=
  ![a 1*b 2 + -(a 2*b 1), a 2*b 0 + -(a 0*b 2), a 0*b 1 + -(a 1*b 0)]
def dotI (a b : IV) := a 0*b 0 + a 1*b 1 + a 2*b 2
def normI (a : IV) := (a 0).sq + (a 1).sq + (a 2).sq

/-- Scalar and vector parts (up to simultaneous sign) of H_n Cay(r) H_m. -/
def closeI (n r : IV) (i : Nat) (k : Int) : Bool :=
  let m := fun j => enclose (pin i j)
  let t := fun j => m j + crossI r m j
  let a := fun j => dotI r m * n j + -(crossI n t j)
  let w := dotI n t
  decide (0 < w.lo ∧ k*k*(normI a).hi ≤ w.sq.lo)

def rotationI (b : KBox) : IV :=
  let r := rangeI b 4
  let s := if b.face % 2 = 0 then r else -r
  let (x,y,z) := gFace b.face s (r*rangeI b 2) (r*rangeI b 3)
  ![x,y,z]

def redirect (b : KBox) (code : Nat) : Bool :=
  let u := rangeI b 0
  let v := rangeI b 1
  let d := pt 1 + -(u.sq + v.sq)
  let n : IV := ![pt 2*u,pt 2*v,d]
  let r := rotationI b
  let box (l h a c : Int) := slopes u d l h && slopes v d a c
  decide (p2 b.K * scale b = unit ∧ 0 < d.lo) &&
  match code with
  | 1 => box 0 50 0 50 && decide (400*(normI r).hi ≤ unit)
  | 2 => box 258 307 135 200 && decide (400*(normI r).hi ≤ unit)
  | 3 => box 275 410 0 140 && closeI n r 0 64
  | 4 => box 320 410 0 50 && closeI n r 1 50
  | 5 => box 340 400 0 30 && closeI n r 2 50
  | _ => box 290 410 0 100 && closeI n r 0 32

inductive ProofTree where
  | split (d : Nat) (l r : ProofTree)
  | gap (i : Nat) (p q : Sep.Normal)
  | domain (code : Nat)
  | localCase (code : Nat)

def check (b : KBox) : ProofTree → Bool
  | .split d l r => Nat.blt d 5 && check (b.split d).1 l && check (b.split d).2 r
  | .gap i p q => gap b false i p q
  | .domain code => if code = 115 then Sep.turn (Sep.cell b false) else Packed.domain b code
  | .localCase code => redirect b code

def Certified (b : KBox) : Prop := ∃ t, check b t = true

theorem chunk (b : KBox) (t : ProofTree) (h : check b t = true) : Certified b := ⟨t,h⟩

theorem join (b : KBox) (d : Nat) (hd : Nat.blt d 5 = true)
    (l : Certified (b.split d).1) (r : Certified (b.split d).2) : Certified b := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  exact ⟨.split d x y, by simp [check,hd,hx,hy]⟩
end Icosahedral.DH
end
