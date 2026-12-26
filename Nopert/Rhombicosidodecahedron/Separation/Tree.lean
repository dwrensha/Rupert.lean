module
public import Nopert.Rhombicosidodecahedron.Contact.Transfer
public import Nopert.Rhombicosidodecahedron.Separation.Check
public import Nopert.Icosahedral.PackedDomain

@[expose] public section
namespace Icosahedral.RID.Sep
open Icosahedral.Sep
open Cayley.K

def hole (b : KBox) : Bool :=
  decide (b.chart = 0 ∧ b.face < 4 ∧
    16*(b.c.getD 0 0+b.h.getD 0 0) ≤ 2^b.K ∧
    16*(b.c.getD 1 0+b.h.getD 1 0) ≤ 2^b.K ∧
    16*(b.c.getD 4 0+b.h.getD 4 0) ≤ 2^b.K ∧
    16*((Int.ofNat (b.c.getD (if b.face < 2 then 3 else 2) 0).natAbs)+
      b.h.getD (if b.face < 2 then 3 else 2) 0) ≤ 2^b.K)

inductive Tree where
  | split (d : Nat) (left right : Tree)
  | gap (s : Nat) (p q : Normal)
  | domain (code : Nat)
  | hole
  | patch

def check (small : Bool) (b : KBox) : Tree → Bool
  | .split d l r => Nat.blt d 5 && check small (b.split d).1 l && check small (b.split d).2 r
  | .gap s p q => gap b small s p q
  | .domain code => if small || code = 115 then turn (cell b small) else Packed.domain b code
  | .hole => !small && hole b
  | .patch => !small && RID.patch b

def Certified (small : Bool) (b : KBox) : Prop := ∃ t, check small b t = true

theorem chunk (small : Bool) (b : KBox) (t : Tree) (h : check small b t = true) :
    Certified small b := ⟨t,h⟩

theorem join (small : Bool) (b : KBox) (d : Nat) (hd : Nat.blt d 5 = true)
    (l : Certified small (b.split d).1) (r : Certified small (b.split d).2) : Certified small b := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  exact ⟨.split d x y, by simp [check,hd,hx,hy]⟩

end Icosahedral.RID.Sep
end
