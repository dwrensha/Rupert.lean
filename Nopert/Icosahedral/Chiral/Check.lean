module
public import Nopert.Chiral.Check

/-! The icosahedral viewing chamber, rotation cell and subdivision trees. -/
@[expose] public section
namespace IcoChiral
open Chiral Chiral.Packed

def lower (b : Box) (i : Nat) : Rat := max 0 (max (b.l i) (-b.h i))

def lengths (b : Box) : Fin 3 → Rat :=
  let a := lower b 2
  let c := lower b 3
  match b.face / 2 with
  | 0 => fun i => if i = 0 then 1 else if i = 1 then a else c
  | 1 => fun i => if i = 0 then a else if i = 1 then 1 else c
  | _ => fun i => if i = 0 then a else if i = 1 then c else 1

def outRot (b : Box) (i : Fin 3) : Bool :=
  decide (0 ≤ b.l 4 ∧ 61804 < (161803*lengths b i + 100000*lengths b (i+2))*b.l 4)

def outView (b : Box) : Bool :=
  decide (100000 < 261803*b.l 0 + 161803*b.l 1)

inductive Tree where
  | split (i : Nat) (l r : Tree)
  | rot (i : Fin 3)
  | dom
  | leaf (rs : List Row)

def Tree.ok (g : Grid) (b : Box) : Tree → Bool
  | .split i l r => l.ok g (b.split i).1 && r.ok g (b.split i).2
  | .rot i => outRot b i
  | .dom => outView b
  | .leaf rs => cert g b rs

def Checked (g : Grid) (b : Box) : Prop := ∃ t : Tree, t.ok g b = true

theorem chunk (g : Grid) (b : Box) (t : Tree) (h : t.ok g b = true) : Checked g b := ⟨t,h⟩

theorem join (g : Grid) (b : Box) (i : Nat)
    (hl : Checked g (b.split i).1) (hr : Checked g (b.split i).2) : Checked g b := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.split i l r,by simp [Tree.ok,hl,hr]⟩

def root (f : Nat) : Box := ⟨f,[0,0,-1,-1,0],[25/64,5/8,1,1,25/64]⟩

end IcoChiral
end
