module
public import Nopert.Chiral.Check
public import Nopert.SnubCube.Check

/-! Use the packed single-grid checker wherever its rounding allowance fits.
The three-model test also handles exact ties between distinct vertices. -/
@[expose] public section
namespace SnubCube.FD
open Chiral

def points : List V3 := orbit 10000000000000000 18392867552141611 33829757679062375

def grid : Chiral.Packed.Grid := ⟨points, 24,
  Chiral.Packed.pack points (·.1), Chiral.Packed.pack points (·.2.1),
  Chiral.Packed.pack points (·.2.2), Chiral.Packed.pack points (fun _ => 1)⟩

def holeOK (b : Box) : Bool :=
  decide (b.face = 4 ∧ 9/32 + b.h 4 ≤ b.l 0 ∧ b.h 0 ≤ 1/2 ∧
    0 ≤ b.l 1 ∧ b.h 1 ≤ 1/64 ∧ 0 ≤ b.l 4 ∧ b.h 4 ≤ 3/16 ∧
    -1/128 ≤ b.l 2 * b.h 4 ∧ b.h 2 * b.h 4 ≤ 1/128 ∧
    -1/128 ≤ b.l 3 * b.h 4 ∧ b.h 3 * b.h 4 ≤ 1/128)

inductive Tree where
  | split (i : Nat) (l r : Tree)
  | hole
  | dom
  | packed (rs : List Chiral.Packed.Row)
  | cert (ts : List Term)

def Tree.check (b : Box) : Tree → Bool
  | .split i l r => decide (i < 5) && l.check (b.split i).1 && r.check (b.split i).2
  | .hole => holeOK b
  | .dom => decide (b.h 0 < b.l 1)
  | .packed rs => Chiral.Packed.cert grid b rs
  | .cert ts => certOKH b ts

/-- Each piece exports only the existence of an accepted tree. -/
def Certified (b : Box) : Prop := ∃ t : Tree, t.check b = true

theorem certified_chunk (b : Box) (t : Tree) (h : t.check b = true) : Certified b :=
  ⟨t, h⟩

theorem certified_split (b : Box) (i : Nat) (hi : decide (i < 5) = true)
    (hl : Certified (b.split i).1) (hr : Certified (b.split i).2) : Certified b := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  exact ⟨.split i l r, by simp [Tree.check, hi, hl, hr]⟩

end SnubCube.FD
end
