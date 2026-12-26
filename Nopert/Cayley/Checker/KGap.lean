module

@[expose] public section

/-!
# Dyadic boxes for the kernel checker

Boxes store integer centers and radii over `U = 2^K`. Splitting halves one radius, doubling the
common scale first when that radius is odd.
-/

namespace Cayley.K

/-- A box with integer coordinates over `2^K`. -/
structure KBox where
  chart : Nat
  face : Nat
  K : Nat
  c : List Int
  h : List Int
deriving Inhabited

/-- `2^k` as an integer. -/
def p2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

/-- Halve the radius in direction `d`. -/
def KBox.split (b : KBox) (d : Nat) : KBox × KBox :=
  let hd := b.h.getD d 0
  let cd := b.c.getD d 0
  if hd.toNat % 2 = 0 then
    let h' := hd / 2
    ({ b with c := b.c.set d (cd - h'), h := b.h.set d h' },
     { b with c := b.c.set d (cd + h'), h := b.h.set d h' })
  else
    let c2 := b.c.map (2 * ·)
    let h2 := b.h.map (2 * ·)
    ({ b with K := b.K + 1, c := c2.set d (2 * cd - hd), h := h2.set d hd },
     { b with K := b.K + 1, c := c2.set d (2 * cd + hd), h := h2.set d hd })

/-- The blow-up direction on cube face `face`, with sign entry `sg`. -/
def gFace {R : Type} (face : Nat) (sg s0 s1 : R) : R × R × R :=
  if face / 2 = 0 then (sg, s0, s1) else if face / 2 = 1 then (s1, sg, s0) else (s0, s1, sg)

end Cayley.K
