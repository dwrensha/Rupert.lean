module
public import Nopert.DeltoidalHexecontahedron.Contact
@[expose] public section
namespace Icosahedral.DH.Local
open Icosahedral.Contact

def height (m : Nat) : I := if m < 8 then ⟨0,-(-unit/20)⟩ else pt 1

def supportI (m : Nat) (p : Box) (w : Test I) : Bool :=
  let f (a : Plane I) := a.c + height m*(a.a*p.a + a.b*p.b)
  decide (0 < (f w.top).lo) && w.neighbors.all fun g => decide (0 ≤ (f g).lo)

def rest (m : Nat) (p : Box) (f : Gap I) :=
  lin p f.a*p.a + lin p f.b*p.b +
    p.s*(quad p f.base + height m*(quad p f.a*p.a + quad p f.b*p.b))

def bound (m : Nat) (p : Box) (f : Gap I) :=
  f.base.c + height m*(f.a.c*p.a + f.b.c*p.b +
    p.s*(lin p f.base + height m*rest m p f))

def weak (p : Box) (f : Gap I) :=
  decide (0 ≤ f.base.c.lo ∧ 0 ≤ (f.a.c*p.a + f.b.c*p.b).lo ∧
    0 ≤ (f.base.x*p.x + f.base.y*p.y).lo)

/-- Two base linear forms with opposite z-coefficients. Their positive
combination cancels the first variation exactly. -/
def pair (m : Nat) (p : Box) (f g : Gap I) : Bool :=
  weak p f && weak p g && decide (0 < f.base.z.lo ∧ g.base.z.hi < 0 ∧
    0 ≤ (f.base.z*rest m p g + -g.base.z*rest m p f).lo)

/-- The alternative obtained by a half-turn about the view is closer
to the other center. The square of the common scale has been removed.
Reuses `Form` slots: `(xx, xy, xz)` hold `(a², ab, b²)` coefficients and
`(yy, yz, zz, c)` hold `(s·a·x, s·a·y, s·b·x, s·b·y)` coefficients. -/
def turnForm (m : Nat) : Form Golden :=
  let a := X m
  let b := Y m
  let j := cp (J m) (N m)
  let k := cp (K m) (N m)
  ⟨2*(b ⬝ᵥ k),0,0,0, -20*(a ⬝ᵥ a), -40*(a ⬝ᵥ b), -20*(b ⬝ᵥ b),
    2*(a ⬝ᵥ j),2*(a ⬝ᵥ k),2*(b ⬝ᵥ j)⟩

def turnI (p : Box) (f : Form I) :=
  f.xx*p.a.sq + f.xz*p.b.sq + f.xy*p.a*p.b +
    p.s*(p.a*(f.yy*p.x + f.yz*p.y) + p.b*(f.zz*p.x + f.c*p.y))

inductive Tree where
  | split (d : Nat) (l r : Tree)
  | single (i : Nat)
  | both (i j : Nat)
  | switch

def tests (m : Nat) (ws : List Contact) :=
  ws.map fun w => (makeTest m w).map enclose

def check (m : Nat) (ts : List (Test I)) (p : Box) : Tree → Bool
  | .split i l r => check m ts (split p i false) l && check m ts (split p i true) r
  | .single i => match ts[i]? with
    | some w => supportI m p w && decide (0 ≤ (bound m p w.gap).lo)
    | none => false
  | .both i j => match ts[i]?,ts[j]? with
    | some w, some t => supportI m p w && supportI m p t && pair m p w.gap t.gap
    | _, _ => false
  | .switch => decide (m < 8 ∧ 0 < (turnI p ((turnForm m).map enclose)).lo)

def Certified (m : Nat) (p : Box) : Prop := ∃ ws t, check m (tests m ws) p t = true

end Icosahedral.DH.Local
end
