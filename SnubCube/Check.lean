module
public import Nopert.Chiral.Expressions

/-! The snub cube's three integer models and the root boxes for its viewing region. -/
@[expose] public section
namespace SnubCube.FD
open Chiral

local notation "ℕ" => Nat

/-- The orbit of (t,1,-t²). The three arguments stand for 1,t,t². -/
def orbit {R : Type} [Neg R] (d t u : R) : List (R × R × R) :=
  [(t,d,-u),(t,-d,u),(-t,d,u),(-t,-d,-u),
   (t,u,d),(t,-u,-d),(-t,u,-d),(-t,-u,d),
   (d,t,u),(d,-t,-u),(-d,t,-u),(-d,-t,u),
   (d,u,-t),(d,-u,t),(-d,u,t),(-d,-u,-t),
   (u,t,-d),(u,-t,d),(-u,t,d),(-u,-t,-d),
   (u,d,t),(u,-d,-t),(-u,d,-t),(-u,-d,t)]

/-- Three integer models enclosing the algebraic seed after scaling. -/
def models : List (List V3) :=
  let d : Int := 1000000000000
  let t : Int := 1839286755214
  let u : Int := 3382975767906
  [orbit d t u, orbit d (t+1) u, orbit d t (u+1)]

def certOKH (b : Box) (ts : List Term) : Bool :=
  !ts.isEmpty && ts.all (fun t => t.w ≠ (0,0) ∧ t.s < 24) &&
  ((ts.map (·.w.1)).sum == 0) && ((ts.map (·.w.2)).sum == 0) &&
  models.all fun vs => (gapE b ts vs).nonnegWithDegrees gapDegree

def rootBox (f : ℕ) : Box :=
  ⟨f, [0,0,-1,-1,0], [1,1,1,1,27/64]⟩

end SnubCube.FD
