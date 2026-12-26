module
public import Nopert.DeltoidalHexecontahedron.SupportData
public import Nopert.DeltoidalHexecontahedron.Geometry
public import Nopert.Icosahedral.Contact.Frame

@[expose] public section
namespace Icosahedral.DH.Local
open Matrix Cayley Icosahedral.Contact

/-- The three half-turn axes used near the threefold corner. -/
def pin (i : Nat) : Z :=
  if i = 0 then Icosahedral.Contact.N .diagonal
  else if i = 1 then ![⟨10,-2⟩,⟨10,-6⟩,20]
  else ![⟨20,-4⟩,0,⟨0,8⟩]

/-- Charts 0–1 at the twofold axis, 2–4 at the exceptional chamber wall view,
5–7 at its half-turn, and 8–11 along the families of edge contacts.
All frame vectors and rotation matrices are scaled by 20. -/
def center (i : Nat) : Matrix (Fin 3) (Fin 3) Golden :=
  if i = 0 then
    !![⟨-15,-1⟩,⟨-5,3⟩,10; ⟨-5,3⟩,⟨-10,-4⟩,⟨-5,5⟩;10,⟨-5,5⟩,⟨5,5⟩]
  else if i = 1 then
    !![⟨-15,-1⟩,⟨5,-3⟩,10; ⟨5,-3⟩,⟨-10,-4⟩,⟨5,-5⟩;10,⟨5,-5⟩,⟨5,5⟩]
  else !![⟨0,-4⟩,0,⟨0,8⟩;0,-20,0;⟨0,8⟩,0,⟨0,4⟩]

def anchor (m : Nat) : Matrix (Fin 3) (Fin 3) Golden :=
  if m < 5 then (20:Golden) • 1 else center (if m = 9 then 1 else if m = 10 then 2 else 0)

def wall (m : Nat) : Bool := 2 ≤ m && m < 8
def N (m : Nat) : Z := if wall m then Icosahedral.Contact.N .diagonal else ![0,0,20]
def J (m : Nat) : Z := if wall m then Icosahedral.Contact.J .diagonal else ![20,0,0]
def K (m : Nat) : Z := if wall m then Icosahedral.Contact.K .diagonal else ![0,20,0]
def edge0 : Z := ![20,⟨50,-10⟩,0]
def edge1 : Z := ![-20,⟨-40,20⟩,0]
def edge2 : Z := ![⟨40,-20⟩,-20,0]
def X (m : Nat) : Z :=
  match m with
  | 1 => edge0
  | 2 | 5 => K m
  | 3 | 6 => edge1
  | 4 | 7 => edge2
  | _ => J m
def Y (m : Nat) : Z :=
  match m with
  | 0 => edge0
  | 2 | 5 => edge1
  | 3 | 6 => edge2
  | 4 | 7 => -K m
  | _ => K m

def outerPt (j : Fin 62) : Z := (20:Golden) • vZ j

structure Contact where
  i : Fin 62
  j : Fin 62
  k : Fin 62
  flip : Bool
deriving Inhabited

def axis (w : Contact) : Z :=
  let d := outerPt w.j - outerPt w.k
  if w.flip then -d else d

def makePlane (m : Nat) (d t : Z) : Plane Golden :=
  ⟨cp d (N m) ⬝ᵥ t,cp d (X m) ⬝ᵥ t,cp d (Y m) ⬝ᵥ t⟩

def makeTest (m : Nat) (w : Contact) : Test Golden :=
  let d := axis w
  let t := outerPt w.j
  let p := anchor m *ᵥ vZ w.i
  let g (n : Z) := form (J m) (K m) (N m) (cp d n) p t
  ⟨⟨g (N m),g (X m),g (Y m)⟩,makePlane m d t,
    (List.finRange 5).map fun k => makePlane m d (t - outerPt (Support.adjacent w.j k))⟩

noncomputable section

def view (m : Nat) (v : Params ℝ) (h : ℝ) : V :=
  ev (N m) + (h*v.a) • ev (X m) + (h*v.b) • ev (Y m)

def shift (m : Nat) (v : Params ℝ) (h : ℝ) : V :=
  (h*v.s/20) • mix (ev (J m)) (ev (K m)) (ev (N m)) v

def base (m : Nat) := (1/20:ℝ) • evalM (anchor m)

theorem plane_eval (m : Nat) (v : Params ℝ) (h : ℝ) (d t : Z) :
    ((makePlane m d t).map Golden.valHom).eval (h*v.a) (h*v.b) =
      cp (ev d) (view m v h) ⬝ᵥ ev t := by
  rw [view,normal_eval]
  simp [makePlane,Plane.map,Plane.eval,ev,applyVec,cp,dotProduct,Fin.sum_univ_three]

theorem ev_outer (j : Fin 62) : ev (outerPt j) = (2640:ℝ) • (vertex j).ofLp := by
  funext a
  simp [ev,applyVec,outerPt,vertex,map_ofNat]
  ring

theorem ev_inner (m : Nat) (i : Fin 62) :
    ev (anchor m *ᵥ vZ i) = (2640:ℝ) • (base m *ᵥ (vertex i).ofLp) := by
  funext a
  simp [ev,applyVec,base,vertex,mulVec,dotProduct,Fin.sum_univ_three,evalM]
  ring

theorem gap_eval (m : Nat) (v : Params ℝ) (h : ℝ) (w : Contact) :
    let g := ((makeTest m w).gap.map Golden.valHom).eval v (h*v.s) (h*v.a) (h*v.b)
    let D := shift m v h
    let u := cp (ev (axis w)) (view m v h)
    g = 400*denom D*2640 * (u ⬝ᵥ ((cayV D * base m) *ᵥ (vertex w.i).ofLp - (vertex w.j).ofLp)) := by
  simp only [makeTest,Gap.map,Gap.eval,form_map,cp_map,form_eval]
  unfold shift view

  rw [normal_eval]
  simp only [ev_inner,ev_outer,mulVec_smul,← smul_sub,dotProduct_smul,smul_eq_mul,mulVec_mulVec]
  ring

end
end Icosahedral.DH.Local
end
