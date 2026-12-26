module
public import Nopert.Icosahedral.Chiral.Orbit
public import Nopert.SnubDodecahedron.Grid

/-! The snub dodecahedron in the standard icosahedral frame. The
coordinates use the cubic and seed from the Cartesian description in
Noperthedron's snub dodecahedron work. -/
@[expose] public section
namespace SnubDodecahedron
open IcoChiral Chiral.Packed
open Icosahedral (phi rot)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cubic (x : ℝ) := x^3 + 2*x^2 - phi^2

def xiI : I := ⟨943151259243881817126719892570,943151259243881817126719892571⟩

theorem exists_xi : ∃ x, xiI.Has x ∧ cubic x = 0 := by
  let l : ℝ := 943151259243881817126719892570 / 10^30
  let u : ℝ := 943151259243881817126719892571 / 10^30
  have hphi := phi_has
  have h : (1618033988749894848204586834365:ℝ) ≤ phi*(unit:ℝ) ∧
      phi*(unit:ℝ) ≤ 1618033988749894848204586834366 := by
    have he : phiI = ⟨1618033988749894848204586834365,1618033988749894848204586834366⟩ := by
      decide +kernel
    rw [he] at hphi
    norm_num [I.Has] at hphi
    exact hphi
  have hc : ContinuousOn cubic (Set.Icc l u) := by unfold cubic; fun_prop
  have hl : cubic l ≤ 0 := by
    rw [cubic,phi_sq]
    norm_num [l,unit] at h ⊢
    linarith
  have hu : 0 ≤ cubic u := by
    rw [cubic,phi_sq]
    norm_num [u,unit] at h ⊢
    linarith
  obtain ⟨x,⟨a,b⟩,he⟩ := intermediate_value_Icc (show l ≤ u by norm_num [l,u]) hc
    (show (0:ℝ) ∈ Set.Icc (cubic l) (cubic u) from ⟨hl,hu⟩)
  refine ⟨x,?_,he⟩
  norm_num [I.Has,xiI,unit,l,u] at a b ⊢
  constructor <;> linarith

/-- The isolated root is the only real root. Dividing out its linear
factor leaves a quadratic with strictly positive minimum. -/
theorem exists_unique_xi : ∃! x : ℝ, cubic x = 0 := by
  obtain ⟨x, hx, h⟩ := exists_xi
  refine ⟨x, h, fun y hy => ?_⟩
  have hx' : 2/3 < x := by
    have hl := hx.1
    norm_num [xiI, unit] at hl
    linarith
  have hq : 0 < (2*y+x+2)^2 + (x+2)*(3*x-2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (by linarith))
  have he : (y-x)*((2*y+x+2)^2 + (x+2)*(3*x-2)) = 0 := by
    unfold cubic at h hy
    linear_combination 4*hy - 4*h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hq.ne')

/-- The unique real solution of x³ + 2x² = φ². -/
def xi := Classical.choose exists_unique_xi

theorem xi_has : xiI.Has xi := by
  obtain ⟨x, hx, h⟩ := exists_xi
  rwa [xi, ← (Classical.choose_spec exists_unique_xi).2 x h]

theorem xi_cubic : xi^3 + 2*xi^2 = phi^2 :=
  sub_eq_zero.mp (Classical.choose_spec exists_unique_xi).1

theorem xi_pos : 0 < xi := xi_has.pos (by decide)

/-- An orbit representative for the Archimedean snub dodecahedron. -/
def seed : ℝ³ :=
  !₂[phi^2*(1-xi), -phi^3 + phi*xi + 2*phi*xi^2, xi]

def vertex (i : Fin 60) : ℝ³ := (rot i).toEuclideanLin seed
def vertices := IcoChiral.image vertex

def seedI : Triple :=
  ![phiI*phiI*(pt 1-xiI), -(phiI*phiI*phiI)+phiI*xiI+pt 2*phiI*(xiI*xiI),xiI]

theorem seed_has (k : Fin 3) : (seedI k).Has (seed k) := by
  fin_cases k
  · simpa [seed,seedI,pow_two] using (phi_has.mul phi_has).mul (one_has.sub xi_has)
  · simpa [seed,seedI,pow_succ] using
      (((phi_has.mul phi_has).mul phi_has).neg.add (phi_has.mul xi_has)).add
        ((two_has.mul phi_has).mul (xi_has.mul xi_has))
  · exact xi_has

theorem symmetry : Invariant vertices := by
  apply invariant_orbit (fun _ : Fin 1 => seed)
  intro X
  simp [vertices,IcoChiral.image,vertex]

theorem grid_valid : Valid grid := by decide +kernel

theorem close : Close grid (scaled (cloud vertex)) := by
  refine grid_close rfl (fun i => rotate i seedI) (fun i => rotate_has seed_has i) ?_
  decide +kernel

theorem card_vertices : vertices.card = 60 := by
  apply card_image (n:=60) (g:=grid) rfl close
  decide +kernel

end
end SnubDodecahedron
end
