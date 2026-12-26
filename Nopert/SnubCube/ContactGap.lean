module
public import Nopert.SnubCube.Contact
public import Nopert.SnubCube.Geometry

/-! The algebra at a contact. After subtracting the common translation,
the scaled gap is a linear combination of x, y, qz, a signed multiple
of H, and a nonnegative remainder. -/
@[expose] public section
namespace SnubCube.Contact
open Chiral
open Cayley FD Matrix
noncomputable section

def H (p z : ℝ) := p*tribonacci^2-1-z*(p+tribonacci^2)

def switch (p q : ℝ) := tribonacci-1-(tribonacci+1)*p+2*q*(tribonacci+1)

def modeOK (m : Nat) (p q z : ℝ) : Prop :=
  (m = 0 ∧ switch p q ≤ 0 ∧ H p z ≤ 0) ∨
  (m = 1 ∧ 0 ≤ H p z) ∨ (m = 2 ∧ 0 ≤ switch p q)

def factor (m : Nat) (p z : ℝ) :=
  if m = 2 then z else if m = 1 then z*H p z else -H p z

def remGap (q z : ℝ) := q*(1+tribonacci)*(3*(1+z^2)-16*z)

def gap (r : Row) (p q x y z : ℝ) :=
  let u := r.a+r.b*q
  score p q u r.c ((cayleyMatrix x y z).toEuclideanLin (vertex r.i)) -
    score p q u r.c (vertex r.j)

def entry (m : Nat) (r : Row) (p q x y z : ℝ) (c : Col) :=
  let X := vertex r.i
  coef m r c (128*p) (128*q) (128*x) (128*y) (128*z) 1 tribonacci (X 0) (X 1) (X 2)

theorem rotate (a c p q x y z : ℝ) (X Y : ℝ³) :
    let u := X 0
    let v := X 1
    let w := X 2
    let L := x*(w*z+v*y)+y*(w-u*y)-z*(v+u*z)
    let M := x*(-w+u*y-v*x)+y*w*z+z*(u-v*z)
    let N := x*(v+z*u-w*x)+y*(-u+z*v-w*y)
    cayleyDenom x y z * (score p q a c ((cayleyMatrix x y z).toEuclideanLin X)
      - score p q a c Y) =
      2*(a*(M-p*L)+c*(N-q*L)) +
      cayleyDenom x y z * (score p q a c X - score p q a c Y) := by
  have hd := cayleyDenom_pos x y z
  simp [score,cayleyMatrix,toLpLin_apply,dotProduct,Fin.sum_univ_three]
  field_simp
  unfold cayleyDenom
  ring

theorem gap_eq {m : Nat} {r : Row} (hv : valid m r) (p q x y z : ℝ) :
    let f := entry m r p q x y z
    3*128^3*cayleyDenom x y z * gap r p q x y z =
      x*f .X + y*f .Y + q*z*f .Q + factor m p z*f .H + remGap q z*f .E := by
  have ht := tribonacci_root
  unfold tribonacciPolynomial at ht
  dsimp only [gap]
  rw [mul_assoc _ (cayleyDenom ..),rotate]
  obtain ⟨i,j,a,b,c⟩ := r
  simp only [valid] at hv
  rcases hv.2 with ⟨rfl,h⟩ | ⟨rfl,rfl,h⟩
  · by_cases hm : m = 2
    · simp [entry,coef,Row.e,Row.k,hm,factor,cayleyDenom]
      ring
    by_cases h14 : i = 14
    · subst i
      simp [entry,coef,Row.e,Row.k,Row.bv,Row.cv,Row.s,hm,factor,H,cayleyDenom,
        vertex,vec,orbit,List.getD]
      split_ifs <;> ring
    by_cases h13 : i = 13
    · subst i
      simp [entry,coef,Row.e,Row.k,Row.bv,Row.cv,Row.s,hm,factor,H,cayleyDenom,
        vertex,vec,orbit,List.getD]
      split_ifs <;> ring
    have ha : a = 0 := by tauto
    subst a
    simp [entry,coef,Row.e,Row.k,Row.bv,Row.cv,Row.s,h14,h13,hm,factor,cayleyDenom]
    ring
  · rcases h with ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_⟩ <;>
      norm_num [entry,coef,Row.e,Row.k,Row.bv,Row.cv,Row.s,factor,H,cayleyDenom,
        vertex,vec,orbit,List.getD,score,remGap] <;>
      first | linear_combination 3*128^3*(a:ℝ)*(1-z)*(p-z)*ht
            | linear_combination -3*128^3*(a:ℝ)*(1-z)*(p-z)*ht
end
end SnubCube.Contact
end
