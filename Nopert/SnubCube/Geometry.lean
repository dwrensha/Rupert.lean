module
public import Nopert.SnubCube.Tribonacci
public import Nopert.SnubCube.Check
public import Nopert.Chiral.Geometry
public import Nopert.Cayley.Soundness.CayleyMatrix
public import Nopert.Cayley.Soundness.Shadow

@[expose] public section
namespace SnubCube
open Chiral
open FD Cayley
noncomputable section

/-- The signed permutations of (t,1,t²) with determinant -1, equivalently
the rotational orbit of (t,1,-t²). This scales (1,1/t,t) by t. -/
def vertex (i : Fin 24) := vec ((orbit 1 tribonacci (tribonacci^2)).getD i (0,0,0))

def vertices : Finset ℝ³ := Finset.univ.image vertex

theorem sq_bounds : 3382975767906 / 10^12 ≤ tribonacci^2 ∧
    tribonacci^2 ≤ 33829757679065 / 10^13 := by
  obtain ⟨a,b⟩ := tribonacci_enclosure
  constructor <;> nlinarith [tribonacci_pos]

private def enc (a : ℝ) : ℤ :=
  if a < -3 then -3 else if a < -1 then -2 else if a < 0 then -1
  else if a ≤ 1 then 1 else if a ≤ 3 then 2 else 3

private def code (v : ℝ³) (k : Fin 3) := enc (v k)

set_option maxHeartbeats 0 in
private theorem code_vertex (i : Fin 24) :
    code (vertex i) = let a := (orbit (1:ℤ) 2 3).getD i (0,0,0)
                      ![a.1,a.2.1,a.2.2] := by
  have h := tribonacci_enclosure
  have h1 : 1 < tribonacci := by linarith [h.1]
  have h2 : tribonacci < 3 := by linarith [h.2]
  have h3 : 3 < tribonacci^2 := by linarith [sq_bounds.1]
  have e₁ : enc 1 = 1 := by norm_num [enc]
  have e₂ : enc (-1) = -1 := by norm_num [enc]
  have e₃ : enc tribonacci = 2 := by unfold enc; split_ifs <;> first | rfl | linarith
  have e₄ : enc (-tribonacci) = -2 := by unfold enc; split_ifs <;> first | rfl | linarith
  have e₅ : enc (tribonacci^2) = 3 := by unfold enc; split_ifs <;> first | rfl | linarith
  have e₆ : enc (-(tribonacci^2)) = -3 := by unfold enc; split_ifs <;> first | rfl | linarith
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [code,vertex,vec,orbit,List.getD,e₁,e₂,e₃,e₄,e₅,e₆]

theorem card_vertices : vertices.card = 24 := by
  have hc : Function.Injective (fun i : Fin 24 =>
      let a := (orbit (1:ℤ) 2 3).getD i (0,0,0)
      (![a.1,a.2.1,a.2.2] : Fin 3 → ℤ)) := by
    unfold Function.Injective
    decide +kernel
  have hinj : Function.Injective vertex := by
    intro i j e
    have he := congrArg code e
    rw [code_vertex,code_vertex] at he
    exact hc he
  simp [vertices,Finset.card_image_of_injective _ hinj]

/-- Necessary strict support inequalities. Both translation components
are retained because the solid is chiral. -/
def Passage (p q x y z : ℝ) : Prop :=
  ∃ A B : ℝ, ∀ (i : Fin 24) (u v : ℝ), u ≠ 0 ∨ v ≠ 0 → ∃ j : Fin 24,
    u*A+v*B + score p q u v ((cayleyMatrix x y z).toEuclideanLin (vertex i)) <
      score p q u v (vertex j)

end
end SnubCube
end
