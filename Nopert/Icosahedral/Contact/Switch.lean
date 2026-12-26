module
public import Nopert.Icosahedral.Contact.Quat

@[expose] public section
namespace Icosahedral.Contact
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

def Looks (R : Sep.Mat) (n : V) := ∃ c : ℝ, R 2 = c • n

theorem half_view {R : Sep.Mat} {n : V} (hr : R ∈ SO3) (look : Looks R n) :
    ZR * R = R * Q 0 n := by
  obtain ⟨c,hc⟩ := look
  have hn : R 2 ⬝ᵥ R 2 = 1 := by
    simpa [dotProduct,Matrix.mul_apply,Fin.sum_univ_three] using
      congrFun (congrFun (SO3_mul_transpose hr) 2) 2
  have nz : c ≠ 0 := by intro e; simp [hc,e] at hn
  have he : Q 0 n = Rᵀ * ZR * R := by
    rw [← Q_scale 0 c n nz,mul_zero,← hc,Q_half,hn,inv_one,one_smul]
    ext i j
    have h := congrFun (congrFun (SO3_transpose_mul hr) i) j
    change (Rᵀ * R) i j = _ at h
    rw [Matrix.of_apply,← h]
    simp [ZR,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,SO3_mul_transpose hr,one_mul]

def score (n m d : V) := n ⬝ᵥ (m + cp d m)

def alt (n m d : V) := (d ⬝ᵥ m) • n - cp n (m + cp d m)

theorem product (n m d : V) :
    Q 0 n * (cayV d * Q 0 m) = Q (-score n m d) (-alt n m d) := by
  rw [← Q_one,Q_mul,Q_mul]
  simp [score,alt,sub_eq_add_neg,add_comm]

theorem conservation (n m d : V) :
    score n m d ^ 2 + alt n m d ⬝ᵥ alt n m d =
      (n ⬝ᵥ n * (m ⬝ᵥ m))*(1 + d ⬝ᵥ d) := by
  have h := norm_mul 0 (-(d ⬝ᵥ m)) n (m + cp d m)
  have g := norm_mul 1 0 d m
  simp only [one_smul,zero_smul,zero_mul,mul_zero,zero_sub,neg_sq,
    zero_add,add_zero,one_pow] at h g
  rw [g] at h
  have e : -(d ⬝ᵥ m) • n + cp n (m + cp d m) = -alt n m d := by
    simp [alt,sub_eq_add_neg,add_comm]
  rw [e,neg_dotProduct,dotProduct_neg,neg_neg] at h
  unfold score
  linear_combination h

end
end Icosahedral.Contact
end
