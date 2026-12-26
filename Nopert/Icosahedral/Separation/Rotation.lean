module
public import Nopert.Icosahedral.Separation.Bounds

@[expose] public section
namespace Icosahedral.Sep
noncomputable section

def gain (U a b d m M r h x y z l : ℝ) (S : Triple ℝ) :=
  r*(U^5 * linear U a b d x y z h S + h*r*quad U a b d m M x y z l S)

section
variable (U a b d m M r h x y z l : ℝ) (S : Triple ℝ)

private theorem x_shape (p q : ℝ) :
    let f := fun t => gain U a b d m M r h t y z l S
    (q-x)*(f x-f p) - (x-p)*(f q-f x) =
      (r^2*h*U^2*(M-2*U*a*S.1))*(q-p)*(x-p)*(q-x) := by
  simp only [gain, linear, quad]; ring

private theorem y_shape (p q : ℝ) :
    let f := fun t => gain U a b d m M r h x t z l S
    (q-y)*(f y-f p) - (y-p)*(f q-f y) =
      (r^2*h*U^2*(M-2*U*b*S.2.1))*(q-p)*(y-p)*(q-y) := by
  simp only [gain, linear, quad]; ring

private theorem z_shape (p q : ℝ) :
    let f := fun t => gain U a b d m M r h x y t l S
    (q-z)*(f z-f p) - (z-p)*(f q-f z) =
      (r^2*h*l^2*(M-2*m*d*S.2.2))*(q-p)*(z-p)*(q-z) := by
  simp only [gain, linear, quad]; ring

private theorem l_shape (p q : ℝ) :
    let f := fun t => gain U a b d m M r h x y z t S
    (q-l)*(f l-f p) - (l-p)*(f q-f l) =
      (r^2*h*z^2*(M-2*m*d*S.2.2))*(q-p)*(l-p)*(q-l) := by
  simp only [gain, linear, quad]; ring

end

def amount (U a b d m : ℝ) (S T : Triple ℝ) :=
  score U a b d m S + score U a b d m T

def cost (a b d : ℝ) (S T : Triple ℝ) :=
  score 1 a b d 1 T - score 1 a b d 1 S

variable {c : Cell} {u v x y z r h : ℝ}

/-- Hold the occurrences of the scale in the normal, direction and radius
independent during interpolation, then put them equal on the diagonal. -/
theorem rotation_bound (hp : Positive c) (hc : Inside c u v x y z r h)
    {a b d m : ℤ} {S T : Triple ℤ} (ok : rotation c a b d S T m = true) :
    cost a b d (lift3 S) (lift3 T) * (c.U:ℝ)^8 ≤
      gain c.U a b d m (amount c.U a b d m (lift3 S) (lift3 T)) r h x y z h (lift3 S) := by
  let M : ℝ := penalty c.U a b d m S T
  let U : ℝ := c.U
  let P := lift3 S
  let Q := lift3 T
  let F := fun x y z l h => gain U a b d m M r h x y z l P
  have major : amount U a b d m P Q ≤ M ∧ 2*U*a*P.1 ≤ M ∧
      2*U*b*P.2.1 ≤ M ∧ 2*(m:ℝ)*d*P.2.2 ≤ M := by
    simp [amount,score,M,U,P,Q,lift3,penalty,Int.cast_max]
  have hh := hp.h.trans hc.hh.1
  have hx := sub_nonneg.mpr major.2.1
  have hy := sub_nonneg.mpr major.2.2.1
  have hz := sub_nonneg.mpr major.2.2.2
  have le : F x y z h h ≤
      gain U a b d m (amount U a b d m P Q) r h x y z h P := by
    have hr := hp.r.trans hc.hr.1
    simp only [F,gain,quad]
    have hq : 0 ≤ U*x*(U*x)+U*y*(U*y)+h*z*(h*z) :=
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    gcongr
    exact major.1
  obtain ⟨i,hi,ix⟩ := extreme hc.hx (fun t => F t y z h h)
    _ (by exact mul_nonneg (by positivity) hx) (x_shape U a b d m M r h x y z h P)
  obtain ⟨j,hj,jy⟩ := extreme hc.hy (fun t => F i t z h h)
    _ (by exact mul_nonneg (by positivity) hy) (y_shape U a b d m M r h i y z h P)
  obtain ⟨k,hk,kz⟩ := extreme hc.hz (fun t => F i j t h h)
    _ (by exact mul_nonneg (by positivity) hz) (z_shape U a b d m M r h i j z h P)
  obtain ⟨l,hl,lh⟩ := extreme hc.hh (fun t => F i j k t h)
    _ (by exact mul_nonneg (by positivity) hz) (l_shape U a b d m M r h i j k h P)
  obtain ⟨n,hn,nh⟩ := affine hc.hh (F i j k l) (by intros; simp only [F,gain,linear]; ring)
  refine le_trans ?_ (nh.trans (lh.trans (kz.trans (jy.trans (ix.trans le)))))
  simp only [rotation, Bool.and_eq_true, ends_iff, decide_eq_true_eq] at ok
  have row := ok.2 i hi j hj k hk l hl n hn
  let A := U^5*linear U a b d i j k n P
  let B := (n:ℝ)*quad U a b d m M i j k l P
  change _ ≤ r*(A+(n:ℝ)*r*quad U a b d m M i j k l P)
  rw [mul_comm (n:ℝ) r, mul_assoc]
  refine radial hc.hr hp.r A B _ ?_
  intro t ht
  have ht' := row t ht
  simp only [A, B, M, U, P, cost, lift3, linear, quad, score]
  simp only [linear, quad, score] at ht'
  rw [← mul_assoc (t:ℝ),mul_comm (t:ℝ) (n:ℝ)]
  exact_mod_cast ht'

end
end Icosahedral.Sep
end
