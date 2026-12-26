module

public import Nopert.Cayley.Soundness.PackSound
public import Nopert.Cayley.Soundness.KSem
public import Nopert.Cayley.Soundness.Pose

@[expose] public section

/-!
# Generic matrix-polynomial instances for domain leaves

`numGen`, `trGen`, `m3`, `m3t`, `frob`, and `hGen` are generic in the arithmetic; maps that
commute with the operations commute with them.
-/

namespace Cayley.Pack

open Cayley.K

section map

variable {R S : Type} (addR subR mulR : R → R → R) (cR : ℤ → R) (xR : Fin 5 → R)
  (addS subS mulS : S → S → S) (cS : ℤ → S) (xS : Fin 5 → S) (f : R → S)
  (hadd : ∀ a b, f (addR a b) = addS (f a) (f b)) (hsub : ∀ a b, f (subR a b) = subS (f a) (f b))
  (hmul : ∀ a b, f (mulR a b) = mulS (f a) (f b)) (hc : ∀ z, f (cR z) = cS z)
  (hx : ∀ i, f (xR i) = xS i)
include hadd hsub hmul hc hx

omit hadd hsub hmul hc hx in
theorem gFace_map (face : ℕ) (a b c : R) :
    f (gFace face a b c).1 = (gFace face (f a) (f b) (f c)).1 ∧
      f (gFace face a b c).2.1 = (gFace face (f a) (f b) (f c)).2.1 ∧
      f (gFace face a b c).2.2 = (gFace face (f a) (f b) (f c)).2.2 := by
  unfold gFace; split_ifs <;> simp

/-- `f` applied to every entry. -/
def _root_.Cayley.K.NM.map {R S : Type} (f : R → S) (N : NM R) : NM S :=
  ⟨f N.n00, f N.n01, f N.n02, f N.n10, f N.n11, f N.n12, f N.n20, f N.n21, f N.n22, f N.d⟩

theorem numGen_map (b : KBox) :
    (numGen addR subR mulR cR xR b).map f = numGen addS subS mulS cS xS b := by
  have hf1 := fun face a b c => (gFace_map f face a b c).1
  have hf2 := fun face a b c => (gFace_map f face a b c).2.1
  have hf3 := fun face a b c => (gFace_map f face a b c).2.2
  simp only [numGen]
  split_ifs <;> simp only [NM.map, hf1, hf2, hf3, hadd, hsub, hmul, hc, hx]

omit hx hsub in
theorem trGen_map (X : I9) (N : NM R) :
    f (trGen addR mulR cR X N) = trGen addS mulS cS X (N.map f) := by
  obtain ⟨x00, x01, x02, x10, x11, x12, x20, x21, x22⟩ := X
  simp only [trGen, NM.map, hadd, hmul, hc]

omit hx hsub in
theorem m3_map (M : I9) (N : NM R) :
    (m3 addR mulR cR M N).map f = m3 addS mulS cS M (N.map f) := by
  obtain ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ := M
  simp only [m3, NM.map, hadd, hmul, hc]

omit hadd hsub hmul hc hx in
theorem m3t_map (N : NM R) : (m3t N).map f = m3t (N.map f) := rfl

omit hx hsub hc in
theorem frob_map (H W : NM R) : f (frob addR mulR H W) = frob addS mulS (H.map f) (W.map f) := by
  simp only [frob, NM.map, hadd, hmul]

omit hx in
theorem hGen_map (u v U : R) :
    (hGen addR subR mulR cR u v U).map f = hGen addS subS mulS cS (f u) (f v) (f U) := by
  simp only [hGen, NM.map, hadd, hsub, hmul, hc]

end map

/-! ## Degrees -/

/-- The degree algebra. -/
def dAdd (a c : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => max (a i) (c i)
def dMul (a c : Fin 5 → ℕ) : Fin 5 → ℕ := fun i => a i + c i
abbrev dC : ℤ → Fin 5 → ℕ := fun _ _ => 0
def dX (j : Fin 5) : Fin 5 → ℕ := fun i => if j = i then 1 else 0

/-! ## The real instance -/

open Matrix

/-- The scale of `N`: `U⁴` (blown up) or `U²`. -/
noncomputable def betaSc (b : KBox) : ℝ :=
  if b.chart = 0 ∨ b.chart = 4 then ((2 : ℝ) ^ b.K) ^ 4 else ((2 : ℝ) ^ b.K) ^ 2

theorem gFace_real (face : ℕ) (U x2 x3 : ℝ) :
    (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).1 =
        U * faceR face x2 x3 0 ∧
      (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).2.1 =
        U * faceR face x2 x3 1 ∧
      (gFace face (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) (U * x2) (U * x3)).2.2 =
        U * faceR face x2 x3 2 := by
  have hsg : (if face % 2 = 0 then U else ((0 : ℤ) : ℝ) - U) =
      U * (if face % 2 = 0 then 1 else -1) := by split_ifs <;> simp
  rw [hsg]
  simp only [gFace, faceR]
  by_cases h0 : face / 2 = 0
  · simp [h0]
  · by_cases h1 : face / 2 = 1
    · simp [h1]
    · obtain ⟨k, hk⟩ : ∃ k, face / 2 = k + 2 := ⟨face / 2 - 2, by omega⟩
      simp [hk]

/-- The numerator at a real point. -/
noncomputable def numR (b : KBox) (t : Fin 5 → ℝ) : NM ℝ :=
  numGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) t b

/-- The matrix of an `NM`. -/
def nmat {R : Type} (N : NM R) : Matrix (Fin 3) (Fin 3) R :=
  !![N.n00, N.n01, N.n02; N.n10, N.n11, N.n12; N.n20, N.n21, N.n22]

theorem numR_eq (b : KBox) (t : Fin 5 → ℝ) :
    let r := rOf (kblow b.chart) b.face (kpt b t)
    nmat (numR b t) = betaSc b • cayleyNumeratorMatrix (r 0) (r 1) (r 2) ∧
      (numR b t).d = betaSc b * cayleyDenom (r 0) (r 1) (r 2) := by
  intro r
  have hF := gFace_real b.face (2 ^ b.K) (kpt b t 2) (kpt b t 3)
  have h2 := kptm b t 2
  have h3 := kptm b t 3
  have h4 := kptm b t 4
  simp only [Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl] at h2 h3 h4
  simp only [numR, numGen, r, p2_cast, h2, h3, h4]
  by_cases hbl : b.chart = 0 ∨ b.chart = 4
  · have hk : kblow b.chart = true := by simp [kblow]; exact hbl
    simp only [hbl, ↓reduceIte, hF.1, hF.2.1, hF.2.2, betaSc, rOf, hk]
    generalize faceR b.face (kpt b t 2) (kpt b t 3) = fv
    generalize kpt b t 4 = ρ
    generalize (2 : ℝ) ^ b.K = U
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [nmat, cayleyNumeratorMatrix] <;> ring
    · simp [cayleyDenom]; ring
  · have hk : kblow b.chart = false := by simp [kblow]; tauto
    simp only [hbl, ↓reduceIte, betaSc, rOf, hk, Bool.false_eq_true]
    generalize kpt b t 2 = x2
    generalize kpt b t 3 = x3
    generalize kpt b t 4 = x4
    generalize (2 : ℝ) ^ b.K = U
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [nmat, cayleyNumeratorMatrix] <;> ring
    · simp [cayleyDenom]; ring

/-- The real matrix of an integer matrix. -/
noncomputable def imat (X : I9) : Matrix (Fin 3) (Fin 3) ℝ :=
  let (m00, m01, m02, m10, m11, m12, m20, m21, m22) := X
  !![(m00 : ℝ), m01, m02; m10, m11, m12; m20, m21, m22]

theorem trR (X : I9) (N : NM ℝ) :
    trGen (· + ·) (· * ·) (fun z => (z : ℝ)) X N = trace ((imat X)ᵀ * nmat N) := by
  obtain ⟨x00, x01, x02, x10, x11, x12, x20, x21, x22⟩ := X
  simp [trGen, imat, nmat, trace, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem nmat_m3 (M : I9) (N : NM ℝ) :
    nmat (m3 (· + ·) (· * ·) (fun z => (z : ℝ)) M N) = imat M * nmat N := by
  obtain ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ := M
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3, nmat, imat, Matrix.mul_apply, Fin.sum_univ_three]

theorem nmat_m3t {R : Type} (N : NM R) : nmat (m3t N) = (nmat N)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem frob_real (H W : NM ℝ) : frob (· + ·) (· * ·) H W = trace ((nmat H)ᵀ * nmat W) := by
  simp [frob, nmat, trace, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem hGen_real (x : Fin 5 → ℝ) (U : ℝ) :
    nmat (hGen (· + ·) (· - ·) (· * ·) (fun z => (z : ℝ)) (U * x 0) (U * x 1) U) =
      (U ^ 2 • NoR x)ᵀ * ZR * (U ^ 2 • NoR x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hGen, nmat, NoR, cayleyNumeratorMatrix, ZR, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end Cayley.Pack
