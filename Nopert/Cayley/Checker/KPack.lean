module

public import Nopert.Cayley.Checker.KGap

@[expose] public section

/-!
# Kronecker-packed kernel checker

A polynomial in `t₀, …, t₄` with every exponent bounded by the layout radix is stored as the integer
obtained by evaluating it at `tᵢ = 2^(PW·sᵢ)`. This is a ring homomorphism, so polynomial
arithmetic is a handful of big-integer operations, which the kernel evaluates with GMP. A lower
bound on `[-1,1]⁵` is read off with masks: after adding `2^(PW-1)` to every slot, slot `j` holds
`coeff_j + 2^(PW-1)`, its top bit is the sign, and a horizontal sum of slots is a remainder modulo
`2^PW - 1`.
-/

namespace Cayley.K

/-- Slot width in bits. -/
def PW : Nat := 400

/-- `2^PW - 1`. -/
def pM : Nat := 2 ^ PW - 1

/-! ### Layouts

Layout `L3`: `tᵢ = 2^(PW·3ⁱ)` (243 slots, exponents `≤ 2`). Layout `L5`: `t₀ = 2^PW`,
`t₁ = 2^(5PW)`, `t₂, t₃, t₄ = 2^(25PW), 2^(75PW), 2^(225PW)` (675 slots, exponents `≤ 4` in
`t₀, t₁` and `≤ 2` in the others). -/

/-- The variable `tᵢ` of layout `L3`. -/
def pX (i : Nat) : Int := ((2 ^ (PW * 3 ^ i) : Nat) : Int)

/-- The variable `tᵢ` of layout `L5`. -/
def qX (i : Nat) : Int :=
  ((2 ^ (PW * (if i = 0 then 1 else if i = 1 then 5 else 25 * 3 ^ (i - 2))) : Nat) : Int)

/-- The variables of layout `L5`. -/
def qXv (i : Fin 5) : Int := qX i.val

/-- `1 + y + y²` and `1 + y²`. -/
def geo3 (y : Nat) : Nat := Nat.add (Nat.add 1 y) (Nat.mul y y)
def ev3 (y : Nat) : Nat := Nat.add 1 (Nat.mul y y)
/-- `1 + y + y² + y³ + y⁴` and `1 + y² + y⁴`. -/
def geo5 (y : Nat) : Nat := Nat.add (Nat.mul (Nat.mul y y) (geo3 y)) (Nat.add 1 y)
def ev5 (y : Nat) : Nat := Nat.add 1 (Nat.mul (Nat.mul y y) (ev3 y))

/-- Slot indicators (`Σ 2^(PW j)` over all slots, and over the all-even monomials). -/
def onesL3 : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (geo3 (pX 0).toNat) (geo3 (pX 1).toNat)) (geo3 (pX 2).toNat))
    (geo3 (pX 3).toNat)) (geo3 (pX 4).toNat)
def evensL3 : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (ev3 (pX 0).toNat) (ev3 (pX 1).toNat)) (ev3 (pX 2).toNat))
    (ev3 (pX 3).toNat)) (ev3 (pX 4).toNat)
def onesL5 : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (geo5 (qX 0).toNat) (geo5 (qX 1).toNat)) (geo3 (qX 2).toNat))
    (geo3 (qX 3).toNat)) (geo3 (qX 4).toNat)
def evensL5 : Nat :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (ev5 (qX 0).toNat) (ev5 (qX 1).toNat)) (ev3 (qX 2).toNat))
    (ev3 (qX 3).toNat)) (ev3 (qX 4).toNat)

/-- Positive and negative parts of the slots of `N = P + offset`. -/
@[inline] def pParts (ones N : Nat) : Nat × Nat :=
  let off : Nat := Nat.mul (2 ^ (PW - 1)) ones
  let pm : Nat := Nat.mul pM (Nat.land (Nat.shiftRight N (PW - 1)) ones)
  let nm : Nat := Nat.sub (Nat.mul pM ones) pm
  (Nat.sub (Nat.land N pm) (Nat.land off pm), Nat.sub (Nat.land off nm) (Nat.land N nm))

/-- Lower bound of a packed polynomial on `[-1,1]⁵`. -/
def pLowerL (ones evens : Nat) (P : Int) : Int :=
  let N : Nat := Int.toNat (Int.add P (Nat.mul (2 ^ (PW - 1)) ones : Nat))
  let (pos, neg) := pParts ones N
  Int.subNatNat (Nat.land N pM)
    (Nat.add (2 ^ (PW - 1)) (Nat.mod (Nat.add (Nat.land pos (Nat.mul pM (Nat.sub ones evens)))
      (Nat.land neg (Nat.sub (Nat.mul pM ones) pM))) pM))

def pLower (P : Int) : Int := pLowerL onesL3 evensL3 P
def qLower (P : Int) : Int := pLowerL onesL5 evensL5 P

/-! ### Generic matrix polynomial helpers -/

abbrev I9 := Int × Int × Int × Int × Int × Int × Int × Int × Int

/-- A 3×3 matrix of polynomials and a scalar. -/
structure NM (R : Type) where
  n00 : R
  n01 : R
  n02 : R
  n10 : R
  n11 : R
  n12 : R
  n20 : R
  n21 : R
  n22 : R
  d : R

/-- The Cayley numerator `N(r)` and the denominator `D` of a box, generic in the arithmetic. -/
def numGen {R : Type} (add sub mul : R → R → R) (c : Int → R) (x : Fin 5 → R) (b : KBox) : NM R :=
  let U := c (p2 b.K)
  let U2 := mul U U
  if b.chart = 0 ∨ b.chart = 4 then
    let sg : R := if b.face % 2 = 0 then U else sub (c 0) U
    let s0 := add (c (b.c.getD 2 0)) (mul (c (b.h.getD 2 0)) (x 2))
    let s1 := add (c (b.c.getD 3 0)) (mul (c (b.h.getD 3 0)) (x 3))
    let (cx, cy, cz) : R × R × R := gFace b.face sg s0 s1
    let ρ := add (c (b.c.getD 4 0)) (mul (c (b.h.getD 4 0)) (x 4))
    let ρ2 := mul ρ ρ
    let c2 := add (add (mul cx cx) (mul cy cy)) (mul cz cz)
    let U4 := mul U2 U2
    let dg (ca : R) : R := add U4 (mul (sub (mul (mul (c 2) ca) ca) c2) ρ2)
    let od (ca cb cc : R) (sgn : Int) : R :=
      add (mul (mul (mul (c 2) ca) cb) ρ2) (mul (mul (c (sgn * 2)) U2) (mul cc ρ))
    ⟨dg cx, od cx cy cz (-1), od cx cz cy 1,
      od cy cx cz 1, dg cy, od cy cz cx (-1),
      od cz cx cy (-1), od cz cy cx 1, dg cz, add U4 (mul c2 ρ2)⟩
  else
    let r0 := add (c (b.c.getD 2 0)) (mul (c (b.h.getD 2 0)) (x 2))
    let r1 := add (c (b.c.getD 3 0)) (mul (c (b.h.getD 3 0)) (x 3))
    let r2 := add (c (b.c.getD 4 0)) (mul (c (b.h.getD 4 0)) (x 4))
    let r2s := add (add (mul r0 r0) (mul r1 r1)) (mul r2 r2)
    let base := sub U2 r2s
    let dg (ra : R) : R := add base (mul (mul (c 2) ra) ra)
    let od (ra rb rc : R) (sgn : Int) : R :=
      add (mul (mul (c 2) ra) rb) (mul (mul (c (sgn * 2)) U) rc)
    ⟨dg r0, od r0 r1 r2 (-1), od r0 r2 r1 1,
      od r1 r0 r2 1, dg r1, od r1 r2 r0 (-1),
      od r2 r0 r1 (-1), od r2 r1 r0 1, dg r2, add U2 r2s⟩

/-- `tr(Xᵀ N) = Σ X_ab N_ab` for an integer matrix `X`. -/
def trGen {R : Type} (add mul : R → R → R) (c : Int → R) (X : I9) (N : NM R) : R :=
  let (x00, x01, x02, x10, x11, x12, x20, x21, x22) := X
  add (add (add (add (add (add (add (add (mul (c x00) N.n00) (mul (c x01) N.n01))
    (mul (c x02) N.n02)) (mul (c x10) N.n10)) (mul (c x11) N.n11)) (mul (c x12) N.n12))
    (mul (c x20) N.n20)) (mul (c x21) N.n21)) (mul (c x22) N.n22)

/-- `M N` for an integer matrix `M` (the scalar is kept). -/
def m3 {R : Type} (add mul : R → R → R) (c : Int → R) (M : I9) (N : NM R) : NM R :=
  let (m00, m01, m02, m10, m11, m12, m20, m21, m22) := M
  let e (a0 a1 a2 : Int) (x0 x1 x2 : R) : R := add (add (mul (c a0) x0) (mul (c a1) x1)) (mul (c a2) x2)
  ⟨e m00 m01 m02 N.n00 N.n10 N.n20, e m00 m01 m02 N.n01 N.n11 N.n21, e m00 m01 m02 N.n02 N.n12 N.n22,
   e m10 m11 m12 N.n00 N.n10 N.n20, e m10 m11 m12 N.n01 N.n11 N.n21, e m10 m11 m12 N.n02 N.n12 N.n22,
   e m20 m21 m22 N.n00 N.n10 N.n20, e m20 m21 m22 N.n01 N.n11 N.n21, e m20 m21 m22 N.n02 N.n12 N.n22,
   N.d⟩

/-- Transpose. -/
def m3t {R : Type} (N : NM R) : NM R := ⟨N.n00, N.n10, N.n20, N.n01, N.n11, N.n21, N.n02, N.n12, N.n22, N.d⟩

/-- `Σ_ab H_ab W_ab`. -/
def frob {R : Type} (add mul : R → R → R) (H W : NM R) : R :=
  add (add (add (add (add (add (add (add (mul H.n00 W.n00) (mul H.n01 W.n01)) (mul H.n02 W.n02))
    (mul H.n10 W.n10)) (mul H.n11 W.n11)) (mul H.n12 W.n12)) (mul H.n20 W.n20)) (mul H.n21 W.n21))
    (mul H.n22 W.n22)

/-- `H = N_oᵀ diag(-1,-1,1) N_o` for the outer numerator `N_o = N(v, -u, 0)·U²`. -/
def hGen {R : Type} (add sub mul : R → R → R) (c : Int → R) (u v U : R) : NM R :=
  let U2 := mul U U
  let uu := mul u u
  let vv := mul v v
  let n00 := sub (add U2 vv) uu
  let n01 := mul (c (-2)) (mul u v)
  let n02 := mul (mul (c (-2)) U) u
  let n11 := add (sub U2 vv) uu
  let n12 := mul (mul (c (-2)) U) v
  let n20 := mul (mul (c 2) U) u
  let n21 := mul (mul (c 2) U) v
  let n22 := sub (sub U2 vv) uu
  let hab (x0 y0 x1 y1 x2 y2 : R) : R := sub (sub (mul x2 y2) (mul x0 y0)) (mul x1 y1)
  let h01 := hab n00 n01 n01 n11 n20 n21
  let h02 := hab n00 n02 n01 n12 n20 n22
  let h12 := hab n01 n02 n11 n12 n21 n22
  ⟨hab n00 n00 n01 n01 n20 n20, h01, h02, h01, hab n01 n01 n11 n11 n21 n21, h12, h02, h12,
    hab n02 n02 n12 n12 n22 n22, c 0⟩

end Cayley.K
