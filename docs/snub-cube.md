# The snub cube

Run `lake build Nopert.SnubCube` to check
[`SnubCube.not_rupert`](../Nopert/SnubCube.lean).
The theorem rules out strict containment for every pair of rotations and
every planar translation.

## Coordinates and symmetries

Let [t](../Rupert/Tribonacci.lean) be the unique root of
$t^3 = t^2 + t + 1$ in $[1,2]$. We use the [24 vertices](../Nopert/SnubCube/Geometry.lean)
obtained by applying the rotations of the cube to $(t,1,-t^2)$.
This is the usual snub cube with coordinates scaled by $t$.
The orbit fixes one handedness. In particular, central inversion is
unavailable as a symmetry for eliminating translations.

The [reduction](../Nopert/SnubCube/Reduction.lean) uses the 24 rotations twice.

1. Choose an outer view proportional to $(1,p,q)$ with $0 \le q \le p \le 1$.
   Either sign of a viewing direction gives the same projection plane.
2. Among equivalent relative rotations choose one of maximal trace.
   Comparing it with six quarter-turns bounds each coordinate of its
   Cayley vector $(x,y,z)$ in absolute value by $27/64$.

Write the Cayley vector as a nonnegative radius times a point on one of
six cube faces. The two view parameters, two face coordinates and radius
are the five coordinates of each search box. The
[coverage proof](../Nopert/SnubCube/TreeSound.lean) also includes radius zero.

## Balanced directions

For any nonzero pair $(u,v)$, the vector $(-up-vq,u,v)$ lies in the
projection plane. Strict containment implies that the score of any
rotated inner vertex in this direction, plus $uA+vB$ for the translation,
is strictly below the maximum score of the outer vertices. Choose several
such inequalities with $\sum u=\sum v=0$. Adding them cancels both
translation coordinates. It suffices to prove that the sum of the inner
scores reaches or exceeds the sum of the outer maxima.

The six [global trees](../Nopert/SnubCube/Certificates/Plan.lean) have 12,697 leaves.

| Leaves | Check |
| ---: | --- |
| 928 | The view violates $q \le p$. |
| 11,409 | Balanced directions separate the shadows using one rounded model. |
| 126 | Three models preserve ties between distinct vertices. |
| 234 | The box lies in the shared exact-contact region. |

At fixed directions the outer support is a maximum of affine functions
of the view. Interpolation of the four corner maxima therefore gives an
upper bound on the box, even when the maximizing vertex changes. Both
support checks clear the positive Cayley denominator and use the same
[integer coefficient test](../Nopert/Chiral/Kron.lean) on the closed box.

Most leaves use the [packed checker](../Nopert/Chiral/Check.lean) shared
with the snub dodecahedron and its dual. Lean [bounds the error](../Nopert/SnubCube/Packed.lean)
in each coordinate by one unit after scaling by $10^{16}$. The loader
proposes four support bounds per direction. At each corner, a single
[bit mask](../Nopert/Chiral/Packed.lean) checks the bound against all 24 vertices.
The rounding errors cancel when comparing a vertex with itself, and the
[rotation error](../Nopert/Chiral/Error.lean) vanishes at radius zero.

At some view corners two distinct vertices tie for the maximum at
radius zero. The allowance for their rounding errors would lose this
equality. These leaves use the [three-model check](../Nopert/SnubCube/Check.lean).
The triangle of integer seeds contains $10^{12}(1,t,t^2)$. For any fixed
choice of outer vertices the score differences are linear in the seed.
The same directions work at all three corners, so
[interpolation](../Nopert/SnubCube/Leaf.lean) gives the exact bound.

## Exact contacts

The difficult family in the positive $z$ chart has $x=y=q=0$ and

$$H = pt^2 - 1 - z(p+t^2) = 0.$$

Near this family, the [39 local blocks](../Nopert/SnubCube/Certificates/Blocks.lean) use
directions $(a+bq,c)$. We balance $a,b,c$ separately. This allows the
directions to follow the changing view while keeping the translation
sum zero. The [local cover](../Nopert/SnubCube/Cover.lean) splits at changes
in the sign of $H$ and at the support transition
$p=1/t^2+2q$.

The [gap identity](../Nopert/SnubCube/ContactGap.lean) factors the vanishing
terms out of each score difference before bounding it. In particular,
one region uses $zH$ and another uses $-H$. Each remaining coefficient
is affine in each chart coordinate separately. Lean checks its summed
sign at all corners and [interpolates](../Nopert/SnubCube/Interpolation.lean)
to the interior. The [conclusion](../Nopert/SnubCube/ContactSound.lean) needs
only a nonnegative total gap, so it includes poses right on the family.

## Checking and provenance

The original trees had 37,139 leaves. To shorten them, the search first
tried directions from descendant leaves on the whole parent box. If those
failed, it kept the inner vertices and adjusted the directions. For three
directions, balance determines the third from the first two. Fixing one
component to set the scale leaves three variables. The search used an
ellipsoid method to adjust these variables and also tried alternative
split coordinates for small subtrees.

The 12 `Batch` modules store the resulting subtrees. A `C` leaf uses
the packed test and a `T` leaf uses the three-model test. Four
`BlockChecks` modules check the 39 local blocks in parallel with the
global trees. The [loader](../Nopert/SnubCube/Certificates/Load.lean) reconstructs subtrees
and submits proofs by reflexivity to Lean's kernel. The build needs no
external solver or floating-point computation to certify the result.

The fixed-direction checker, polynomial arithmetic, octahedral symmetries
and proof loading adapt work from
[NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron/tree/6dd5a376e89db4bfd5098c27edf226ad6be72830).
The tribonacci lemmas come from Noperthedron's
`formal-snub-cube-nonrupert` branch, commit
`79a381f26aa8668b7e42539d9886e063800fd4ec`.
Both projects use Apache 2.0.
[Tom Murphy's snub cube notes](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md)
helped identify the continuous family of contacts.
