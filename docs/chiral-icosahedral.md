# The snub dodecahedron and pentagonal hexecontahedron

Run `lake build Nopert.SnubDodecahedron` or `lake build Nopert.PentagonalHexecontahedron`.
The two proofs use the same [exclusion theorem](../Nopert/Icosahedral/Chiral/Reduction.lean)
with different vertex sets and certificate trees. The second imports the
geometry of the first and can be built without its certificates.

## Snub dodecahedron

Let $\varphi=(1+\sqrt 5)/2$. The [geometry proof](../Nopert/SnubDodecahedron/Geometry.lean)
proves that $\xi^3+2\xi^2=\varphi^2$ has a unique real solution and
isolates it in an interval of width $10^{-30}$ around $0.94315125924\ldots$.
The vertices form the orbit of

$$
P=(\varphi^2(1-\xi),\ -\varphi^3+\varphi\xi+2\varphi\xi^2,\ \xi)
$$

under the 60 rotations of the icosahedron. Lean proves that all 60
points are distinct. The indexing below follows the
[rotation table](../Nopert/Icosahedral/RotationData.lean), with $P$ at index 0.

## Pentagonal hexecontahedron

The polar dual has one vertex per face of the snub dodecahedron. A pole
$Y$ represents the supporting plane $X\cdot Y=1$. Write $P=(x,y,z)$ and let

$$
Q=\tfrac12\big((1-\varphi)x-\varphi y+z,\ \varphi x-y+(1-\varphi)z,\ x+(\varphi-1)y+\varphi z\big).
$$

Lean proves that $Q$ is vertex 23 in the rotation table. Set

$$
d=\frac{1-Q_z/z}{Q_x y-Q_y x},\qquad h=\frac{1}{y+\varphi z}.
$$

The [vertex definition](../Nopert/PentagonalHexecontahedron/Geometry.lean) uses
three orbits of poles.

| Face indices | Pole | Orbit size |
| --- | --- | ---: |
| 0, 23, 54 | $(yd,-xd,1/z)$ | 60 |
| 0, 23, 33 | $(2-\varphi,0,1)$ | 20 |
| 0, 13, 31, 44, 53 | $(0,h,\varphi h)$ | 12 |

For example, vertex 54 is $(-x,-y,z)$. Its plane with $P$ and $Q$ fixes
the last coordinate of the pole at $1/z$, and evaluating at $Q$ gives
the formula for $d$. The other two poles lie on threefold and fivefold
axes. Lean checks repeated images on these axes over $\mathbb Z[\sqrt 5]$
and proves there are exactly 92 distinct vertices.

The [supporting face proof](../Nopert/PentagonalHexecontahedron/Faces.lean)
establishes the exact incidences in the table. For each of the 92 poles
$Y$, Lean proves $X\cdot Y\le 1$ for every snub dodecahedron vertex $X$,
with equality at three linearly independent vertices. These three vertices
determine the supporting plane uniquely.

Run [`python3 scripts/check_poles.py`](../scripts/check_poles.py) for a
separate check of the identification with the polar dual. It evaluates
the three formulas above using the rotation table, reducing polynomials
in $\xi$ via $\varphi=\xi^3+2\xi^2-1$ and $\varphi^2=\varphi+1$.
It checks the supporting inequalities and face incidences exactly.
There are 80 triangles and 12 pentagons. Each of the 150 edges occurs
in two faces. This check is independent of the Lean build.

## Reduction and certificates

The [reduction](../Nopert/Icosahedral/Chiral/Reduction.lean) uses icosahedral symmetry
twice. First choose an outer view proportional to $(1,p,q)$, up to sign,
with $p,q\ge 0$ and $261803p+161803q\le 100000$. Next maximize the
trace of the relative rotation over equivalent choices of the inner
orientation. This [bounds its Cayley vector](../Nopert/Icosahedral/Chiral/Cell.lean)
$r$ by $161803|r_i|+100000|r_{i+2}|\le 61804$ for each cyclic index $i$.

Write $r=\rho c$ where $c$ lies on one of six cube faces. A tree for each
face [covers](../Nopert/Icosahedral/Chiral/Cover.lean) the ranges $0\le p,\rho\le25/64$,
$0\le q\le5/8$ and $[-1,1]$ for each free coordinate of $c$. Two kinds
of leaf discard boxes outside the view or rotation constraints. The
remaining leaves rule out strict containment directly.

| Plan | Outside view | Outside rotation | Support checks | Total leaves |
| --- | ---: | ---: | ---: | ---: |
| [Snub dodecahedron](../Nopert/SnubDodecahedron/Certificates/Plan.lean) | 773 | 1,050 | 18,962 | 20,785 |
| [Pentagonal hexecontahedron](../Nopert/PentagonalHexecontahedron/Certificates/Plan.lean) | 951 | 1,356 | 28,944 | 31,251 |

A support check chooses inner vertices and nonzero integer pairs $(u,v)$
that sum to $(0,0)$. Each pair gives a direction $(-up-vq,u,v)$ in the
view plane. Strict containment would put each translated inner vertex
strictly below the outer maximum in its direction. Summing cancels the
translation. The [leaf proof](../Nopert/Chiral/Leaf.lean) shows that the sum
of the inner scores is at least the sum of the outer maxima.

Three details make the bound work even at the identity rotation.

1. [Interval arithmetic](../Nopert/Icosahedral/Chiral/Interval.lean) and the
   [orbit check](../Nopert/Icosahedral/Chiral/Orbit.lean) bound every coordinate
   of every vertex within one unit of its integer model after scaling by
   $10^{16}$. In a support comparison the errors of a vertex compared
   with itself cancel. Only comparisons with other vertices need the
   full rounding allowance.
2. Outer scores are affine in the view. Bounds at the four corners give
   an [interpolated upper bound](../Nopert/Chiral/Support.lean) throughout
   the box. The [packed check](../Nopert/Chiral/Packed.lean) verifies one
   comparison per vertex in separate 144-bit fields.
3. After clearing the positive Cayley denominator, the remaining
   [rotation error](../Nopert/Chiral/Error.lean) costs at most
   $32(|u|+|v|)\rho$ per term. This vanishes at $\rho=0$. The
   [polynomial check](../Nopert/Chiral/Arithmetic.lean) uses the shared
   [Bernstein coefficient test](../Nopert/Chiral/Kron.lean) on the entire closed box.

Each plan assigns subtrees to 16 batch modules. The
[loader](../Nopert/Icosahedral/Chiral/Load.lean) uses the shared
[support bounds](../Nopert/Chiral/Load.lean) to construct small subtrees
for kernel reduction. Lean checks the bounds,
the splits and the six roots. Replaying the proofs needs no search program.

## Sources

The coordinate conventions follow the Noperthedron work on the
[snub dodecahedron](https://github.com/jcreedcmu/Noperthedron/blob/bc31c747dbe7c3625249b5701866b91cc6c08469/Noperthedron/SnubDodecahedron/Statement.lean)
and its [polar dual](https://github.com/jcreedcmu/Noperthedron/blob/da2965b3b14d72ef24b3c073738d0edcbaa882ce/Noperthedron/PentagonalHexecontahedron/Statement.lean).
The two certificate searches and the shared checker were developed for
this project, building on the [snub cube proof](snub-cube.md),
the RID interval arithmetic and the kernel proof loader from
[NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron).
