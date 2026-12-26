# The deltoidal hexecontahedron

Run `lake build Nopert.DeltoidalHexecontahedron` to check
[`DeltoidalHexecontahedron.not_rupert`](../Nopert/DeltoidalHexecontahedron.lean).
The [underlying theorem](../Nopert/DeltoidalHexecontahedron/Certificates/Main.lean) is
`Icosahedral.DH.deltoidalHexecontahedron_not_rupert`.

## From vertices to six boxes

[Standard.lean](../Nopert/DeltoidalHexecontahedron/Standard.lean) uses David McCooey's five
generators, with cyclic permutations and independent signs. In particular
every vertex has its antipode. Lean verifies that the 62 points in the
working table give exactly this set after the rotation
`(x, y, z) ↦ (y, x, −z)`.

The [finite-set criterion](../Rupert/Vertices.lean) allows two arbitrary
rotations and a planar translation. Central symmetry eliminates the translation.
If the inner shadow fits strictly at an offset, it fits at the opposite
offset too. Convexity of the outer shadow's interior gives a fit at zero.

The [reduction](../Nopert/DeltoidalHexecontahedron/Reduction.lean) uses the same
[60 rotations](../Nopert/Icosahedral/Rotations.lean) as the
[rhombicosidodecahedron proof](rhombicosidodecahedron.md).
For φ = (1 + √5)/2 the outer viewing direction can be taken proportional
to `(A, B, 1)` with `A, B ≥ 0` and `φ²A + φB ≤ 1`. The global boxes use
stereographic coordinates, so the same view is proportional to
`(2u, 2v, 1 − u² − v²)`. Among equivalent relative rotations choose one
of maximal trace. Write its Cayley vector as a nonnegative radius times a
direction on one of the six faces of the cube.

The six [global trees](../Nopert/DeltoidalHexecontahedron/Certificates/Plan.lean) have 24,195 leaves.

| Leaves | What Lean checks |
| ---: | --- |
| 4,009 | The chamber or maximal-trace condition fails. |
| 18,705 | Two normals give a separating line for a specified inner vertex. |
| 1,481 | The entire box lies in a [local region](../Nopert/DeltoidalHexecontahedron/Bridge.lean). |

For the [two-normal test](../Nopert/DeltoidalHexecontahedron/Gap.lean), each normal scores
the same rotated inner vertex at least as high as every outer vertex.
Their dot products with the view have opposite signs. A positive combination
therefore lies in the projection plane and still separates the vertex.
The vertex coordinates depend affinely on √5, so it suffices to check the
linear comparisons at two enclosing rational endpoints.

For both global and local tests, Lean verifies [support](../Nopert/DeltoidalHexecontahedron/Support.lean)
using at most five neighbors. At one representative of each of three vertex
orbits, the table expresses every vertex difference as a nonnegative
combination of incident edge directions. The group transports these
identities to the other vertices.

## Keeping exact contacts

Strict containment fails even when an inner vertex just touches a supporting
line. Near such poses, bounding a gap term by term can lose a cancellation
that persists through arbitrarily many subdivisions.

* [Charts 0–7](../Nopert/DeltoidalHexecontahedron/Caps.lean) cover two exceptional views,
  `(0, 0, 1)` and `((5 − √5)/10, (3√5 − 5)/10, 1)`. Their sectors follow
  changes in the supporting edges. A half-turn about the view preserves the
  inner shadow. [Comparing the two representations](../Nopert/DeltoidalHexecontahedron/Flip.lean)
  lets us choose the smaller local Cayley norm. The proof factors a common
  scale `0 ≤ h ≤ 1/20` out of the view displacement and the local rotation,
  including the case `h = 0`.
* [Charts 8–11](../Nopert/DeltoidalHexecontahedron/Tubes.lean) cover families of contacts as
  the view varies. Composing with the half-turn about the current view brings
  the relative rotation close to a half-turn about one of three fixed axes.
  The checker verifies this with interval bounds on the quaternion product.

A [local witness](../Nopert/DeltoidalHexecontahedron/Contact.lean) chooses an inner vertex
and a directed outer edge. Crossing the edge direction with the view gives
a candidate supporting normal in the projection plane. The
[checker](../Nopert/DeltoidalHexecontahedron/LocalCheck.lean) verifies support and bounds the
gap after clearing a positive denominator. Sometimes two gaps have opposite
first-order coefficients for rotation about the central viewing direction.
A positive weighted sum cancels this term exactly. If the sum is nonnegative,
at least one vertex reaches its supporting line.

The 168 local roots have 6,825 leaves. Of these, 5,202 use one contact,
563 use a pair and 1,060 exclude a representation by the half-turn comparison.

## Reproducing the checks

The checked-in Lean sources include the split plans and contact indices.
[Search.lean](../Nopert/DeltoidalHexecontahedron/Certificates/Search.lean) uses floating point to
reconstruct candidate integer normals. [Load.lean](../Nopert/DeltoidalHexecontahedron/Certificates/Load.lean)
distributes the work over 16 modules and submits trees of at most 16 leaves
at a time to the kernel. Each local chart also proves by reflexivity that
its precomputed bounds agree with the exact checker. [Sound.lean](../Nopert/DeltoidalHexecontahedron/Sound.lean)
proves coverage and combines the local and global results.

The earlier [deltoidal study](https://github.com/jcreedcmu/Noperthedron/tree/b45e0b34b2b7892dda05f44e69da6e9eeebeef9b/Noperthedron/PentagonalHexecontahedron)
provided the coordinate convention in `DHStatement.lean` and guidance on
the exceptional contacts in `CapChart.lean` and `TieCheck.lean`.
