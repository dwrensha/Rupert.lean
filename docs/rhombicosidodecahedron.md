# The standard rhombicosidodecahedron

Run `lake build Nopert.Rhombicosidodecahedron` to check
[`Rhombicosidodecahedron.not_rupert`](../Nopert/Rhombicosidodecahedron.lean).
The [underlying theorem](../Nopert/Rhombicosidodecahedron/Certificates/Main.lean) is
`Icosahedral.RID.CompleteProof.regularRID_nonRupert`.

## Which solid?

Write φ = (1 + √5)/2. Take all cyclic permutations and independent sign choices of

```
(1, 1, 2 + √5)
(1 + φ, φ, 2φ)
(2 + φ, 0, 1 + φ)
```

These are the usual edge-length-two coordinates. [Standard.lean](../Nopert/Rhombicosidodecahedron/Standard.lean)
defines the finite set directly and proves that it has 60 distinct elements.
The proof uses a [table of vertices](../Nopert/Rhombicosidodecahedron/VertexData.lean) in a frame
adapted to the [60 icosahedral rotations](../Nopert/Icosahedral/Rotations.lean).
[Geometry.lean](../Nopert/Rhombicosidodecahedron/Geometry.lean) proves that the rotations preserve
the vertex set. Lean checks both inclusions between the standard and
tabulated vertex sets under the rotation (x, y, z) ↦ (y, x, −z), then
transports a hypothetical passage through that rotation.

## Why the extra charts?

Away from contact, the [global cover](../Nopert/Rhombicosidodecahedron/Certificates/Plan.lean)
uses the shared [separation](../Nopert/Icosahedral/Separation/Check.lean) and
[packed domain](../Nopert/Icosahedral/PackedDomain.lean) checkers. A separating witness only needs to rule out **strict** containment.
At a limiting pose a projected vertex can sit exactly on a supporting line.
A bound that loses the cancellation at that pose can keep failing, however
small the box gets.

The global trees have 19,804 leaves. Of these, 60 refer to the original
aligned corner charts and 167 refer to three additional neighborhoods.
[Bridge.lean](../Nopert/Rhombicosidodecahedron/Contact/Bridge.lean) proves that the latter
boxes satisfy the hypotheses of [Regions.lean](../Nopert/Rhombicosidodecahedron/Contact/Regions.lean).

* The diagonal chart is centered at the identity rotation and an exceptional
  viewing direction on the chamber wall.
* The lower and upper charts follow contacts near a 36° rotation about a
  fivefold axis. [Center.lean](../Nopert/Rhombicosidodecahedron/Contact/Center.lean) handles
  both signs of the rotation. On the upper chart, a half-turn about the view
  and an inner symmetry give a second representation of the same containment.
  [Switch.lean](../Nopert/Rhombicosidodecahedron/Contact/Switch.lean) proves that one can use
  the representation with the smaller local Cayley norm.

The [normalization](../Nopert/Rhombicosidodecahedron/Contact/Patches.lean) separates the
overall displacement from displacement transverse to contact. Both scales
are nonnegative. Keeping their factors explicit in the
[polynomial bounds](../Nopert/Rhombicosidodecahedron/Contact/Check.lean) preserves exact
zeros. The proof includes the zero-scale cases. A contact witness picks an
inner vertex, an outer vertex and a direction. Four neighboring edges
certify support at the outer vertex. Lean then proves that the inner vertex
reaches or crosses the supporting line.

The three [local plans](../Nopert/Rhombicosidodecahedron/Certificates/ContactPlan.lean) contain 66 roots
and 7,623 leaves. Together with the 313 original corner leaves these are
shared between the global boxes that refer to them. The plans are search
results. Lean's kernel checks their arithmetic, their coverage, and the
geometric implications. The build uses only the checked-in Lean sources.

The [contact checker](../Nopert/Rhombicosidodecahedron/Certificates/Contacts.lean) splits the
66 trees into 888 subtrees of at most 16 leaves each. Sixteen Lake
workers check these subtrees by reflexivity, using one precomputed
coefficient table per chart. Lean verifies each table against its
defining formula. At each split, `contact_join` requires proofs for
the two halves of the parent box. Joining the subtrees this way gives
the same coverage theorem for each chart as checking whole roots.

The contact analysis was informed by the
[blow-up construction in Nopert.jl](https://github.com/oscardssmith/Nopert.jl/blob/2188a85a6744926c9033d6d3b38f022965974496/src/blowup.jl)
and its [rhombicosidodecahedron experiments](https://github.com/oscardssmith/Nopert.jl/tree/2188a85a6744926c9033d6d3b38f022965974496/scripts/rhombi).
