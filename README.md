# Rupert.lean

This project formalizes the [Rupert problem](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube)
in [Lean](https://lean-lang.org/). Given two congruent copies of a convex
polyhedron, can we cut a hole in one copy that the other fits through?

## Build

With [elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
```

The default build and CI check `Rupert`, which includes the shared definitions,
equivalence proofs and positive results. The larger certificate proofs are opt-in.

| Command | What it checks |
| --- | --- |
| `lake build Nopert.SnubCube` | One negative result. Substitute any target from the table below. |
| `lake build Nopert` | All five negative results |
| `lake build RupertAll` | All positive and negative results |

The same names work as Lean imports. For example, `import Nopert.SnubCube`
gives you `SnubCube.not_rupert`. After `lake build RupertAll`, you can use
positive and negative results together.

```lean
import RupertAll

example : IsRupert Cube.solid := Cube.rupert
example : ¬ IsRupert SnubCube.solid := SnubCube.not_rupert
```

## Definition

[`IsRupert`](Rupert/Basic.lean) applies to sets in any finite-dimensional Euclidean
affine space. Two copies can be moved by isometries so that, when projected
orthogonally onto a common hyperplane, the closure of one shadow lies in the
interior of the other. `IsRupertPair` allows the two sets to differ.

In three dimensions, [`IsRupert3D`](Rupert/Coordinates.lean) describes the same
property using rotation matrices, a planar translation, and projection onto
the xy-plane.

Each example defines `solid` as a convex hull. The [vertex formulations](Rupert/Vertices.lean)
share a single rotation-and-projection criterion. Positive proofs typically use
`IsRupertVertices` for an indexed family, while the certificate proofs use
`IsRupertFinset` for a finite set. The [equivalence theorems](Rupert/Equivalences/CoordinatesVertices.lean)
connect both to `IsRupert`.

```lean
import Rupert

example : IsRupertVertices Cube.cube :=
  (rupert_iff_rupert_vertices Cube.cube).mp Cube.rupert
```

## Positive results

The project covers all five Platonic solids, all 13 Archimedean solids and
all 13 Catalan solids. Of these 31 solids, 26 are Rupert and five have
[negative results](#negative-results).

### Platonic solids and other examples

| Shape | Theorem |
| --- | --- |
| Square | [`Square.square_is_rupert`](Rupert/Square.lean) |
| Cube | [`Cube.rupert`](Rupert/Cube.lean) |
| Tetrahedron | [`Tetrahedron.rupert`](Rupert/Tetrahedron.lean) |
| Octahedron | [`Octahedron.rupert`](Rupert/Octahedron.lean) |
| Dodecahedron | [`Dodecahedron.rupert`](Rupert/Dodecahedron.lean) |
| Icosahedron | [`Icosahedron.rupert`](Rupert/Icosahedron.lean) |
| Candidate nopert #214 | [`CandidateNopert214.rupert`](Rupert/CandidateNopert214.lean) |

### Archimedean solids and their Catalan duals

Each linked module proves `rupert : IsRupert solid` in its own namespace.
For example, `TruncatedCube.rupert` and `TriakisOctahedron.rupert` give
independent passages for a dual pair.

| Archimedean | Catalan | Support constant h |
| --- | --- | ---: |
| [Truncated tetrahedron](Rupert/TruncatedTetrahedron.lean) | [Triakis tetrahedron](Rupert/TriakisTetrahedron.lean) | 3 |
| [Cuboctahedron](Rupert/Cuboctahedron.lean) | [Rhombic dodecahedron](Rupert/RhombicDodecahedron.lean) | 2 |
| [Truncated octahedron](Rupert/TruncatedOctahedron.lean) | [Tetrakis hexahedron](Rupert/TetrakisHexahedron.lean) | 6 |
| [Truncated cube](Rupert/TruncatedCube.lean) | [Triakis octahedron](Rupert/TriakisOctahedron.lean) | 1 |
| [Rhombicuboctahedron](Rupert/Rhombicuboctahedron.lean) | [Deltoidal icositetrahedron](Rupert/DeltoidalIcositetrahedron.lean) | 2 + 3√2 |
| [Truncated cuboctahedron](Rupert/TruncatedCuboctahedron.lean) | [Disdyakis dodecahedron](Rupert/DisdyakisDodecahedron.lean) | 42 + 21√2 |
| [Icosidodecahedron](Rupert/Icosidodecahedron.lean) | [Rhombic triacontahedron](Rupert/RhombicTriacontahedron.lean) | 2 + 2φ |
| [Truncated dodecahedron](Rupert/TruncatedDodecahedron.lean) | [Triakis icosahedron](Rupert/TriakisIcosahedron.lean) | 8 + 9φ |
| [Truncated icosahedron](Rupert/TruncatedIcosahedron.lean) | [Pentakis dodecahedron](Rupert/PentakisDodecahedron.lean) | 9 + 21φ |
| [Truncated icosidodecahedron](Rupert/TruncatedIcosidodecahedron.lean) | [Disdyakis triacontahedron](Rupert/DisdyakisTriacontahedron.lean) | 30 + 120φ |

The coordinates use a common orientation for each pair. For an Archimedean
vertex $x$ and a Catalan vertex $y$, the scaling gives $x\cdot y \le h$,
with equality precisely on the face corresponding to $y$. Here $\varphi$
is the golden ratio. This describes the coordinate choices. The Lean
proofs establish the Rupert property directly for each explicit convex hull.

The [pentagonal icositetrahedron](Rupert/PentagonalIcositetrahedron.lean)
is also Rupert, while its dual, the [snub cube](Nopert/SnubCube.lean), is not.
Let $t$ be the [tribonacci constant](Rupert/Tribonacci.lean).
The 38 vertices are the orbits of $(t^2,t^2,t^2)$, $(t^3,0,0)$ and
$(1,1+2t,t^2)$ under rotations of the cube. The support constant with
the snub cube is $t^5$.

### How the positive proofs work

[VertexOrbits](Rupert/VertexOrbits.lean) generates vertices by sign changes
and cyclic permutations. For example, the 120 vertices of the truncated
icosidodecahedron come from five triples. Two rational quaternions specify the
rotations. A [triangle certificate](Rupert/RationalShadow.lean) then places
each projected inner vertex strictly inside a triangle of projected outer
vertices. Convexity gives containment of the whole inner shadow.

For quadratic coordinates, [QuadraticShadow](Rupert/QuadraticShadow.lean)
reduces each signed area to $a + bt$ with rational $a,b$ and $t$ equal to
$\sqrt 2$ or $\varphi$. The sign of $b$ tells us which end of a rational
interval around $t$ gives a lower bound. Lean checks that bound using
exact arithmetic.

For the pentagonal icositetrahedron, [TribonacciShadow](Rupert/TribonacciShadow.lean)
uses $t^3 = 1 + t + t^2$ to reduce each area to $a + bt + ct^2$.
Bounding the last two terms separately lets the same triangle checker
verify the passage with ten triangles.

## Negative results

For each of these solids, `not_rupert` proves that no choice of two rotations
and a planar translation puts one projection strictly inside the other.

| Solid | Lake target and Lean import | Vertices | Proof |
| --- | --- | ---: | --- |
| Rhombicosidodecahedron (RID) | [`Nopert.Rhombicosidodecahedron`](Nopert/Rhombicosidodecahedron.lean) | [60](Nopert/Rhombicosidodecahedron/Standard.lean) | [Proof notes](docs/rhombicosidodecahedron.md) |
| Deltoidal hexecontahedron | [`Nopert.DeltoidalHexecontahedron`](Nopert/DeltoidalHexecontahedron.lean) | [62](Nopert/DeltoidalHexecontahedron/Standard.lean) | [Proof notes](docs/deltoidal-hexecontahedron.md) |
| Snub cube | [`Nopert.SnubCube`](Nopert/SnubCube.lean) | [24](Nopert/SnubCube/Geometry.lean) | [Proof notes](docs/snub-cube.md) |
| Snub dodecahedron | [`Nopert.SnubDodecahedron`](Nopert/SnubDodecahedron.lean) | [60](Nopert/SnubDodecahedron/Geometry.lean) | [Proof notes](docs/chiral-icosahedral.md#snub-dodecahedron) |
| Pentagonal hexecontahedron | [`Nopert.PentagonalHexecontahedron`](Nopert/PentagonalHexecontahedron.lean) | [92](Nopert/PentagonalHexecontahedron/Geometry.lean) | [Proof notes](docs/chiral-icosahedral.md#pentagonal-hexecontahedron) |

Each module exports `vertices`, `card_vertices`, `solid` and `not_rupert`.
Lean's kernel checks the embedded certificates. Each build prints the axioms of
`not_rupert` and fails if it depends on any axiom outside `propext`,
`Classical.choice` and `Quot.sound`.

## Compile times and tree sizes

| Solid | Compile time | Global nodes | Global leaves | Max depth | Local checks | Tree bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rhombicosidodecahedron | 1 min 22 s | 39,602 | 19,804 | 46 | 7,936 leaves | 146,479 |
| Deltoidal hexecontahedron | 2 min 9 s | 48,384 | 24,195 | 50 | 6,825 leaves | 173,252 |
| Snub cube | 48 s | 25,388 | 12,697 | 36 | 39 blocks | 765,827 |
| Snub dodecahedron | 59 s | 41,564 | 20,785 | 37 | None | 1,422,161 |
| Pentagonal hexecontahedron | 1 min 39 s | 62,496 | 31,251 | 28 | None | 2,176,160 |

Each solid has six global binary trees. Nodes include splits and leaves.
Depth counts splits from a root. Local checks are counted once even when
several global leaves invoke them. The RID count includes 313 corner leaves
and 7,623 other local leaves. The snub cube uses a separate cover of 39
blocks for the exact contacts. The two remaining proofs cover all cases
in their global trees.

**Tree bytes** counts the uncompressed UTF-8 contents of all global and
local tree strings, including spaces, batch references and batch data.
It excludes surrounding Lean code, separate contact tables and the snub
cube's 39 blocks. The RID and deltoidal proofs reconstruct supporting
normals from vertex indices. The other three store numeric witnesses
directly in the trees, which takes more bytes per leaf.
Run [`python3 scripts/tree_stats.py`](scripts/tree_stats.py) to reproduce
the counts from the Lean sources.

These timings predate the [integration of the five proofs](https://github.com/dwrensha/Rupert.lean/commit/3f9cf23834233b99dac251fc789ce30175630777).
They are wall-clock measurements rounded to the nearest second, using
Lean 4.37.1 and cached Mathlib on a Ryzen 9 5950X with 16 logical CPUs
available. The shared library, including the packed checker, took
35 s to build. The table excludes that time. The pentagonal
hexecontahedron reuses the snub dodecahedron geometry built in the
preceding step.

To benchmark the current sources, start with a fresh project build directory.
Build the shared modules first, then time each solid separately.

```sh
lake exe cache get
shared=$(find Nopert/Cayley Nopert/Chiral Nopert/Geometry Nopert/Icosahedral -name '*.lean')
time lake build Nopert.Basic $shared
time lake build Nopert.DeltoidalHexecontahedron
time lake build Nopert.Rhombicosidodecahedron
time lake build Nopert.SnubCube
time lake build Nopert.SnubDodecahedron
time lake build Nopert.PentagonalHexecontahedron
```

## Reusing the Nopert proofs

For a new proof, `import Nopert.Basic` provides the affine and finite-set
definitions, their equivalence and the axiom check.
Import the modules you need from [Geometry](Nopert/Geometry)
for Euclidean geometry or [Cayley](Nopert/Cayley) for rotation coordinates
and polynomial bounds.

For a solid with icosahedral symmetry, start with [Icosahedral](Nopert/Icosahedral).

- [Rotations](Nopert/Icosahedral/Rotations.lean) defines the 60 rotations.
  Prove that they preserve your vertex set. Then
  [ChamberOrbit](Nopert/Icosahedral/ChamberOrbit.lean) puts a viewing direction
  in a fundamental chamber and [Reduction](Nopert/Icosahedral/Reduction.lean)
  bounds the Cayley coordinates of a maximal-trace rotation.
- [Separation](Nopert/Icosahedral/Separation) gives bounds for separating
  projections using supporting normals. [Contact](Nopert/Icosahedral/Contact)
  supplies interval arithmetic and local coordinate frames for poses
  near contact.

Each negative result has its own directory with a `Certificates/` subdirectory for
the plans, batches and their checks. The [RID](Nopert/Rhombicosidodecahedron)
and [deltoidal](Nopert/DeltoidalHexecontahedron) proofs use the Lean namespaces
`Icosahedral.RID` and `Icosahedral.DH`. To follow either proof back to the
checks, start with [RID](Nopert/Rhombicosidodecahedron/Certificates/Main.lean)
or [deltoidal](Nopert/DeltoidalHexecontahedron/Certificates/Main.lean) certificate assembly.

The snub cube, snub dodecahedron and pentagonal hexecontahedron share
[Chiral](Nopert/Chiral). The `Chiral` namespace contains the polynomial
[expressions](Nopert/Chiral/Expressions.lean), [sign test](Nopert/Chiral/Kron.lean)
and [box subdivision](Nopert/Chiral/Boxes.lean). `Chiral.Packed` adds
[support checks](Nopert/Chiral/Check.lean) for approximate vertex coordinates.
[Icosahedral/Chiral](Nopert/Icosahedral/Chiral) specializes the search region
and tree checker to icosahedral symmetry. The [snub cube](Nopert/SnubCube) has
its own search region and a [three-model check](Nopert/SnubCube/Check.lean)
for close comparisons.

After `lake build RupertAll`, run [`lake env lean scripts/check_imports.lean`](scripts/check_imports.lean)
to check that `Rupert` stays independent of the negative proofs and that
the shared modules under `Nopert/` import none of the five solids.
The only import between these proofs is the pentagonal hexecontahedron's use of the
[snub dodecahedron geometry](Nopert/SnubDodecahedron/Geometry.lean) to define
its polar dual.

## Related projects

The [Noperthedron Project](https://github.com/jcreedcmu/Noperthedron)
is working on formalizing a proof that the [Noperthedron](https://arxiv.org/abs/2508.18475) is not Rupert.

[Tom 7’s Noperts](https://github.com/tom7/noperts) includes Lean
verifications for the snub cube, snub dodecahedron, deltoidal hexecontahedron
and pentagonal hexecontahedron. Tom Murphy’s [snub cube notes](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md)
helped us identify the continuous family of contacts in
[our proof](docs/snub-cube.md#exact-contacts).

For those four solids, Lean’s kernel checks Tom’s proof that valid
certificates rule out a Rupert passage. His [verifier](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md#what-is-proved-and-what-is-verified)
checks the external certificate data using natively compiled Lean code.
That step relies on the Lean compiler and runtime.

This project gives kernel-only proofs for all five solids. The
certificates are embedded in the Lean sources, and Lean’s kernel checks
the certificate computations as part of each proof.

## Videos

This video explains the proof for the triakis tetrahedron.

[<img src="http://img.youtube.com/vi/jDTPBdxmxKw/maxresdefault.jpg" height="300px">](https://youtu.be/jDTPBdxmxKw)

Known solutions for Platonic, Catalan, and Archimedean solids are
visualized in this video.

[<img src="http://img.youtube.com/vi/evKFok65t_E/maxresdefault.jpg" height="300px">](https://youtu.be/evKFok65t_E)

## License and provenance

Licensed under the [Apache License, Version 2.0](LICENSE).

The five negative results, their certificates, scripts and proof notes were
[integrated in commit 3f9cf23](https://github.com/dwrensha/Rupert.lean/commit/3f9cf23834233b99dac251fc789ce30175630777)
from upstream revision `8c3c45d5b3e2923d6283efcbf52486690cd6d850`.

The RID and deltoidal proof sources and accompanying notes come from
[Noperthedron](https://github.com/jcreedcmu/Noperthedron), branch
`research/deltoidal-hexecontahedron`, commit
`12384b0c41342c2c322d84aaa14c6af37a7759ac`. This project separates the
shared icosahedral geometry from the two proofs, parallelizes the RID
contact checks and adapts the notes to the new layout.

The [snub cube notes](docs/snub-cube.md#checking-and-provenance) describe
the proof and its use of code from NopertTriakisTetrahedron and Noperthedron.
The [icosahedral proof notes](docs/chiral-icosahedral.md#sources) link the
sources for the snub dodecahedron and pentagonal hexecontahedron coordinates.

Upstream credits include [NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron)
for the Cayley matrix code and
[badly-drawn-wizards/noperthedron](https://github.com/badly-drawn-wizards/noperthedron)
© 2025 Reuben Steenekamp. Both are licensed under Apache 2.0.
