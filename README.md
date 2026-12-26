# Rupert.lean

This project is a formalization of the
[Rupert Problem](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube) in
the [Lean](https://lean-lang.org/) theorem prover.

Roughly speaking, the problem asks:
given two congruent copies of a convex polyhedron,
can we cut a hole in one copy, such that the other copy fits through the hole?

## Definition

[`IsRupert`](Rupert/Affine.lean) applies to sets in any finite-dimensional Euclidean
affine space. Two copies can be moved by isometries so that, when projected
orthogonally onto a common hyperplane, the closure of one shadow lies in the
interior of the other. `IsRupertPair` allows the two sets to differ.

Each example defines `solid` as the convex hull of its vertices. In three
dimensions, [`rupert_iff_rupert_vertices`](Rupert/Equivalences/RupertEquivRupertSet.lean)
connects this definition to the original rotation-matrix formulation, now
called [`IsRupertVertices`](Rupert/Basic.lean).

```lean
import Rupert

example : IsRupert Cube.solid := Cube.rupert

example : IsRupertVertices Cube.cube :=
  (rupert_iff_rupert_vertices Cube.cube).mp Cube.rupert
```

## Main Results
|  |  |
| ----- | ---- |
|cube | [Rupert/Cube.lean](Rupert/Cube.lean) |
|tetrahedron | [Rupert/Tetrahedron.lean](Rupert/Tetrahedron.lean)|
|octahedron | [Rupert/Octahedron.lean](Rupert/Octahedron.lean)|
|dodecahedron | [Rupert/Dodecahedron.lean](Rupert/Dodecahedron.lean)|
|icosahedron | [Rupert/Icosahedron.lean](Rupert/Icosahedron.lean)|
|triakis tetrahedron | [Rupert/TriakisTetrahedron.lean](Rupert/TriakisTetrahedron.lean)|
|nopert #214 | [Rupert/Nopert214.lean](Rupert/Nopert214.lean)|

## Related Projects

The [Noperthedron Project](https://github.com/jcreedcmu/Noperthedron)
is working on formalizing a proof that the [Noperthedron](https://arxiv.org/abs/2508.18475) is not Rupert.

## Videos

The proof for the triakis tetrahedron is explained in this video:

[<img src="http://img.youtube.com/vi/jDTPBdxmxKw/maxresdefault.jpg" height="300px">](https://youtu.be/jDTPBdxmxKw)

Known solutions for Platonic, Catalan, and Archimedean solids are
visualized in this video:

[<img src="http://img.youtube.com/vi/evKFok65t_E/maxresdefault.jpg" height="300px">](https://youtu.be/evKFok65t_E)

