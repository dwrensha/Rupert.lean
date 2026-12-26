module

public import Rupert.Basic
public import Rupert.Coordinates
public import Rupert.Cube
public import Rupert.Dodecahedron
public import Rupert.Equivalences.AffineCoordinates
public import Rupert.Equivalences.CoordinatesVertices
public import Rupert.Equivalences.Vertices
public import Rupert.GoldenShadow
public import Rupert.Icosahedron
public import Rupert.Nopert214
public import Rupert.Octahedron
public import Rupert.Quaternion
public import Rupert.RationalShadow
public import Rupert.Square
public import Rupert.Tetrahedron
public import Rupert.TriakisTetrahedron
public import Rupert.Vertices

@[expose] public section

--- main results

/--
info: 'Cube.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cube.rupert

/--
info: 'Square.square_is_rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Square.square_is_rupert

/--
info: 'Tetrahedron.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tetrahedron.rupert

/--
info: 'Octahedron.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Octahedron.rupert

/--
info: 'Dodecahedron.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Dodecahedron.rupert

/--
info: 'Icosahedron.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Icosahedron.rupert

/--
info: 'TriakisTetrahedron.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TriakisTetrahedron.rupert

/--
info: 'Nopert214.rupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nopert214.rupert

/--
info: 'affine_rupert_iff_rupert_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms affine_rupert_iff_rupert_set

/--
info: 'rupert_iff_rupert_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rupert_iff_rupert_vertices

/--
info: 'rupert_iff_rupert_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rupert_iff_rupert_finset
