module

meta import Rupert.CheckAxioms
public import Rupert.Basic
public import Rupert.Coordinates
public import Rupert.Equivalences.AffineCoordinates
public import Rupert.Equivalences.CoordinatesVertices
public import Rupert.Equivalences.Orientation
public import Rupert.Equivalences.Vertices
public import Rupert.QuadraticShadow
public import Rupert.Quaternion
public import Rupert.RationalShadow
public import Rupert.Solids.CandidateNopert214
public import Rupert.Solids.Cube
public import Rupert.Solids.Cuboctahedron
public import Rupert.Solids.DeltoidalIcositetrahedron
public import Rupert.Solids.DisdyakisDodecahedron
public import Rupert.Solids.DisdyakisTriacontahedron
public import Rupert.Solids.Dodecahedron
public import Rupert.Solids.Icosahedron
public import Rupert.Solids.Icosidodecahedron
public import Rupert.Solids.Octahedron
public import Rupert.Solids.PentagonalIcositetrahedron
public import Rupert.Solids.PentakisDodecahedron
public import Rupert.Solids.RhombicDodecahedron
public import Rupert.Solids.RhombicTriacontahedron
public import Rupert.Solids.Rhombicuboctahedron
public import Rupert.Solids.Square
public import Rupert.Solids.Tetrahedron
public import Rupert.Solids.TetrakisHexahedron
public import Rupert.Solids.TriakisIcosahedron
public import Rupert.Solids.TriakisOctahedron
public import Rupert.Solids.TriakisTetrahedron
public import Rupert.Solids.TruncatedCube
public import Rupert.Solids.TruncatedCuboctahedron
public import Rupert.Solids.TruncatedDodecahedron
public import Rupert.Solids.TruncatedIcosahedron
public import Rupert.Solids.TruncatedIcosidodecahedron
public import Rupert.Solids.TruncatedOctahedron
public import Rupert.Solids.TruncatedTetrahedron
public import Rupert.Tribonacci
public import Rupert.TribonacciShadow
public import Rupert.VertexOrbits
public import Rupert.Vertices

-- Equivalences
run_cmd Rupert.checkAxioms ``rupert_oriented_iff_rupert
run_cmd Rupert.checkAxioms ``affine_rupert_iff_rupert_set
run_cmd Rupert.checkAxioms ``rupert_iff_rupert_vertices
run_cmd Rupert.checkAxioms ``rupert_iff_rupert_finset

-- Platonic solids
run_cmd Rupert.checkAxioms ``Cube.rupert
run_cmd Rupert.checkAxioms ``Tetrahedron.rupert
run_cmd Rupert.checkAxioms ``Octahedron.rupert
run_cmd Rupert.checkAxioms ``Dodecahedron.rupert
run_cmd Rupert.checkAxioms ``Icosahedron.rupert

-- Archimedean solids
run_cmd Rupert.checkAxioms ``TruncatedTetrahedron.rupert
run_cmd Rupert.checkAxioms ``Cuboctahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedOctahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedCube.rupert
run_cmd Rupert.checkAxioms ``Rhombicuboctahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedCuboctahedron.rupert
run_cmd Rupert.checkAxioms ``Icosidodecahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedDodecahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedIcosahedron.rupert
run_cmd Rupert.checkAxioms ``TruncatedIcosidodecahedron.rupert

-- Catalan solids
run_cmd Rupert.checkAxioms ``TriakisTetrahedron.rupert
run_cmd Rupert.checkAxioms ``RhombicDodecahedron.rupert
run_cmd Rupert.checkAxioms ``TetrakisHexahedron.rupert
run_cmd Rupert.checkAxioms ``TriakisOctahedron.rupert
run_cmd Rupert.checkAxioms ``DeltoidalIcositetrahedron.rupert
run_cmd Rupert.checkAxioms ``DisdyakisDodecahedron.rupert
run_cmd Rupert.checkAxioms ``RhombicTriacontahedron.rupert
run_cmd Rupert.checkAxioms ``TriakisIcosahedron.rupert
run_cmd Rupert.checkAxioms ``PentakisDodecahedron.rupert
run_cmd Rupert.checkAxioms ``DisdyakisTriacontahedron.rupert
run_cmd Rupert.checkAxioms ``PentagonalIcositetrahedron.rupert

-- Other examples
run_cmd Rupert.checkAxioms ``Square.square_is_rupert
run_cmd Rupert.checkAxioms ``CandidateNopert214.rupert
