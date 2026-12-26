module

meta import Rupert.CheckAxioms
public import Rupert.Basic
public import Rupert.CandidateNopert214
public import Rupert.Coordinates
public import Rupert.Cube
public import Rupert.Cuboctahedron
public import Rupert.DeltoidalIcositetrahedron
public import Rupert.DisdyakisDodecahedron
public import Rupert.DisdyakisTriacontahedron
public import Rupert.Dodecahedron
public import Rupert.Equivalences.AffineCoordinates
public import Rupert.Equivalences.CoordinatesVertices
public import Rupert.Equivalences.Vertices
public import Rupert.Icosahedron
public import Rupert.Icosidodecahedron
public import Rupert.Octahedron
public import Rupert.PentagonalIcositetrahedron
public import Rupert.PentakisDodecahedron
public import Rupert.QuadraticShadow
public import Rupert.Quaternion
public import Rupert.RationalShadow
public import Rupert.RhombicDodecahedron
public import Rupert.RhombicTriacontahedron
public import Rupert.Rhombicuboctahedron
public import Rupert.Square
public import Rupert.Tetrahedron
public import Rupert.TetrakisHexahedron
public import Rupert.TriakisIcosahedron
public import Rupert.TriakisOctahedron
public import Rupert.TriakisTetrahedron
public import Rupert.Tribonacci
public import Rupert.TribonacciShadow
public import Rupert.TruncatedCube
public import Rupert.TruncatedCuboctahedron
public import Rupert.TruncatedDodecahedron
public import Rupert.TruncatedIcosahedron
public import Rupert.TruncatedIcosidodecahedron
public import Rupert.TruncatedOctahedron
public import Rupert.TruncatedTetrahedron
public import Rupert.VertexOrbits
public import Rupert.Vertices

-- Equivalences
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
