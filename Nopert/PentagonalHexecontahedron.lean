module

public import Nopert.Basic
public import Nopert.PentagonalHexecontahedron.Faces
public import Nopert.PentagonalHexecontahedron.Certificates.All

namespace PentagonalHexecontahedron

@[expose] public noncomputable def solid : Set ℝ³ := convexHull ℝ (vertices : Set ℝ³)

public theorem not_rupert : ¬ IsRupert solid := by
  rw [solid, rupert_iff_rupert_finset]
  apply IcoChiral.exclude symmetry (IcoChiral.lists_image vertex) grid_valid close
  intro f hf
  interval_cases f
  · exact root_0
  · exact root_1
  · exact root_2
  · exact root_3
  · exact root_4
  · exact root_5

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end PentagonalHexecontahedron
