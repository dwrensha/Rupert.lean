module

public import Nopert.Basic
public import Nopert.DeltoidalHexecontahedron.Certificates.Main

namespace DeltoidalHexecontahedron

/-- The signed cyclic permutations of McCooey's five generators. -/
public noncomputable abbrev vertices := Icosahedral.DH.deltoidalHexecontahedron

public theorem card_vertices : vertices.card = 62 :=
  Icosahedral.DH.card_deltoidalHexecontahedron

@[expose] public noncomputable def solid : Set ℝ³ := convexHull ℝ (vertices : Set ℝ³)

public theorem not_rupert : ¬ IsRupert solid := by
  rw [solid, rupert_iff_rupert_finset]
  exact Icosahedral.DH.deltoidalHexecontahedron_not_rupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end DeltoidalHexecontahedron
