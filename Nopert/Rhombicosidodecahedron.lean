module

public import Nopert.Basic
public import Nopert.Rhombicosidodecahedron.Certificates.Main

namespace Rhombicosidodecahedron

/-- Standard coordinates with edge length two. -/
public noncomputable abbrev vertices := Icosahedral.RID.regularRID

public theorem card_vertices : vertices.card = 60 :=
  Icosahedral.RID.card_regularRID

@[expose] public noncomputable def solid : Set ℝ³ := convexHull ℝ (vertices : Set ℝ³)

public theorem not_rupert : ¬ IsRupert solid := by
  rw [solid, rupert_iff_rupert_finset]
  exact Icosahedral.RID.CompleteProof.regularRID_nonRupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end Rhombicosidodecahedron
