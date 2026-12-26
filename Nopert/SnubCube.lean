module

public import Nopert.Basic
public import Nopert.SnubCube.Geometry
import Nopert.SnubCube.Reduction
import Nopert.SnubCube.TreeSound
import Nopert.SnubCube.Certificates.All

namespace SnubCube

@[expose] public noncomputable def solid : Set ℝ³ := convexHull ℝ (vertices : Set ℝ³)

/-- The snub cube has no Rupert passage, even allowing a planar translation. -/
public theorem not_rupert : ¬ IsRupert solid := by
  rw [solid, rupert_iff_rupert_finset]
  intro h
  obtain ⟨_,_,_,_,_,hq,hqp,hp,hx,hy,hz,pass⟩ := reduction h
  refine FD.no_passage ?_ hq hqp hp hx hy hz pass
  intro f hf
  interval_cases f
  · exact FD.root_0
  · exact FD.root_1
  · exact FD.root_2
  · exact FD.root_3
  · exact FD.root_4
  · exact FD.root_5

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end SnubCube
