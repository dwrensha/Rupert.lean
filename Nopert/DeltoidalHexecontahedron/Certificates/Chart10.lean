module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨0,61,58,false⟩,
  ⟨27,34,17,false⟩,
  ⟨7,57,44,true⟩,
  ⟨27,45,34,false⟩,
  ⟨0,61,57,true⟩,
  ⟨6,58,45,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 10 ws
private theorem table_eq : table = tests 10 ws := by rfl

private theorem piece0 : Certified 10 (root 10 0 0) := by
  refine ⟨ws,eval% tree "555a450a5a2a15a0a2a44bb5a5a5a44bba05a5a1a0a2a2a44bb5a5a5a5a44bbc44bb55a5a44bba25a5a5a5a44bbc155a44bba44bb4cc44bbc025a0a2a15a5aa55aa44bd4cc155a44bba02a55aa10a5a2a44bb44bdc44bd44bdc44bd44bd4cc505aa544b4bba25a44bda44b4bb44bdc44bd44ddc144b4bb255aa44bd4cc5055a5aa2a15a0a2a51a44bbc44bb4cc44bbc525a5aa155a5a44bba05a5a5a5aa25a5a5a5aa44bb44bbc055a5a5a44bba25aa44bb4cc525a5a5a44bba44bb4cc44bb4cc215a0a2a44bb4cc44bdc1052a44bb44bbc251a44bbc44bb4cc44bb4cc44bb44bdc44bd4cc44bd44ddc44b4bb44d4bd44dcc55a0a1a44ccc4444cccc4cc45544dd44dd4dc44dd4dc544ddce4544cccc5cce",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 10 (root 10 1 0) := by
  refine ⟨ws,eval% tree "5a5454af544bb4bf0244bb44bbf1e44bbf44bb44bbf45fff550e52415555eeeee05ee544bb4ff5544bbeee4ffeeee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 10 (root 10 2 0) := by
  refine ⟨ws,eval% tree "535f3ff55a3f3a51acc35f3fc53ccc3533ff53fce553fcee533cccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 10 (root 10 3 0) := by
  refine ⟨ws,eval% tree "53b5bd35bdd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 10 (root 10 4 0) := by
  refine ⟨ws,eval% tree "e",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 10 (root 10 5 0) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked10 : Complete 10 := by
  intro i j
  fin_cases i
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5

end Icosahedral.DH.Local
