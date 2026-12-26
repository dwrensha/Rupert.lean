module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨4,61,57,true⟩,
  ⟨20,44,27,true⟩,
  ⟨4,57,44,true⟩,
  ⟨2,61,58,false⟩,
  ⟨6,61,58,false⟩,
  ⟨25,34,17,false⟩,
  ⟨16,58,45,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 11 ws
private theorem table_eq : table = tests 11 ws := by rfl

private theorem piece0 : Certified 11 (root 11 0 0) := by
  refine ⟨ws,eval% tree "545a45a54a4a4aa441bccc5a52a45ac4ccc54aa52a44a5a5ac54aa10c45ac4ccc444ccc4cc54544cccc4cc4cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 11 (root 11 1 0) := by
  refine ⟨ws,eval% tree "55dd555deee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 11 (root 11 2 0) := by
  refine ⟨ws,eval% tree "535a33dd3d5a3dd53aa353aa353a5ac3cc535accc52a33a5a3aa5a153accc33ccc3553eeee5351ccccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 11 (root 11 3 0) := by
  refine ⟨ws,eval% tree "53f5f3f5f1f23f0f3f5f1fcf353ff3e5eg531f53f3f2ff35f2gb53bbb551f35fb3bb33bbb53bbb3532gggg53bbb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 11 (root 11 4 0) := by
  refine ⟨ws,eval% tree "3e3ec",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 11 (root 11 5 0) := by
  refine ⟨ws,eval% tree "3aa",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked11 : Complete 11 := by
  intro i j
  fin_cases i
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5

end Icosahedral.DH.Local
