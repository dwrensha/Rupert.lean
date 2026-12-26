module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨7,61,57,true⟩,
  ⟨25,45,34,false⟩,
  ⟨1,61,57,true⟩,
  ⟨17,44,27,true⟩,
  ⟨3,58,45,false⟩,
  ⟨3,61,58,false⟩,
  ⟨17,57,44,true⟩,
  ⟨19,45,34,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 9 ws
private theorem table_eq : table = tests 9 ws := by rfl

private theorem piece0 : Certified 9 (root 9 0 0) := by
  refine ⟨ws,eval% tree "55a45a44bb2a5a4b1ba5a42a5a5a10c2c44bb5a10c0c2c2c44dd4dacc2a5a0a2a410a5a5a12c44aa4aaca10a5a2a4115a5a4a4aaaa110a5a5a2c44aa4aaaaa552c544cc10c2c50c2c44cc4c4c4ccccccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 9 (root 9 1 0) := by
  refine ⟨ws,eval% tree "55e5ee45fff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 9 (root 9 2 0) := by
  refine ⟨ws,eval% tree "535ee5a33e5e5ee5a32a5a0a2a5a33ea3aa2a5a0a2a33a3aa10a5a2a33aa110a5a5a2a33aa3aaaaa533ef533ff32c533cc3c5ccc2c310c52c533cc3ccccc10c52c3153c3cccc10c52c533cc10c53c3cccccccccff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 9 (root 9 3 0) := by
  refine ⟨ws,eval% tree "5335g5g35he5g5hb5g53gg335gbbb5a3bb35333f1bfbbbb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 9 (root 9 4 0) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 9 (root 9 5 0) := by
  refine ⟨ws,eval% tree "3aa",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked9 : Complete 9 := by
  intro i j
  fin_cases i
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5

end Icosahedral.DH.Local
