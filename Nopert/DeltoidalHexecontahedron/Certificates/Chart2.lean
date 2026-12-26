module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨17,17,4,false⟩,
  ⟨3,16,3,true⟩,
  ⟨0,4,0,false⟩,
  ⟨16,27,16,true⟩,
  ⟨6,6,2,true⟩,
  ⟨2,6,2,true⟩,
  ⟨25,41,25,true⟩,
  ⟨25,27,25,false⟩,
  ⟨6,6,3,false⟩,
  ⟨3,6,3,false⟩,
  ⟨4,4,0,false⟩,
  ⟨27,27,16,true⟩,
  ⟨16,16,3,true⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 2 ws
private theorem table_eq : table = tests 2 ws := by rfl

private theorem piece0 : Certified 2 (root 2 0 0) := by
  refine ⟨ws,eval% tree "54a4ab54ccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 2 (root 2 0 1) := by
  refine ⟨ws,eval% tree "54a4ab44ccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 2 (root 2 0 2) := by
  refine ⟨ws,eval% tree "54a4ab44ccc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 2 (root 2 1 0) := by
  refine ⟨ws,eval% tree "455d4e4ff4ee545fg5bg45ee54eh5ee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 2 (root 2 1 1) := by
  refine ⟨ws,eval% tree "455d4e4ff4ee545fg5bg45ee54ehh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 2 (root 2 1 2) := by
  refine ⟨ws,eval% tree "455d4fi4ee545fg5bg45ee54eh4eh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 2 (root 2 2 0) := by
  refine ⟨ws,eval% tree "53bb353bj51jjj3jj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 2 (root 2 2 1) := by
  refine ⟨ws,eval% tree "53bb353bj3hj3jc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 2 (root 2 2 2) := by
  refine ⟨ws,eval% tree "53bb353bj3jj3jj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 2 (root 2 3 0) := by
  refine ⟨ws,eval% tree "553dk3ll3ll",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 2 (root 2 3 1) := by
  refine ⟨ws,eval% tree "55d3ll3ll",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 2 (root 2 3 2) := by
  refine ⟨ws,eval% tree "55d3ll3ll",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 2 (root 2 4 0) := by
  refine ⟨ws,eval% tree "m",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 2 (root 2 4 1) := by
  refine ⟨ws,eval% tree "m",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 2 (root 2 4 2) := by
  refine ⟨ws,eval% tree "m",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 2 (root 2 5 0) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 2 (root 2 5 1) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 2 (root 2 5 2) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked2 : Complete 2 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5
  · exact piece6
  · exact piece7
  · exact piece8
  · exact piece9
  · exact piece10
  · exact piece11
  · exact piece12
  · exact piece13
  · exact piece14
  · exact piece15
  · exact piece16
  · exact piece17

end Icosahedral.DH.Local
