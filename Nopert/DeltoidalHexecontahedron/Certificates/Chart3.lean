module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨17,17,4,false⟩,
  ⟨0,4,0,false⟩,
  ⟨3,3,0,true⟩,
  ⟨4,17,4,false⟩,
  ⟨27,27,16,true⟩,
  ⟨4,4,0,false⟩,
  ⟨16,27,16,true⟩,
  ⟨25,41,25,true⟩,
  ⟨6,3,0,true⟩,
  ⟨20,36,20,false⟩,
  ⟨16,16,3,true⟩,
  ⟨20,20,17,false⟩,
  ⟨3,16,3,true⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 3 ws
private theorem table_eq : table = tests 3 ws := by rfl

private theorem piece0 : Certified 3 (root 3 0 0) := by
  refine ⟨ws,eval% tree "545aa5aa454bcb4cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 3 (root 3 0 1) := by
  refine ⟨ws,eval% tree "544aa5aa544bccd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 3 (root 3 0 2) := by
  refine ⟨ws,eval% tree "545aa5aa44e5cc4cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 3 (root 3 1 0) := by
  refine ⟨ws,eval% tree "545f445gehh4hh4544e5ei54jjk4dk544jjh4jj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 3 (root 3 1 1) := by
  refine ⟨ws,eval% tree "545f445gehh4hh4544e5ek54jjk4dk544jjh4jj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 3 (root 3 1 2) := by
  refine ⟨ws,eval% tree "55f4445gehh4hh4544e5ek54jlkd544jjh4jj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 3 (root 3 2 0) := by
  refine ⟨ws,eval% tree "53mm353hc3cc3cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 3 (root 3 2 1) := by
  refine ⟨ws,eval% tree "53mm353hc3cc3cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 3 (root 3 2 2) := by
  refine ⟨ws,eval% tree "53mm353hc3cc3cc",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 3 (root 3 3 0) := by
  refine ⟨ws,eval% tree "555fg3eee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 3 (root 3 3 1) := by
  refine ⟨ws,eval% tree "55g3eee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 3 (root 3 3 2) := by
  refine ⟨ws,eval% tree "55g3eee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 3 (root 3 4 0) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 3 (root 3 4 1) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 3 (root 3 4 2) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 3 (root 3 5 0) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 3 (root 3 5 1) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 3 (root 3 5 2) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked3 : Complete 3 := by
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
