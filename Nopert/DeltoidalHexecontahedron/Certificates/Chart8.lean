module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨4,61,57,true⟩,
  ⟨4,57,44,true⟩,
  ⟨25,34,17,false⟩,
  ⟨20,44,27,true⟩,
  ⟨2,61,58,false⟩,
  ⟨6,61,58,false⟩,
  ⟨16,45,34,false⟩,
  ⟨16,58,45,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 8 ws
private theorem table_eq : table = tests 8 ws := by rfl

private theorem piece0 : Certified 8 (root 8 0 0) := by
  refine ⟨ws,eval% tree "545a25a45a44bbb5ab45a544a1ca14c5a2bd5ab454d1cbb41dbb54a4a4a5a5aa15452a44d4cd5a4bb44ddb512b450a2b12a44ab1bbbb4bbbb4bb454bbbb25a5a4bb54a4aa54124aa45a5a45a44bbb54a4abb5a52a44aa10a5a12a45ab44bbbbb1445bbb4bbb5a44bbb52a44a4a5aa12a04a4aa415a5a12a44a5a4bb0a154aa4bbbba5a154a10a5a4a5a4bbb1450b2b112a45ab4bbbbb541bbbbbbb14124bb542a54a5a4bb4bb50b12b454aab44bbbbb4bb4bb512b0b12b4541bbbb4bbbbbb415444bbbbbb44bbb54544bbbb4bbb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 8 (root 8 1 0) := by
  refine ⟨ws,eval% tree "25e44fff15ef55a2e1e2e1e2e1e2e1e2e2e44c4cc5a44a4gg5a4gg2f1f2f1e2e1e2e1e2e2e4444c5cc5c54cch544cc4c4cc44hh5hh44554c4cc445chh4hhh5545gg5gg4hhh45545gg5gg4hhh5545gg5gghh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 8 (root 8 2 0) := by
  refine ⟨ws,eval% tree "535a32e1e2e5g1e5gg5a13ee2e1e2e1e2e5g3g3gb25a35a53abb5ab53a3aa353a2a5a3a12a5a5a133aa53abbba1353e53a2b15a5abb32bfb2bf53512b53a5ab3bbbb533bbbbb3553ab3bbb3bb51323aa53aa52a33aa33a3a3a5a5bb5a53abb3152a33aa35abb3bbb33bbb52a33a3a5a5aa2a5a103aa35a12a53a3aa0b1353abb3bbbb53a10a5a3a5a3bbb10b12b3553abbb35bbbbbb3512b30b12b50a2a2a33aa5ab3bbb5533abbbbbb5533bbbbb35a3bb53abb5333bbbbb323ff1f2f1f2f1f52f1f2f1f2f2f3533gghh3hhh5353bbbbb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 8 (root 8 3 0) := by
  refine ⟨ws,eval% tree "53c5c3cc31c5c2f3c52ccd515cd53c53cdd353cdd3dd532hdd2hd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 8 (root 8 4 0) := by
  refine ⟨ws,eval% tree "32f1f2f1f2f1f2f1f2f1f2f2f4443dd3dd3hb43bbb4bb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 8 (root 8 5 0) := by
  refine ⟨ws,eval% tree "3aa",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked8 : Complete 8 := by
  intro i j
  fin_cases i
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5

end Icosahedral.DH.Local
