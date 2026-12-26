module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨27,44,27,true⟩,
  ⟨17,17,4,false⟩,
  ⟨3,16,3,true⟩,
  ⟨27,27,16,true⟩,
  ⟨3,3,0,true⟩,
  ⟨4,4,0,false⟩,
  ⟨16,27,16,true⟩,
  ⟨25,44,27,true⟩,
  ⟨2,3,0,true⟩,
  ⟨16,16,3,true⟩,
  ⟨20,34,17,false⟩,
  ⟨6,3,0,true⟩,
  ⟨4,17,4,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 4 ws
private theorem table_eq : table = tests 4 ws := by rfl

private theorem piece0 : Certified 4 (root 4 0 0) := by
  refine ⟨ws,eval% tree "544aa5b4ac44d5ee4ee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 4 (root 4 0 1) := by
  refine ⟨ws,eval% tree "544aa5b4ac44d5ee4ee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 4 (root 4 0 2) := by
  refine ⟨ws,eval% tree "544aa5b4ac44d5ee4ee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 4 (root 4 1 0) := by
  refine ⟨ws,eval% tree "455f4544dgg4d4d5gd5g5g444d5gd2h5g1544dgg44d4d54d12i!2g!d5412i!2g!12i!g12i!2!!5g44d5g4d12!d2+jgf5g412!!2+jgf12h!+jg2h5g45g42h11!!1!f2h5g11!!1!f2h5g2h1!f544dd5544d22kk544d54d51d1djdd154454d54d1d2!ddd12i!2!!21l!1!!12l!j54512!!2!+jfj512!!jjjj2h545121l!1!!452h1!+jfj2k1!+jfj552k42h1!+jf511!!+jfjjjj4jjjm55f45g2h445g42hhhhh4cc545452k2k42k1!+mf2kkj2k42kkk2km22kk542kkcmm",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 4 (root 4 1 1) := by
  refine ⟨ws,eval% tree "455f5f0f44d5fd5f45g244dg4g+jgf25g2h0fhf554d44d550+jf5242+jg+jg+jg+jfjjj50+jf54524+jg+jg+jfj202k+jfh+jfjjmm55f5f45f20f02hfhfc550544+mf+mfcm2420kk0540+mfkhm4kk04kch0+mf452240+mfkk+mf+mfm44ccc5mmm",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 4 (root 4 1 2) := by
  refine ⟨ws,eval% tree "455f5f0f5f44dd10+mf1!!f5554m0+jf150+mf1!!m+mfmmm55f5f5f410f5f10f!ffc550+mf5410+mf1!0+mf!+mf4ccmmm",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 4 (root 4 2 0) := by
  refine ⟨ws,eval% tree "53cc533cc3ee33mee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 4 (root 4 2 1) := by
  refine ⟨ws,eval% tree "53cc533cc3ee33mee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 4 (root 4 2 2) := by
  refine ⟨ws,eval% tree "53cc533cc3ee33mee",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 4 (root 4 3 0) := by
  refine ⟨ws,eval% tree "5531fga3ddd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 4 (root 4 3 1) := by
  refine ⟨ws,eval% tree "55g3ddd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 4 (root 4 3 2) := by
  refine ⟨ws,eval% tree "5531fga3ddd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 4 (root 4 4 0) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 4 (root 4 4 1) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 4 (root 4 4 2) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 4 (root 4 5 0) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 4 (root 4 5 1) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 4 (root 4 5 2) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked4 : Complete 4 := by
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
