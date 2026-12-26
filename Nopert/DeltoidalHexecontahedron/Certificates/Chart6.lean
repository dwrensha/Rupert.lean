module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨16,45,34,false⟩,
  ⟨2,61,58,false⟩,
  ⟨25,36,20,false⟩,
  ⟨6,61,58,false⟩,
  ⟨20,41,25,true⟩,
  ⟨16,58,45,false⟩,
  ⟨4,61,57,true⟩,
  ⟨4,57,44,true⟩,
  ⟨20,44,41,true⟩,
  ⟨27,36,20,false⟩,
  ⟨17,57,44,true⟩,
  ⟨3,61,58,false⟩,
  ⟨0,61,57,true⟩,
  ⟨17,41,25,true⟩,
  ⟨27,45,34,false⟩,
  ⟨17,44,41,true⟩,
  ⟨3,58,45,false⟩,
  ⟨0,61,58,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 6 ws
private theorem table_eq : table = tests 6 ws := by rfl

private theorem piece0 : Certified 6 (root 6 0 0) := by
  refine ⟨ws,eval% tree "555a4a4ab441c4c1cc5a4bb44bbd454451c1ceddd4fd4dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 6 (root 6 0 1) := by
  refine ⟨ws,eval% tree "555ag4452ga05a444aaad042!5a44+fa+fad5ad2!44!0c!5ad5a4bb44bbd544454545204od!0f020f!f!ddddddd4ddh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 6 (root 6 0 2) := by
  refine ⟨ws,eval% tree "554a4ab4411004+faocc54aa044+fa+fa+fa04ccc5a04oo405a445a+fa+fad1c04c1ccc5ad5a4bb44bbd4544544010f1cff1i010fc0f1ef1c01cecddddd4fd4dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 6 (root 6 1 0) := by
  refine ⟨ws,eval% tree "545a45j142kkjkj4jj45454l2lll54jjf2lh545jno4nn",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 6 (root 6 1 1) := by
  refine ⟨ws,eval% tree "545a4kj4jj4520km454kk4kf54jjf20fmh545jno4nn",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 6 (root 6 1 2) := by
  refine ⟨ws,eval% tree "55g445a45a4410a!pjjjjj454514054450f10f!fffof!5jn4po4nf54jjfh545jno4nn",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 6 (root 6 2 0) := by
  refine ⟨ws,eval% tree "533jj53bb3bd3o3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 6 (root 6 2 1) := by
  refine ⟨ws,eval% tree "533jj53bb3bd3o3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 6 (root 6 2 2) := by
  refine ⟨ws,eval% tree "533jj53bb3bd3o3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 6 (root 6 3 0) := by
  refine ⟨ws,eval% tree "555aa3521qaa32l12!!3k2k!23lq12q1!!5a32l1!!5g32l1!!5g32l1!!1c2!!35g1c53gg35g2q31c2!!1c2!!1c32!!c1c31ccc35352l3lll52l32l3l1!!5511ce32l1!!2l1!!hhhf53513ec532l531e2!!1c2!!h1c2!2!!3hhh51c32!1c!1c!1eff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 6 (root 6 3 1) := by
  refine ⟨ws,eval% tree "55a5a0323a0a23aaaa230a23aaa0a23aaaa35a205a3a2k3aa3k3k3kk30a23a0aa3a0a2!!5a0a2032aa2!!32!!!30a2!!0a!35a025a023a2!!a32k2!!!a22!!5a32!0a!2!0a!23!!5a0+fa32!!!533532k3k3k2kk2k0k53k3k3kk2kf2pf5352k0f200kkk0k03kk2!!h20km50f50k32!0k!2!0k!hfh53055off53532k0o2!0f!20k!0o2!!h200522!!of!!50f2!0f!f2hf0553ooff23!!55203ff!0f3!!fff3ff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 6 (root 6 3 2) := by
  refine ⟨ws,eval% tree "55a35a05a3+fa+fa133!!5g0131!!c5a0+fa3!1!!1!!5a5a03aa31!3!!13!!30a!0a!55aa1303+fa+fa1c50ac301c5a3+fa0+facc00+facc05a+fa03ccc0a35a0+fa131!!31!!c5a0+fa3!1!!103+fa+fa3cc5a0+fa0+fa31!!c55330510f130f!0f13!fffff31!05kf!1!53k0o!f010f130f1e3ff0f1c3feff1505131!!e5530f!0f1!!fff1!!h550f13!!0o3!!55555fffffff50130f130fcff0f1fff131i0530f1c3!c0fcf30e!c01c3fcc50313fff13fff350131!!1c3!!f31!!1c1!!f310cc0f1!!1c0fcffff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 6 (root 6 4 0) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 6 (root 6 4 1) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 6 (root 6 4 2) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 6 (root 6 5 0) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 6 (root 6 5 1) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 6 (root 6 5 2) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked6 : Complete 6 := by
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
