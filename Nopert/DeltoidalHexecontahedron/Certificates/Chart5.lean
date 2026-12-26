module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨4,61,57,true⟩,
  ⟨3,58,45,false⟩,
  ⟨25,36,20,false⟩,
  ⟨2,59,55,false⟩,
  ⟨16,45,34,false⟩,
  ⟨4,57,44,true⟩,
  ⟨6,59,55,false⟩,
  ⟨6,58,55,true⟩,
  ⟨27,45,34,false⟩,
  ⟨16,58,45,false⟩,
  ⟨3,58,55,true⟩,
  ⟨27,36,20,false⟩,
  ⟨3,59,55,false⟩,
  ⟨27,36,34,true⟩,
  ⟨0,59,55,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 5 ws
private theorem table_eq : table = tests 5 ws := by rfl

private theorem piece0 : Certified 5 (root 5 0 0) := by
  refine ⟨ws,eval% tree "55a451aa4144b4b5b2cb2c512caa412cc2c!1d2!!4b2b5a12!!a5e411d42c2!!d244b5b4bb5e21c!1!!5a12!!2!+fa1g5e45e212c!2!!41h2!+fe1h2!+fe1d5e5e41g2!+fe22!!h45e11hd45e1d45e22!!h1hd5d4gh11dd5a41hhi54454412c1!!b21bb11!!5bf5211c2cc4bb112!!2!!12!!2!+fa451j2bfjj44kjj5451441h5gjgg4212c!2!!512!!2!fj5221c!1!!4512!!2!+fej54521!!1h+fej51h2!+fejjjj51h54541g22!!2!+fe1g522!!2!+fejj551h22!!fjjjjj541h4541h4gggfg1hgff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 5 (root 5 0 1) := by
  refine ⟨ws,eval% tree "55a5a0+fa5a44a25a0+fa2!!+fa425a0+fa2!0+fa!+fa0+fa40hhi550f54424bb+fa250f2!!ff4250f2!fffffff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 5 (root 5 0 2) := by
  refine ⟨ws,eval% tree "55a5a4145a0+fa41!0a!11!1!!04+fa+fa!5e0+fa45e05e1h+fa1h!5e01h+feh5a0+fa5a10+fa4!10+fa!+fa+fa105a4+fa+fa41h45e00+fehhh0hh5a0+fa10+fa440+fahhh+fa550f41441!00f!!511!1!!0f!f545451h0+fe!j40+jehjj01hfhf54510f!ffff144hhhfff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 5 (root 5 1 0) := by
  refine ⟨ws,eval% tree "545e42bkl4ll44mm54m4in4ji",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 5 (root 5 1 1) := by
  refine ⟨ws,eval% tree "545e4kl4ll44mm54m4nn4ji",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 5 (root 5 1 2) := by
  refine ⟨ws,eval% tree "545e4kl4ll44km54m4in4ji",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 5 (root 5 2 0) := by
  refine ⟨ws,eval% tree "533l5ll5a3i3ii33ii5ii",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 5 (root 5 2 1) := by
  refine ⟨ws,eval% tree "533l5ll5a3i3ii33ii5ii",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 5 (root 5 2 2) := by
  refine ⟨ws,eval% tree "533l5ll5a3i3ii33ii5ii",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 5 (root 5 3 0) := by
  refine ⟨ws,eval% tree "533bb5e3bb33mm53k32bk51bbkf",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 5 (root 5 3 1) := by
  refine ⟨ws,eval% tree "55e2b5e3k03eab33mm53k50kbff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 5 (root 5 3 2) := by
  refine ⟨ws,eval% tree "55e5e3k0e31ob3o15o3o3o1!0abb33km53k3k53k513k10+fe!kkkff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 5 (root 5 4 0) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 5 (root 5 4 1) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 5 (root 5 4 2) := by
  refine ⟨ws,eval% tree "f",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 5 (root 5 5 0) := by
  refine ⟨ws,eval% tree "e",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 5 (root 5 5 1) := by
  refine ⟨ws,eval% tree "e",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 5 (root 5 5 2) := by
  refine ⟨ws,eval% tree "e",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked5 : Complete 5 := by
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
