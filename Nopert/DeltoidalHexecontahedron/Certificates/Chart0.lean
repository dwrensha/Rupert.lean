module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨4,4,0,false⟩,
  ⟨16,16,3,true⟩,
  ⟨16,19,16,true⟩,
  ⟨25,41,25,true⟩,
  ⟨18,17,4,false⟩,
  ⟨25,25,19,true⟩,
  ⟨4,17,4,false⟩,
  ⟨20,36,20,false⟩,
  ⟨19,25,19,true⟩,
  ⟨19,19,16,true⟩,
  ⟨0,3,0,true⟩,
  ⟨17,17,4,false⟩,
  ⟨20,20,17,false⟩,
  ⟨15,16,3,true⟩,
  ⟨3,3,0,true⟩,
  ⟨0,4,0,false⟩,
  ⟨3,16,3,true⟩,
  ⟨18,20,17,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 0 ws
private theorem table_eq : table = tests 0 ws := by rfl

private theorem piece0 : Certified 0 (root 0 0 0) := by
  refine ⟨ws,eval% tree "545a44bb4b5cb5d45d4b4bb1e45eee544bb544bb1e44bee4b1efg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 0 (root 0 0 1) := by
  refine ⟨ws,eval% tree "545a44bb4b5cb5d45d4b2b+hd5d44+fd5i+fi5i4+fi4+ji+ji544bb544bb0f54f4+fiffgg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 0 (root 0 0 2) := by
  refine ⟨ws,eval% tree "545a44bb4b5cb5d45d4b4bb5d44+fi+ji4+ji+ji544bb44bb54fffg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 0 (root 0 1 0) := by
  refine ⟨ws,eval% tree "55k4l5a4l54aa44l4l5m5m144l5l4ll5m145m12n2!k1mm51mm12n2!k4mm2m+hd4lm451mm145m451mm1454mm12n2!k4mm514mmm12n2!k5m4mm4mm154mm4515m4m1emm12n2!k5m14m2nmm511emm11e2n2!k2n2!k5m4mm52ma1455m4m2mm11e2n2!k2n2!k22nn2!k45m5m4mm5m5m14m4mmm25m44mm4mmd51am14524m1nma11e2n2!k45m45m14m2mmm5m15m4m2mmm5m45m15m12n2!kmm15m45m12n2!km5m12n2!kmm521nma11e2n2!k454mm1452mm412n2!km2n2!k2n2!k4m2mm55m4mm12n2!k5m4m4mm45m5m4mm5m5m4m1mm544ll454llo5454l45l1gl15544l4l514l5l1gll1g22nh+fm22n2n!12!+ok+hd44lggg2514+hm2n+hm+hmh+fig55415415422nn2!+ok522nn2!+ok1g42n2!+ok2n2!+ok4gg22n1!!21!+hd+ok515412n2!+ok2n2!+ok2n2!+pk41g2n2!+ok4gg422n!21!+hm+ok422n!2!+ok22n!2!+ok1g4522n!4hhg1g22n!+hm44ggg54212n1!+hm+hm+fi212n1!+hm+hm+hm244hh4h4hhf51142n2!p2n2!p454422n!2!+ok22n!2!+ok22n!2!+ok541g22n!+hm4ggg5415422nn2!+ok2n2!+ok51g2n2!+okg22n!2!+ok512n2!+ok422nn2!+ok22nn2!+ok14gg522nn2!+ok44ggg44ggg4212n1!!4+hm+hm+hd2512n!4+hm+hm12n!4+hm+hm4+hm+hm1g1441g+hmgg4+hm4+hm+hm44gggggo",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 0 (root 0 1 1) := by
  refine ⟨ws,eval% tree "55k4l5a4l0d5d4d4+hdd544ll454llo544+fd5+hdg54+hd4+hm+hmggo",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 0 (root 0 1 2) := by
  refine ⟨ws,eval% tree "0+pk55kk554+ok+okoo",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 0 (root 0 2 0) := by
  refine ⟨ws,eval% tree "55d352ad353aa3153aa3132nee55m3m2ma3515m32nm5m3m2nam22n!2!1!+oq522n!2!k22n!2!k1e533aaa22n!21!!+ok251mm35m12n!m51mm12n1!!3mm5dd5a11e1e35a22n!22!!k1ee235a132n1!!2n1!!3m3mm5a135a12n!2n!5a12n!2!!5m21!md122!+ji+ok+ji5k13ee325a35a135a21n!1!!1e2!2!+ok21!!d52ak11e2!2!+oi21!!2!+ok3+ok+ok25k5k31e21!!3+ok+ok1e21!!+ok+oi1e5d31e31e5k22!+ji+oqee535355135312n32!ee5322n!2!f522n!2!+ok333ggg3gg33ggg1e533151e351e32n2!+ok532n2!+ok51e2n2!+okggg51e351e2r2!+okg2regg522n!2!+ok3gg51322nnee522n!2!+ok33gg3ggg31e5522n!2!+ok33gggg1e535335151e33522nn2!+okg522nn2!+okg3522nn2!+okg522nn2!+okgg122n!2!+ok22n!+gmg522n!2!+okg3522n!2!+okg522n!2!+okgg53353522n!2!+ok51g1g22n!+gmg5122nre122n!2!+ok22n!+gm551g1g22n!+gmggg53512re122n!2!+ok22n!2!+ok522n!gg512re122n!2!+ok22n!2!+ok22n!gg533512re122n!2!+ok22n!2!+ok33ggg512re22n!2!+ok3gg3512re22n!2!+ok3gg512ee22n!2!+ok3ggggg3gg3gg1e351e35353535312ee3522n!2!+ok3gg522n!2!+okg1e3522n!2!+okg522n!2!+okgg51e33522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okggg51e3533522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okgg535322n!2!+ok3522n!2!+ok3gg522n!2!+ok3ggg533522n!2!+ok3gg522n!2!+ok3gg3522n!2!+ok3gg522n!2!+okggggg51e35353533522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okgg533522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okggg53533522n!2!+okg522n!2!+okg351e22n!2!+okg51e22n!2!+okgg51e33522n!2!+okg522n!2!+okg5322n!2!+ok22n!2!+okgggg51e353535322n!2!+ok22n!2!+okg5322n!2!+ok22n!2!+okgg535322n!2!+ok22n!2!+okg533522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okgggg5353533522n!2!+okg522n!2!+okg3522n!2!+okg522n!2!+okgg533522n!2!+okg522n!2!+okg5322n!2!+ok22n!2!+okggg53535322n!2!+ok22n!2!+okg522n!2!+okgg5322n!p22n!pgggggg51e351e353535322n!p22n!pg22n!pg22n!pg22n!og22neegg351e1eege2353312n!+hm12n!+hm12n1!!21!+hm+hm312n!h3gg53512n1!!21!+hm+hd33ggg35312n1!!+gm1532n1!!2n1!!g+gmg5315353532n1!+gm2n1!!g5321nn1!!21nn1!!gg535321nn1!!21nn1!!g5321nn1!!21nn1!!2gggg+gm153535321nn1!!21nn1!!3gg5321nn1!!21nn1!!3ggg535321nn1!!21n+ga1!!3gg21n!1!!gg+gmg3gg122!f+fi+fi33gggg5351e2553335315321n!1!!21n!1e!g+gm1512ne2!!3gg+gmg5311e2!!+gm11e2!!1+gmgg35311e2!!3+gm+gm11e2!2!+ok21!+ga+gmg511e2!2!+ok512!2!+ok+gmg3gg11e2!2!o21!!2!+ok33gg3g3gg3ggfg21e55331e521!!+okg21e1!!+ok21e1!!opooog51e2531e351e2!ooeeff2ofg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 0 (root 0 2 1) := by
  refine ⟨ws,eval% tree "55d5d5d20+fd0+fd5d22!3d+fd+fd+fd55520f20f2!3!fffffg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 0 (root 0 2 2) := by
  refine ⟨ws,eval% tree "55d5d10+fi0+fd35d33+okk+ji3ee+fd553fffg",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 0 (root 0 3 0) := by
  refine ⟨ws,eval% tree "33l3ll53l5al3bb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 0 (root 0 3 1) := by
  refine ⟨ws,eval% tree "33l3ll53l5al3bb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 0 (root 0 3 2) := by
  refine ⟨ws,eval% tree "33l5ll53l5al3bb",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 0 (root 0 4 0) := by
  refine ⟨ws,eval% tree "o",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 0 (root 0 4 1) := by
  refine ⟨ws,eval% tree "o",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 0 (root 0 4 2) := by
  refine ⟨ws,eval% tree "o",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 0 (root 0 5 0) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 0 (root 0 5 1) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 0 (root 0 5 2) := by
  refine ⟨ws,eval% tree "k",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked0 : Complete 0 := by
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
