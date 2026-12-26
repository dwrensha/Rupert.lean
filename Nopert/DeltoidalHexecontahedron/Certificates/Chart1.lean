module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨4,4,0,false⟩,
  ⟨20,20,18,false⟩,
  ⟨16,19,16,true⟩,
  ⟨16,16,3,true⟩,
  ⟨18,18,4,false⟩,
  ⟨4,18,4,false⟩,
  ⟨18,20,18,false⟩,
  ⟨25,25,19,true⟩,
  ⟨3,16,3,true⟩,
  ⟨17,18,4,false⟩,
  ⟨17,20,18,false⟩,
  ⟨0,3,0,true⟩,
  ⟨19,25,19,true⟩,
  ⟨25,41,25,true⟩,
  ⟨19,19,16,true⟩,
  ⟨15,16,3,true⟩,
  ⟨15,19,16,true⟩,
  ⟨0,4,0,false⟩,
  ⟨3,3,0,true⟩,
  ⟨20,36,20,false⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 1 ws
private theorem table_eq : table = tests 1 ws := by rfl

private theorem piece0 : Certified 1 (root 1 0 0) := by
  refine ⟨ws,eval% tree "5454ab4c4de4ee454ddf5gh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 1 (root 1 0 1) := by
  refine ⟨ws,eval% tree "5454ab4c4de4ee454ddf5gh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 1 (root 1 0 2) := by
  refine ⟨ws,eval% tree "5454ac4c4de4ee454ddf5gh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 1 (root 1 1 0) := by
  refine ⟨ws,eval% tree "55a45i4j4k5i2j4k2j14k5l11!mll5a45n42k15b5n42k11!2!ll45n412j1!!+om152nb21p!1!!4+omm5b41542nbb421p!1!!21p!1!!21!ll45b22j11p!1!l4+fb+fb5b22j45b11p!1!l5b45b11p!1!l5b21!1!l+fb+fbl45b412j5b5b4425b451bn42j5b21!1!l+fb21jk5b21!1!l+fb5b4521jkb21jk21!1!l+fb55b22j1jkb22j1jk21!1!l+fb+fb25b45b455b22jbb22j1!1!l21!1!l+fb55b22jbb22j2j1!!21!1!l+fb5b455b5b22jbb22j2j1!!5b21!1!l+fb55b41bbb22j2j1!!5b21!1!l+fb+fb5b4245b454bb22j2j1!!5b21!1!l+fb54bb22j1!1!l5b41+fb+fb+fb5b451bb22j1q1!l4+fb+fb5b22j1q1!l+fb+fb25b445b22j1q1!l+fb5b22j1q1!l+fb45b21q1!l+fb5b21q1!l+fb+fbm5b5b415b42j25b421q1!l+fb21q1!l+fb+fb21pk25b45b21p1!l+fb5b21p1!l+fb+fb+om15b445b21pk25b21p1!l+fb+fb5b22j2j1p1!k25b21p1!l+fb+fb5b445b22j2j2j1p!25b21p1!l+fb+fb5b22j2j2j1p!25b21p1!l+fb+fb5b422j2j1p1!!25b21p1!l+fb+fb45b22j2j2j1p!25b21p1!l+fb+fb5b22j2j2j1p!25b21p1!l+fb+fbm5b45b45b145b45b5b45b422j2j1p1!!25b21p+fb+fb+fb45b22j2j2j1p!22+fb+fb+fb5b22j2j2j1p!2+fb+fb5b45b445b22j2j2j1p!2+fb+fb5b22j2j2j1p!+fb5b422j2j2j1p!+fb22j2j1p1!!+fb45b5b422j1p1!!+fb21p2j1!!+fb5b21p2j1!!2+fb+fb5b45b45b45b21p2j1!!2+fb+fb5b21p2j1!!2+fb+fb5b21p2j1!!2+fb+fb5b45b21p2j1!!2+fb+fb25b1p2j1!!2+fb+fb5b45b45b21p2j1!!24+fb+fb+fb54bb21p2j1!!22+fb+fb+fb5b21p2j1!!224+fb+fb+fb+fb2nl5b45b121p2j1!!221p1!l+fb+fb2nl54bb22j11p1!!+om22121p!+fbl+fb+fb5b454bb22j415b1p1!!+om11p1!!m121q1!+rl2+fb+fal54b4bb22j45b411p1p!m11p1p!4m4m4mm5b454bb411p1p!22kll11p1p!22kll54b4bb11p1p!2211!llll121p1!+rl4+fa+fal5a4452ba454bb245b42j5b455b5b2b2b2+fb+fb11p1p!2211!llll55b2b11p!l11p1p!221!l+rll5b211pkk455b2b24bb+fb11p1p!221!l+rll52b11p!l11p1p!221!l+rll5b454bb22j5b2j2j41jk5b42j41j1kl5b11p!1!l2j45b11p!1!l5b11pq1!l4545b2b22+fb+fb+fb5b2b22+fb+fb+fb2411p!21!l+rl11p!21!l+rl211p!l+fb254bb11p!21!l+rl11p!l54b4bb22j5b2j42j45b45b11pq1!l5b11pq1!l5b454bb11pq1!l54bb11pq1!l45b2j454bb11pq1!l54b4bb11pp1!l5b411pq1!l11pq1!l11p1p!221!l+rll121p1!+rl4+fa+fal512b21paaa245b425b2j45b2j45b411pp1!l11pp1!l5b11pp1!l5b2j454bb11pp1!l54bb11pp1!l511p1p!a11p1p!221!l+rll25b2j45b454b4bb11pp11!+sil55b2b2b44bb4b4bb11pp11!+sil5b455b2b2b411ppb11ppb11pp1!l55b2b45b2b411ppb11ppb2b11pp1!l11pp1!l11p1p!221!l+rll54bb422j5b45b411pp1!l11pp1!l54bb411pp1!l11pp1!l11p1p!211!lll25b42j54b4bb11pp1!l21pk55b2b44bb4b4bb11pp1!l11p1p!211!lll121p1!+rl4+fa+fal451ba254bb455b2b11p1p!a245b421p1!l55b2b45b2b44bb11ppb5b2b411ppb11ppb11pp1!l21p1!l55b2b445b2b11pp1!l5b2b11pp1!l45b2b11pp1!l5b2b11pp1!l11pp1!l54bb421p1!l545b2b411pp1!l11pp1!l5b2b11pp1!l11pp1!l21p1!l11pp1!l11p1p!11!ll52b11p1paa2454b4bb421p1!l11pp1!l21p1!l11pp1!l55b2b44bb5b2b1qa11pp11!!l11p1p!4+fa+fa211p1!+rll+fa25b45b254bb452b1q1!l11pp11!!l542b1p1!l2b1p1!l11pp11!!l11p1p!4+fa+fa45g425b1p11!!l11p1p!+fa21pggg121p1!+ra+fal44gge54542jk2j4k514k2j54k11!2j+sl+sls+slss545452k15452k11!2!+sl+slh45112!!2!!4+hm4+hm+hmh1454512p!2!!1th521p!1t!4ttt5421p!f21p!ff21!+sl+slh+slh54142k554211p!1!+slf2411p!1!+sl54211pp1!+slf21q1!+slfffff54542k221q1!+slff42k221p1!+slff521pk221p1!+slfftt545421pk221p1!+slff4521p2j1!k221p1!+slfft522j2j1p1!k221p1!+slfftt545422j2j1p1!!221p1!+slff4522j2j1p1!!221p1!+slfft522j2j1p1!!221p1!+slfftt544522j2j1p1!!221p1!+slfft522j2j1p1!!221p1!+slfft5422j2j1p1!!221pfff4522j2j1p1!!211pffft522j2j1p1!!22ffftttttt4+hm4+hm+hm4545415454544522j2j1p1!!14ttft522j2j1p1!!2fft544522j2j1p1!!1tft522j2j1p1!!2fft4522j2j1p1!!2fft522j2j1p1!!1ffttt5454522j2j1p1!!1fft22j1p1!!ft521p2j1!!fttt521p2j1!!24ffftt+hm1521p2j1!!42ffft+hmt522j11p1!!+hm451f+slfftt522j5411p1!!4+hm+hm511p1!!11!+sl+sl4fff144fff+slfff5454525411p412pp2!!1p2!!142k1!+sl412!!+hm12!!+hm+sl211p1pp11!!+sl5425444ffffff4fff242jf4fff44ffff524525421p1!+sl5421q1!+slf521p1!+slfff21p1!+sl5441fffff441ffff41ffff54254251p1!+slff21p1!+slfff241p11!!+slgff4ffff45454ggfgfgffs",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 1 (root 1 1 1) := by
  refine ⟨ws,eval% tree "0+rl55ll55+rlss",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 1 (root 1 1 2) := by
  refine ⟨ws,eval% tree "55l5l5l10l10l1!4l+rlll55510+rl10+rl1!4+rl+rl+rl+rlrrs",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 1 (root 1 2 0) := by
  refine ⟨ws,eval% tree "355l3ge535gfes5e3ge",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 1 (root 1 2 1) := by
  refine ⟨ws,eval% tree "535l3gee55hhh",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 1 (root 1 2 2) := by
  refine ⟨ws,eval% tree "355l3ge533gges5e3ge",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 1 (root 1 3 0) := by
  refine ⟨ws,eval% tree "355l3jc531jk3ddr55a3cd3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 1 (root 1 3 1) := by
  refine ⟨ws,eval% tree "355l33llc535cs3ddr55a3cd3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 1 (root 1 3 2) := by
  refine ⟨ws,eval% tree "355l35lcc535cs3ddr55a3cd3dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 1 (root 1 4 0) := by
  refine ⟨ws,eval% tree "s",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 1 (root 1 4 1) := by
  refine ⟨ws,eval% tree "s",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 1 (root 1 4 2) := by
  refine ⟨ws,eval% tree "s",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 1 (root 1 5 0) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 1 (root 1 5 1) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 1 (root 1 5 2) := by
  refine ⟨ws,eval% tree "a",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked1 : Complete 1 := by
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
