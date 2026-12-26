module
public import Nopert.DeltoidalHexecontahedron.Certificates.Local
public meta import Nopert.DeltoidalHexecontahedron.Certificates.Local
namespace Icosahedral.DH.Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def ws : List Contact := [
  ⟨25,34,17,false⟩,
  ⟨16,45,34,false⟩,
  ⟨2,61,58,false⟩,
  ⟨6,61,58,false⟩,
  ⟨20,44,27,true⟩,
  ⟨27,45,34,false⟩,
  ⟨4,61,57,true⟩,
  ⟨3,58,45,false⟩,
  ⟨27,34,17,false⟩,
  ⟨4,57,44,true⟩,
  ⟨16,58,45,false⟩,
  ⟨3,61,58,false⟩,
  ⟨17,44,27,true⟩]

private def table : List (Icosahedral.Contact.Test Icosahedral.Contact.I) := eval% tests 7 ws
private theorem table_eq : table = tests 7 ws := by rfl

private theorem piece0 : Certified 7 (root 7 0 0) := by
  refine ⟨ws,eval% tree "544aa54ab4a4a5cd445ae54aae45de5dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified 7 (root 7 0 1) := by
  refine ⟨ws,eval% tree "544aa54ab4a4a5cf445ae54aae45de5df",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified 7 (root 7 0 2) := by
  refine ⟨ws,eval% tree "544aa54ab4a4a5ad445ae54aae45de5dd",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified 7 (root 7 1 0) := by
  refine ⟨ws,eval% tree "455g4521hgg214hh21!!1!!14h4h1hh55gg21!!1!!5b5b454441hbbbb244iii411h2h!21!!1!+jg11h2!!5b421!!1!+jg5b412!!2b+jb12i!+kb2i5b45b2i411!!1!+jg5b11!!f12i1!!f554214ll21!!1!!5141hh1h2!!521!!1!jjj54124l1hl541h2!!12h!2!!421hljk5422i1!!21!!1!j2i4521!!1!jk54512!!2!+jbk512f!kkk442mjkk2i545121l!1!!42f1!ffk152i1!!kfk4kk2jjj55g45b2i4442i5iiiii4ii5441545412i2i!ffffmff1ffj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified 7 (root 7 1 1) := by
  refine ⟨ws,eval% tree "455b5g0g4205g5g22!0g!40+jg!g2!!5g5g20+jg!+jg5b45b2444bbb4bbg424bb+kgf554504+jg+jg242!00j!!40522!!+jgj2!!54020+kb!+kg2!!502+kb+kb2i!4kk4kk554j4j4j4+jg+jgjjj450+kg45450k22i!2!+jbk2542i+kb+kbk+kgk55242i+kb+kb+kgkkk442ffffjj55g5g45g4fff45fff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified 7 (root 7 1 2) := by
  refine ⟨ws,eval% tree "455g5g0+jg5g410+jg1!!+jg10+jg1!!+jg5554j0+jb150j1!!jjjjj55g5g5g10+jg5g410+jg!ggg550j5410+jg1!4!f+jg0+jgfjjj",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified 7 (root 7 2 0) := by
  refine ⟨ws,eval% tree "553g5bb33f1ff55b3f1ff1ff3f5ff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified 7 (root 7 2 1) := by
  refine ⟨ws,eval% tree "553g5bb3ff3ff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified 7 (root 7 2 2) := by
  refine ⟨ws,eval% tree "553gb305b33+jg+jg3+jgc153gg3fff133cc3cc103cc3fff135030+jg3f1dfdfj35djd130530+jgfdjf03ddff",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified 7 (root 7 3 0) := by
  refine ⟨ws,eval% tree "5531hba331h5h1h2h3h2aha3aa533531h3532h1hhee5ee3eej3ee3ea3jk",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified 7 (root 7 3 1) := by
  refine ⟨ws,eval% tree "55b335b3235a0+kg02!0+jg!!a0+jg5g320+jg!+jg3+jga3aaa3aa553335332530j2!0j!eejeej3ee3ea3aakk",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified 7 (root 7 3 2) := by
  refine ⟨ws,eval% tree "5531gba335g30+jg353aa101h+jgh3+jg+jg35a5aea3aaa3aa5335533jeejj3ee3eak",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified 7 (root 7 4 0) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified 7 (root 7 4 1) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified 7 (root 7 4 2) := by
  refine ⟨ws,eval% tree "j",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified 7 (root 7 5 0) := by
  refine ⟨ws,eval% tree "b",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified 7 (root 7 5 1) := by
  refine ⟨ws,eval% tree "b",?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified 7 (root 7 5 2) := by
  refine ⟨ws,eval% tree "b",?_⟩
  rw [← table_eq]
  decide +kernel

public theorem checked7 : Complete 7 := by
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
