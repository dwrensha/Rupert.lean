module
public import Nopert.Rhombicosidodecahedron.Standard
public import Nopert.Rhombicosidodecahedron.Contact.Bridge
public import Nopert.Rhombicosidodecahedron.Certificates.ContactAll
public import Nopert.Rhombicosidodecahedron.Separation.Sound
public import Nopert.Rhombicosidodecahedron.Certificates.All

public section
namespace Icosahedral.RID.CompleteProof

theorem table_nonRupert : ¬ IsRupertFinset vertices := by
  apply Sep.nonRupert (RID.patch_sound RID.diagonal_checked RID.lower_checked RID.upper_checked)
  · intro f hf
    interval_cases f
    · exact root_0
    · exact root_1
    · exact root_2
    · exact root_3
    · exact root_4
    · exact root_5
  · intro f hf j hj
    interval_cases f <;> interval_cases j
    · exact root_6
    · exact root_7
    · exact root_8
    · exact root_9
    · exact root_10
    · exact root_11
    · exact root_12
    · exact root_13
    · exact root_14
    · exact root_15
    · exact root_16
    · exact root_17
    · exact root_18
    · exact root_19
    · exact root_20
    · exact root_21
    · exact root_22
    · exact root_23
    · exact root_24
    · exact root_25

/-- The standard rhombicosidodecahedron has no Rupert passage. -/
theorem regularRID_nonRupert : ¬ IsRupertFinset RID.regularRID :=
  RID.standard_of_table table_nonRupert

end Icosahedral.RID.CompleteProof
end
