module
public import Nopert.DeltoidalHexecontahedron.Standard
import Nopert.DeltoidalHexecontahedron.Sound
import Nopert.DeltoidalHexecontahedron.Certificates.All
import Nopert.DeltoidalHexecontahedron.Certificates.Chart0
import Nopert.DeltoidalHexecontahedron.Certificates.Chart1
import Nopert.DeltoidalHexecontahedron.Certificates.Chart2
import Nopert.DeltoidalHexecontahedron.Certificates.Chart3
import Nopert.DeltoidalHexecontahedron.Certificates.Chart4
import Nopert.DeltoidalHexecontahedron.Certificates.Chart5
import Nopert.DeltoidalHexecontahedron.Certificates.Chart6
import Nopert.DeltoidalHexecontahedron.Certificates.Chart7
import Nopert.DeltoidalHexecontahedron.Certificates.Chart8
import Nopert.DeltoidalHexecontahedron.Certificates.Chart9
import Nopert.DeltoidalHexecontahedron.Certificates.Chart10
import Nopert.DeltoidalHexecontahedron.Certificates.Chart11

public section
namespace Icosahedral.DH
open CompleteProof

/-- The deltoidal hexecontahedron has no Rupert passage. -/
theorem deltoidalHexecontahedron_not_rupert : ¬ IsRupertFinset deltoidalHexecontahedron := by
  apply sound
  · intro m hm
    interval_cases m
    · exact Local.checked0
    · exact Local.checked1
    · exact Local.checked2
    · exact Local.checked3
    · exact Local.checked4
    · exact Local.checked5
    · exact Local.checked6
    · exact Local.checked7
    · exact Local.checked8
    · exact Local.checked9
    · exact Local.checked10
    · exact Local.checked11
  · intro f hf
    interval_cases f
    · exact root_0
    · exact root_1
    · exact root_2
    · exact root_3
    · exact root_4
    · exact root_5

end Icosahedral.DH
end
