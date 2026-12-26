module
public import Nopert.SnubCube.Certificates.Blocks

namespace SnubCube.Contact
set_option maxHeartbeats 0

public theorem checked0 : block0.verify = true := by decide +kernel
public theorem checked1 : block1.verify = true := by decide +kernel
public theorem checked2 : block2.verify = true := by decide +kernel
public theorem checked3 : block3.verify = true := by decide +kernel
public theorem checked4 : block4.verify = true := by decide +kernel
public theorem checked5 : block5.verify = true := by decide +kernel
public theorem checked6 : block6.verify = true := by decide +kernel
public theorem checked7 : block7.verify = true := by decide +kernel
public theorem checked8 : block8.verify = true := by decide +kernel
public theorem checked9 : block9.verify = true := by decide +kernel

end SnubCube.Contact
