module
public import Nopert.SnubCube.Certificates.Blocks

namespace SnubCube.Contact
set_option maxHeartbeats 0

public theorem checked10 : block10.verify = true := by decide +kernel
public theorem checked11 : block11.verify = true := by decide +kernel
public theorem checked12 : block12.verify = true := by decide +kernel
public theorem checked13 : block13.verify = true := by decide +kernel
public theorem checked14 : block14.verify = true := by decide +kernel
public theorem checked15 : block15.verify = true := by decide +kernel
public theorem checked16 : block16.verify = true := by decide +kernel
public theorem checked17 : block17.verify = true := by decide +kernel
public theorem checked18 : block18.verify = true := by decide +kernel
public theorem checked19 : block19.verify = true := by decide +kernel

end SnubCube.Contact
