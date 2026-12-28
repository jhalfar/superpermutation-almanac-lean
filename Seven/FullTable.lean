import Seven.RingBridge
import Seven.Ring63p0
import Seven.Ring63p1
import Seven.Ring63p6
import Seven.Ring63p16

namespace SuperpermLowerBounds.Seven

theorem doneRX : J16.EvRX :=
  fullRing doneRing63p0 doneRing63p1 doneRing63p6 doneRing63p16

theorem fullTable (h : KS.TableT) : J16.RX := J16.rx_of_search h doneRX

end SuperpermLowerBounds.Seven
