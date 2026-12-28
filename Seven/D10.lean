import Seven.Profile
import Seven.Diagram

namespace SuperpermLowerBounds.Seven.Diagram
open T5901

theorem pass10 : execute profile 7 Utab10 10 36 36 true 1 1000000 150 0 1 0 1 = false := by
  native_decide

end SuperpermLowerBounds.Seven.Diagram
