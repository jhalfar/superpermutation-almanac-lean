import Mosaic.Amplify
import Mathlib.Data.Nat.Prime.Basic

/- The literal circle uses unit gaps. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Mosaic

def size : ℕ := 2^39*(2^75)^3*128*((2^75)*(2^75)+9 : ℕ)

set_option exponentiation.threshold 3000 in
theorem small : size ≤ 3^266 := by decide

theorem no_three : ¬3 ∣ size := by decide

end
end Triad.Interlace
