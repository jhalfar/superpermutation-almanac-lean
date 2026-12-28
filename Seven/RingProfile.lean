import LowerBounds.PSearch
import LowerBounds.KTables

/- The row is copied from J16RX for a computation without mathlib.
The connection to the original table is definitional. -/
namespace SuperpermLowerBounds.Seven
open T5900

def ringProfile : List Nat :=
  [5, 1, 2, 1, 1, 1, 10, 6, 16, 3, 13, 14, 15, 16, 21, 22,
   27, 25, 33, 28, 35, 31, 37, 33, 38, 36, 40, 41, 46, 43, 48, 49,
   50, 50, 56, 53, 58, 58, 59, 60, 65, 62, 67, 67, 69, 69, 71, 71,
   76, 77, 78, 78, 84, 81, 82, 83, 86, 87, 89, 89, 91, 90, 93, 92]

def ringAt (limit lo hi : Nat) : Bool :=
  PS.ringSearch 7 (Ttab.getD 0 []) ringProfile limit 130 11 31 lo hi

end SuperpermLowerBounds.Seven
