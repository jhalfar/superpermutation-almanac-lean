import LB11.Engine

/-!
# Part 13 of 16 of the search for 11 symbols, evaluated by `native_decide`

The compiled engine (`LB11.Engine`, library `LB11Engine` with `precompileModules`) runs the search cut at fuel
8500 and keeps the states at that fuel whose part number `shardOf y P % 16` is 13. `LB11.Final` proves that the
search of `SSearch.lean` finds nothing when all 16 parts return `true`.
-/

namespace SuperpermLowerBounds
namespace E11

theorem part_13 : partOk 110551 27964 195748 223712 73848 10000 8500 16 13 = true := by native_decide

end E11
end SuperpermLowerBounds
