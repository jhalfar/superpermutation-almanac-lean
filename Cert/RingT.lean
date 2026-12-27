import LowerBounds.PSearch
import LowerBounds.PTables
import Cert.WO
import Cert.PEngine
import Cert.WDefs

/-! The rule of FR as tables (generated; no Mathlib). Row `r`: bit `d` ringBad, bit
`78 + d` ringKeep, for `r < 135`, `d ≤ 77`. -/

namespace SuperpermLowerBounds
namespace Cert

def ringN_0_2 (k : Nat) : Nat := bif Nat.blt k 1 then 0x40000000000000000000 else 0x40000000000000000000
def ringN_2_4 (k : Nat) : Nat := bif Nat.blt k 3 then 0xc0000000000000000000 else 0x1c0000000000000000000
def ringN_0_4 (k : Nat) : Nat := bif Nat.blt k 2 then (ringN_0_2 k) else (ringN_2_4 k)
def ringN_4_6 (k : Nat) : Nat := bif Nat.blt k 5 then 0x3c0000000000000000000 else 0x7c0000000000000000000
def ringN_6_8 (k : Nat) : Nat := bif Nat.blt k 7 then 0x7c000000000000000003f else 0xfc000000000000000003f
def ringN_4_8 (k : Nat) : Nat := bif Nat.blt k 6 then (ringN_4_6 k) else (ringN_6_8 k)
def ringN_0_8 (k : Nat) : Nat := bif Nat.blt k 4 then (ringN_0_4 k) else (ringN_4_8 k)
def ringN_8_10 (k : Nat) : Nat := bif Nat.blt k 9 then 0x1fc000000000000000003f else 0x1fc000000000000000003f
def ringN_10_12 (k : Nat) : Nat := bif Nat.blt k 11 then 0x3fc000000000000000003f else 0x7fc00000000000000000ff
def ringN_8_12 (k : Nat) : Nat := bif Nat.blt k 10 then (ringN_8_10 k) else (ringN_10_12 k)
def ringN_12_14 (k : Nat) : Nat := bif Nat.blt k 13 then 0xffc00000000000000000ff else 0xffc00000000000000000ff
def ringN_14_16 (k : Nat) : Nat := bif Nat.blt k 15 then 0x1ffc00000000000000000ff else 0x3ffc00000000000000000ff
def ringN_12_16 (k : Nat) : Nat := bif Nat.blt k 14 then (ringN_12_14 k) else (ringN_14_16 k)
def ringN_8_16 (k : Nat) : Nat := bif Nat.blt k 12 then (ringN_8_12 k) else (ringN_12_16 k)
def ringN_0_16 (k : Nat) : Nat := bif Nat.blt k 8 then (ringN_0_8 k) else (ringN_8_16 k)
def ringN_16_18 (k : Nat) : Nat := bif Nat.blt k 17 then 0x7ffc00000000000000000ff else 0x7ffc0000000000000003fff
def ringN_18_20 (k : Nat) : Nat := bif Nat.blt k 19 then 0x7ffc0000000000000003fff else 0x7ffc0000000000000003fff
def ringN_16_20 (k : Nat) : Nat := bif Nat.blt k 18 then (ringN_16_18 k) else (ringN_18_20 k)
def ringN_20_22 (k : Nat) : Nat := bif Nat.blt k 21 then 0xfffc0000000000000003fff else 0x1fffc0000000000000003fff
def ringN_22_24 (k : Nat) : Nat := bif Nat.blt k 23 then 0x1fffc0000000000000007fff else 0x3fffc000000000000000ffff
def ringN_20_24 (k : Nat) : Nat := bif Nat.blt k 22 then (ringN_20_22 k) else (ringN_22_24 k)
def ringN_16_24 (k : Nat) : Nat := bif Nat.blt k 20 then (ringN_16_20 k) else (ringN_20_24 k)
def ringN_24_26 (k : Nat) : Nat := bif Nat.blt k 25 then 0x7fffc000000000000000ffff else 0x7fffc000000000000000ffff
def ringN_26_28 (k : Nat) : Nat := bif Nat.blt k 27 then 0xffffc000000000000000ffff else 0x1ffffc000000000000000ffff
def ringN_24_28 (k : Nat) : Nat := bif Nat.blt k 26 then (ringN_24_26 k) else (ringN_26_28 k)
def ringN_28_30 (k : Nat) : Nat := bif Nat.blt k 29 then 0x1ffffc000000000000003ffff else 0x3ffffc000000000000003ffff
def ringN_31_33 (k : Nat) : Nat := bif Nat.blt k 32 then 0x7ffffc000000000000003ffff else 0xfffffc000000000000003ffff
def ringN_30_33 (k : Nat) : Nat := bif Nat.blt k 31 then 0x7ffffc000000000000003ffff else (ringN_31_33 k)
def ringN_28_33 (k : Nat) : Nat := bif Nat.blt k 30 then (ringN_28_30 k) else (ringN_30_33 k)
def ringN_24_33 (k : Nat) : Nat := bif Nat.blt k 28 then (ringN_24_28 k) else (ringN_28_33 k)
def ringN_16_33 (k : Nat) : Nat := bif Nat.blt k 24 then (ringN_16_24 k) else (ringN_24_33 k)
def ringN_0_33 (k : Nat) : Nat := bif Nat.blt k 16 then (ringN_0_16 k) else (ringN_16_33 k)
def ringN_33_35 (k : Nat) : Nat := bif Nat.blt k 34 then 0x1fffffc000000000000003ffff else 0x1fffffc00000000000000fffff
def ringN_35_37 (k : Nat) : Nat := bif Nat.blt k 36 then 0x3fffffc00000000000000fffff else 0x7fffffc00000000000003fffff
def ringN_33_37 (k : Nat) : Nat := bif Nat.blt k 35 then (ringN_33_35 k) else (ringN_35_37 k)
def ringN_37_39 (k : Nat) : Nat := bif Nat.blt k 38 then 0x7fffffc00000000000003fffff else 0xffffffc0000000000000ffffff
def ringN_39_41 (k : Nat) : Nat := bif Nat.blt k 40 then 0x1ffffffc0000000000003ffffff else 0x1ffffffc0000000000003ffffff
def ringN_37_41 (k : Nat) : Nat := bif Nat.blt k 39 then (ringN_37_39 k) else (ringN_39_41 k)
def ringN_33_41 (k : Nat) : Nat := bif Nat.blt k 37 then (ringN_33_37 k) else (ringN_37_41 k)
def ringN_41_43 (k : Nat) : Nat := bif Nat.blt k 42 then 0x3ffffffc0000000000007ffffff else 0x7ffffffc000000000000fffffff
def ringN_43_45 (k : Nat) : Nat := bif Nat.blt k 44 then 0x7ffffffc000000000000fffffff else 0xfffffffc000000000000fffffff
def ringN_41_45 (k : Nat) : Nat := bif Nat.blt k 43 then (ringN_41_43 k) else (ringN_43_45 k)
def ringN_45_47 (k : Nat) : Nat := bif Nat.blt k 46 then 0x1fffffffc000000000000fffffff else 0x1fffffffc000000000000fffffff
def ringN_48_50 (k : Nat) : Nat := bif Nat.blt k 49 then 0x7fffffffc000000000003fffffff else 0x7fffffffc000000000007fffffff
def ringN_47_50 (k : Nat) : Nat := bif Nat.blt k 48 then 0x3fffffffc000000000003fffffff else (ringN_48_50 k)
def ringN_45_50 (k : Nat) : Nat := bif Nat.blt k 47 then (ringN_45_47 k) else (ringN_47_50 k)
def ringN_41_50 (k : Nat) : Nat := bif Nat.blt k 45 then (ringN_41_45 k) else (ringN_45_50 k)
def ringN_33_50 (k : Nat) : Nat := bif Nat.blt k 41 then (ringN_33_41 k) else (ringN_41_50 k)
def ringN_50_52 (k : Nat) : Nat := bif Nat.blt k 51 then 0xffffffffc00000000000ffffffff else 0x1ffffffffc00000000003ffffffff
def ringN_52_54 (k : Nat) : Nat := bif Nat.blt k 53 then 0x1ffffffffc00000000003ffffffff else 0x3ffffffffc00000000003ffffffff
def ringN_50_54 (k : Nat) : Nat := bif Nat.blt k 52 then (ringN_50_52 k) else (ringN_52_54 k)
def ringN_54_56 (k : Nat) : Nat := bif Nat.blt k 55 then 0x7ffffffffc00000000003ffffffff else 0x7ffffffffc00000000003ffffffff
def ringN_56_58 (k : Nat) : Nat := bif Nat.blt k 57 then 0xfffffffffc00000000003ffffffff else 0x1fffffffffc0000000000fffffffff
def ringN_54_58 (k : Nat) : Nat := bif Nat.blt k 56 then (ringN_54_56 k) else (ringN_56_58 k)
def ringN_50_58 (k : Nat) : Nat := bif Nat.blt k 54 then (ringN_50_54 k) else (ringN_54_58 k)
def ringN_58_60 (k : Nat) : Nat := bif Nat.blt k 59 then 0x1fffffffffc0000000000fffffffff else 0x3fffffffffc0000000003fffffffff
def ringN_60_62 (k : Nat) : Nat := bif Nat.blt k 61 then 0x7fffffffffc0000000007fffffffff else 0x7fffffffffc000000000ffffffffff
def ringN_58_62 (k : Nat) : Nat := bif Nat.blt k 60 then (ringN_58_60 k) else (ringN_60_62 k)
def ringN_62_64 (k : Nat) : Nat := bif Nat.blt k 63 then 0xffffffffffc000000000ffffffffff else 0x1ffffffffffc000000000ffffffffff
def ringN_65_67 (k : Nat) : Nat := bif Nat.blt k 66 then 0x3ffffffffffc000000000ffffffffff else 0x7ffffffffffc000000003ffffffffff
def ringN_64_67 (k : Nat) : Nat := bif Nat.blt k 65 then 0x1ffffffffffc000000000ffffffffff else (ringN_65_67 k)
def ringN_62_67 (k : Nat) : Nat := bif Nat.blt k 64 then (ringN_62_64 k) else (ringN_64_67 k)
def ringN_58_67 (k : Nat) : Nat := bif Nat.blt k 62 then (ringN_58_62 k) else (ringN_62_67 k)
def ringN_50_67 (k : Nat) : Nat := bif Nat.blt k 58 then (ringN_50_58 k) else (ringN_58_67 k)
def ringN_33_67 (k : Nat) : Nat := bif Nat.blt k 50 then (ringN_33_50 k) else (ringN_50_67 k)
def ringN_0_67 (k : Nat) : Nat := bif Nat.blt k 33 then (ringN_0_33 k) else (ringN_33_67 k)
def ringN_67_69 (k : Nat) : Nat := bif Nat.blt k 68 then 0x7ffffffffffc000000003ffffffffff else 0xfffffffffffc00000000fffffffffff
def ringN_69_71 (k : Nat) : Nat := bif Nat.blt k 70 then 0x1fffffffffffc00000000fffffffffff else 0x1fffffffffffc00000003fffffffffff
def ringN_67_71 (k : Nat) : Nat := bif Nat.blt k 69 then (ringN_67_69 k) else (ringN_69_71 k)
def ringN_71_73 (k : Nat) : Nat := bif Nat.blt k 72 then 0x3fffffffffffc00000003fffffffffff else 0x7fffffffffffc0000000ffffffffffff
def ringN_73_75 (k : Nat) : Nat := bif Nat.blt k 74 then 0x7fffffffffffc0000000ffffffffffff else 0xffffffffffffc0000000ffffffffffff
def ringN_71_75 (k : Nat) : Nat := bif Nat.blt k 73 then (ringN_71_73 k) else (ringN_73_75 k)
def ringN_67_75 (k : Nat) : Nat := bif Nat.blt k 71 then (ringN_67_71 k) else (ringN_71_75 k)
def ringN_75_77 (k : Nat) : Nat := bif Nat.blt k 76 then 0x1ffffffffffffc0000000ffffffffffff else 0x1ffffffffffffc0000000ffffffffffff
def ringN_77_79 (k : Nat) : Nat := bif Nat.blt k 78 then 0x3ffffffffffffc0000001ffffffffffff else 0x7ffffffffffffc0000003ffffffffffff
def ringN_75_79 (k : Nat) : Nat := bif Nat.blt k 77 then (ringN_75_77 k) else (ringN_77_79 k)
def ringN_79_81 (k : Nat) : Nat := bif Nat.blt k 80 then 0x7ffffffffffffc000000fffffffffffff else 0xfffffffffffffc000000fffffffffffff
def ringN_82_84 (k : Nat) : Nat := bif Nat.blt k 83 then 0x1fffffffffffffc000000fffffffffffff else 0x3fffffffffffffc000000fffffffffffff
def ringN_81_84 (k : Nat) : Nat := bif Nat.blt k 82 then 0x1fffffffffffffc000000fffffffffffff else (ringN_82_84 k)
def ringN_79_84 (k : Nat) : Nat := bif Nat.blt k 81 then (ringN_79_81 k) else (ringN_81_84 k)
def ringN_75_84 (k : Nat) : Nat := bif Nat.blt k 79 then (ringN_75_79 k) else (ringN_79_84 k)
def ringN_67_84 (k : Nat) : Nat := bif Nat.blt k 75 then (ringN_67_75 k) else (ringN_75_84 k)
def ringN_84_86 (k : Nat) : Nat := bif Nat.blt k 85 then 0x7fffffffffffffc000000fffffffffffff else 0x7fffffffffffffc00000ffffffffffffff
def ringN_86_88 (k : Nat) : Nat := bif Nat.blt k 87 then 0xffffffffffffffc00000ffffffffffffff else 0x1ffffffffffffffc00001ffffffffffffff
def ringN_84_88 (k : Nat) : Nat := bif Nat.blt k 86 then (ringN_84_86 k) else (ringN_86_88 k)
def ringN_88_90 (k : Nat) : Nat := bif Nat.blt k 89 then 0x1ffffffffffffffc00003ffffffffffffff else 0x3ffffffffffffffc00003ffffffffffffff
def ringN_90_92 (k : Nat) : Nat := bif Nat.blt k 91 then 0x7ffffffffffffffc0000fffffffffffffff else 0x7ffffffffffffffc0000fffffffffffffff
def ringN_88_92 (k : Nat) : Nat := bif Nat.blt k 90 then (ringN_88_90 k) else (ringN_90_92 k)
def ringN_84_92 (k : Nat) : Nat := bif Nat.blt k 88 then (ringN_84_88 k) else (ringN_88_92 k)
def ringN_92_94 (k : Nat) : Nat := bif Nat.blt k 93 then 0xfffffffffffffffc0003fffffffffffffff else 0x1fffffffffffffffc0003fffffffffffffff
def ringN_94_96 (k : Nat) : Nat := bif Nat.blt k 95 then 0x1fffffffffffffffc000ffffffffffffffff else 0x1fffffffffffffffc000ffffffffffffffff
def ringN_92_96 (k : Nat) : Nat := bif Nat.blt k 94 then (ringN_92_94 k) else (ringN_94_96 k)
def ringN_96_98 (k : Nat) : Nat := bif Nat.blt k 97 then 0x1fffffffffffffffc000ffffffffffffffff else 0x1fffffffffffffffc000ffffffffffffffff
def ringN_99_101 (k : Nat) : Nat := bif Nat.blt k 100 then 0x1fffffffffffffffc000ffffffffffffffff else 0x1fffffffffffffffc000ffffffffffffffff
def ringN_98_101 (k : Nat) : Nat := bif Nat.blt k 99 then 0x1fffffffffffffffc000ffffffffffffffff else (ringN_99_101 k)
def ringN_96_101 (k : Nat) : Nat := bif Nat.blt k 98 then (ringN_96_98 k) else (ringN_98_101 k)
def ringN_92_101 (k : Nat) : Nat := bif Nat.blt k 96 then (ringN_92_96 k) else (ringN_96_101 k)
def ringN_84_101 (k : Nat) : Nat := bif Nat.blt k 92 then (ringN_84_92 k) else (ringN_92_101 k)
def ringN_67_101 (k : Nat) : Nat := bif Nat.blt k 84 then (ringN_67_84 k) else (ringN_84_101 k)
def ringN_101_103 (k : Nat) : Nat := bif Nat.blt k 102 then 0x1fffffffffffffffc000ffffffffffffffff else 0x3fffffffffffffffc000ffffffffffffffff
def ringN_103_105 (k : Nat) : Nat := bif Nat.blt k 104 then 0x3fffffffffffffffc000ffffffffffffffff else 0x7fffffffffffffffc001ffffffffffffffff
def ringN_101_105 (k : Nat) : Nat := bif Nat.blt k 103 then (ringN_101_103 k) else (ringN_103_105 k)
def ringN_105_107 (k : Nat) : Nat := bif Nat.blt k 106 then 0xffffffffffffffffc003ffffffffffffffff else 0xffffffffffffffffc003ffffffffffffffff
def ringN_107_109 (k : Nat) : Nat := bif Nat.blt k 108 then 0x1ffffffffffffffffc007ffffffffffffffff else 0x1ffffffffffffffffc00fffffffffffffffff
def ringN_105_109 (k : Nat) : Nat := bif Nat.blt k 107 then (ringN_105_107 k) else (ringN_107_109 k)
def ringN_101_109 (k : Nat) : Nat := bif Nat.blt k 105 then (ringN_101_105 k) else (ringN_105_109 k)
def ringN_109_111 (k : Nat) : Nat := bif Nat.blt k 110 then 0x3ffffffffffffffffc00fffffffffffffffff else 0x7ffffffffffffffffc01fffffffffffffffff
def ringN_111_113 (k : Nat) : Nat := bif Nat.blt k 112 then 0x7ffffffffffffffffc01fffffffffffffffff else 0xfffffffffffffffffc03fffffffffffffffff
def ringN_109_113 (k : Nat) : Nat := bif Nat.blt k 111 then (ringN_109_111 k) else (ringN_111_113 k)
def ringN_113_115 (k : Nat) : Nat := bif Nat.blt k 114 then 0xfffffffffffffffffc07fffffffffffffffff else 0x1fffffffffffffffffc07fffffffffffffffff
def ringN_116_118 (k : Nat) : Nat := bif Nat.blt k 117 then 0x3fffffffffffffffffc0ffffffffffffffffff else 0x7fffffffffffffffffc1ffffffffffffffffff
def ringN_115_118 (k : Nat) : Nat := bif Nat.blt k 116 then 0x1fffffffffffffffffc07fffffffffffffffff else (ringN_116_118 k)
def ringN_113_118 (k : Nat) : Nat := bif Nat.blt k 115 then (ringN_113_115 k) else (ringN_115_118 k)
def ringN_109_118 (k : Nat) : Nat := bif Nat.blt k 113 then (ringN_109_113 k) else (ringN_113_118 k)
def ringN_101_118 (k : Nat) : Nat := bif Nat.blt k 109 then (ringN_101_109 k) else (ringN_109_118 k)
def ringN_118_120 (k : Nat) : Nat := bif Nat.blt k 119 then 0x7fffffffffffffffffc1ffffffffffffffffff else 0xffffffffffffffffffc3ffffffffffffffffff
def ringN_120_122 (k : Nat) : Nat := bif Nat.blt k 121 then 0xffffffffffffffffffc7ffffffffffffffffff else 0x1ffffffffffffffffffc7ffffffffffffffffff
def ringN_118_122 (k : Nat) : Nat := bif Nat.blt k 120 then (ringN_118_120 k) else (ringN_120_122 k)
def ringN_122_124 (k : Nat) : Nat := bif Nat.blt k 123 then 0x1ffffffffffffffffffc7ffffffffffffffffff else 0x3ffffffffffffffffffcfffffffffffffffffff
def ringN_124_126 (k : Nat) : Nat := bif Nat.blt k 125 then 0x3ffffffffffffffffffdfffffffffffffffffff else 0x1fffffffffffffffffff
def ringN_122_126 (k : Nat) : Nat := bif Nat.blt k 124 then (ringN_122_124 k) else (ringN_124_126 k)
def ringN_118_126 (k : Nat) : Nat := bif Nat.blt k 122 then (ringN_118_122 k) else (ringN_122_126 k)
def ringN_126_128 (k : Nat) : Nat := bif Nat.blt k 127 then 0x1fffffffffffffffffff else 0x3fffffffffffffffffff
def ringN_128_130 (k : Nat) : Nat := bif Nat.blt k 129 then 0x3fffffffffffffffffff else 0x3fffffffffffffffffff
def ringN_126_130 (k : Nat) : Nat := bif Nat.blt k 128 then (ringN_126_128 k) else (ringN_128_130 k)
def ringN_130_132 (k : Nat) : Nat := bif Nat.blt k 131 then 0x3fffffffffffffffffff else 0x3fffffffffffffffffff
def ringN_133_135 (k : Nat) : Nat := bif Nat.blt k 134 then 0x3fffffffffffffffffff else 0x3fffffffffffffffffff
def ringN_132_135 (k : Nat) : Nat := bif Nat.blt k 133 then 0x3fffffffffffffffffff else (ringN_133_135 k)
def ringN_130_135 (k : Nat) : Nat := bif Nat.blt k 132 then (ringN_130_132 k) else (ringN_132_135 k)
def ringN_126_135 (k : Nat) : Nat := bif Nat.blt k 130 then (ringN_126_130 k) else (ringN_130_135 k)
def ringN_118_135 (k : Nat) : Nat := bif Nat.blt k 126 then (ringN_118_126 k) else (ringN_126_135 k)
def ringN_101_135 (k : Nat) : Nat := bif Nat.blt k 118 then (ringN_101_118 k) else (ringN_118_135 k)
def ringN_67_135 (k : Nat) : Nat := bif Nat.blt k 101 then (ringN_67_101 k) else (ringN_101_135 k)
def ringN_0_135 (k : Nat) : Nat := bif Nat.blt k 67 then (ringN_0_67 k) else (ringN_67_135 k)

def ringRow (k : Nat) : Nat := (ringN_0_135 k)

/-- `PS.ringBad PRtab 77`, read from the table (above it: at least 2 rows and at most 77 holes). -/
def rBad (_ r d : Nat) : Bool :=
  bif Nat.blt r 135 && Nat.ble d 77 then Nat.beq (ringRow r / 2 ^ d % 2) 1 else Nat.ble 2 r && Nat.ble d 77

/-- `PS.ringKeep Mtab PRtab 77`, read from the table (above it: never). -/
def rKeep (_ r d : Nat) : Bool :=
  bif Nat.blt r 135 && Nat.ble d 77 then Nat.beq (ringRow r / 2 ^ (78 + d) % 2) 1 else false

/-- `ringKeep` in closed form: the least target `T` is `max pr r + 1`. -/
def ringKeepF (r d : Nat) : Bool :=
  (List.range 78).any fun H => Nat.ble d H &&
    (Nat.ble (max (T5899.PRtab.getD H 0) r + 1) (T5899.Mtab.getD H 0) &&
     Nat.ble (max (T5899.PRtab.getD H 0) r + 1) (r + T5899.Mtab.getD (H - d) 0) &&
     Nat.ble (d * (max (T5899.PRtab.getD H 0) r + 1)) (r * H))

/-- The checks of the tables. -/
def ringChk (r d : Nat) : Bool :=
  (rBad 0 r d == PS.ringBad T5899.PRtab 77 0 r d) && (rKeep 0 r d == ringKeepF r d)

/-- The jumps: the row of every word. -/
def pO (i : Nat) : Bool := orbB 6 i (orbT i)

end Cert
end SuperpermLowerBounds
