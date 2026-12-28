import LowerBounds.J16Final
import Seven.Six

namespace SuperpermLowerBounds.Seven
open T5901J J16
theorem covStep {m n : ℕ} {f : ℕ → ℕ → Bool} (h : J15.Cov m f)
    (test : f m n = false) : J15.Cov n f := by
  intro tp ht
  by_cases small : tp < m
  · exact h tp small
  exact ⟨m,n,by omega,ht,test⟩
theorem covBase (f : ℕ → ℕ → Bool) : J15.Cov 0 f := by
  intro tp ht
  omega
structure SixRuns : Prop where
  at0 : sixPart 0 1 = false
  at1 : sixPart 1 2 = false
  at2 : sixPart 2 32 = false
  at32 : sixPart 32 96 = false
  at96 : sixPart 96 160 = false
  at160 : sixPart 160 224 = false
  at224 : sixPart 224 288 = false
  at288 : sixPart 288 352 = false
  at352 : sixPart 352 416 = false
  at416 : sixPart 416 480 = false
  at480 : sixPart 480 544 = false
  at544 : sixPart 544 608 = false
  at608 : sixPart 608 672 = false
  at672 : sixPart 672 736 = false
  at736 : sixPart 736 800 = false
  at800 : sixPart 800 864 = false
  at864 : sixPart 864 928 = false
  at928 : sixPart 928 992 = false
  at992 : sixPart 992 1056 = false
  at1056 : sixPart 1056 1120 = false
  at1120 : sixPart 1120 1155 = false

theorem sixChecked (h : SixRuns) :
    J16.Ev DRj [(3,0,0),(0,8,75),(0,8,75),(0,8,75)] rT6 58 75 3 := by
  refine ⟨400,sixGates,by decide,?_⟩
  change J15.Cov 1155 sixPart
  have start := covBase sixPart
  have run1 := covStep start h.at0
  have run2 := covStep run1 h.at1
  have run32 := covStep run2 h.at2
  have run96 := covStep run32 h.at32
  have run160 := covStep run96 h.at96
  have run224 := covStep run160 h.at160
  have run288 := covStep run224 h.at224
  have run352 := covStep run288 h.at288
  have run416 := covStep run352 h.at352
  have run480 := covStep run416 h.at416
  have run544 := covStep run480 h.at480
  have run608 := covStep run544 h.at544
  have run672 := covStep run608 h.at608
  have run736 := covStep run672 h.at672
  have run800 := covStep run736 h.at736
  have run864 := covStep run800 h.at800
  have run928 := covStep run864 h.at864
  have run992 := covStep run928 h.at928
  have run1056 := covStep run992 h.at992
  have run1120 := covStep run1056 h.at1056
  have run1155 := covStep run1120 h.at1120
  exact run1155
theorem sixBound (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : Seven.LimitedRX) (h : SixRuns) :
    K16.T6 := by
  exact J16.T6_of hT hK hRX (sixChecked h)
end SuperpermLowerBounds.Seven
