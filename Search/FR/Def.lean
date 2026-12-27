import Auto.RingRule
import Cert.WCheck
import Search.FR.Rec

/-! The lemmas for one label of FR: rings with at most 77 holes, with every argument explicit. -/

namespace SuperpermLowerBounds
namespace Auto
namespace FR

open Cert

/-- The state `c` is sound for `r` rows and `d` holes. -/
abbrev S (r d : ℕ) (c : N) : Prop := SndR (rBadG row 77) (rKeepG row 77) r d c

theorem nowS (r d : ℕ) (h : nowDeadR (rBadG row 77) (rKeepG row 77) r d = true) : S r d dead := sndR_nowDead h dead

theorem kNo (mk r d : ℕ) (c0 c1 c2 c3 c4 c5 : N) (h : rKeepG row 77 0 r d = false) : KidsR (rBadG row 77) (rKeepG row 77) (mk % 64) r d (pick c0 c1 c2 c3 c4 c5) :=
  fun hk => absurd hk (by rw [h]; simp)

theorem kids (mk r d : ℕ) (c0 c1 c2 c3 c4 c5 : N) (h0 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 0 (r + 1) (d + 5) c0) (h1 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 1 (r + 1) (d + 4) c1) (h2 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 2 (r + 1) (d + 3) c2)
    (h3 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 3 (r + 1) (d + 2) c3) (h4 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 4 (r + 1) (d + 1) c4) (h5 : KidR (rBadG row 77) (rKeepG row 77) (mk % 64) 5 (r + 1) (d + 0) c5) :
    KidsR (rBadG row 77) (rKeepG row 77) (mk % 64) r d (pick c0 c1 c2 c3 c4 c5) := kidsR6 h0 h1 h2 h3 h4 h5

theorem stepR (r d mk : ℕ) (T : ℕ → W L6) (hT : TOK leafR T mk) (c0 c1 c2 c3 c4 c5 : N) (h : (!rBadG row 77 0 r d || Nat.ble 64 mk) = true)
    (hk : KidsR (rBadG row 77) (rKeepG row 77) (mk % 64) r d (pick c0 c1 c2 c3 c4 c5)) :
    S r d (fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) := Auto.stepR wfacts hT h hk

theorem deadR (r d : ℕ) (h : rBadG row 77 0 r d = false) (hk : KidsR (rBadG row 77) (rKeepG row 77) (0 % 64) r d (pick dead dead dead dead dead dead)) : S r d dead :=
  Auto.deadR wfacts h hk

end FR
end Auto
end SuperpermLowerBounds
