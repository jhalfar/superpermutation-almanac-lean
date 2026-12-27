import Auto.Rule
import Cert.WCheck
import Cert.Cap0
import Search.F2.Rec

/-! The lemmas for one label of F2: sequences with 2 links of weight 4 and at most 72 holes, with every argument explicit. -/

namespace SuperpermLowerBounds
namespace Auto
namespace F2

open Cert

/-- The state `c` is sound for `t` links of weight 4, `r` rows, `d` holes and the potentials `m`, `M`. -/
abbrev S (t r d : ℕ) (m M : ℤ) (c : N) : Prop := SR capT 2 rl 3 132 73 10 16 30 t r d m M c

/-- What is asked of the states behind a link of kind `kd`. -/
abbrev K (kd mk : ℕ) (t r d : ℕ) (m M : ℤ) (f : ℕ → N) : Prop := KidsK (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) kd mk t r d m M f

theorem foundS (t r d : ℕ) (m M : ℤ) : S t r d m M found := snd_found t r d m M

theorem nowS (t r d : ℕ) (m M : ℤ) (h : nowDead (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) t r d m M = true) : S t r d m M dead := snd_nowDead h dead

theorem kNo (kd mk : ℕ) (t r d : ℕ) (m M : ℤ) (c0 c1 c2 c3 c4 c5 : N) (h : noK (codeC capT 2 (codeR rl 3 132 73)) (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd) (cutR rl 3 132 73) kd t r d m M = true) :
    K kd mk t r d m M (pick c0 c1 c2 c3 c4 c5) := Or.inl h

theorem kids (kd mk : ℕ) (t r d : ℕ) (m M : ℤ) (m' M' : ℤ) (c0 c1 c2 c3 c4 c5 : N)
    (h : (decide ((min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) ≤ m') && decide ((max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) ≤ M')) = true)
    (h0 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 0 (t + kd) (r + 1) (d + 5) m' M' c0)
    (h1 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 1 (t + kd) (r + 1) (d + 4) m' M' c1)
    (h2 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 2 (t + kd) (r + 1) (d + 3) m' M' c2)
    (h3 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 3 (t + kd) (r + 1) (d + 2) m' M' c3)
    (h4 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 4 (t + kd) (r + 1) (d + 1) m' M' c4)
    (h5 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 5 (t + kd) (r + 1) (d + 0) m' M' c5) :
    K kd mk t r d m M (pick c0 c1 c2 c3 c4 c5) := kidsK6 m' M' h h0 h1 h2 h3 h4 h5

theorem kNow (kd mk : ℕ) (t r d : ℕ) (m M : ℤ) (c0 c1 c2 c3 c4 c5 : N)
    (h0 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 0 (t + kd) (r + 1) (d + 5) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c0)
    (h1 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 1 (t + kd) (r + 1) (d + 4) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c1)
    (h2 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 2 (t + kd) (r + 1) (d + 3) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c2)
    (h3 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 3 (t + kd) (r + 1) (d + 2) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c3)
    (h4 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 4 (t + kd) (r + 1) (d + 1) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c4)
    (h5 : Kid (codeC capT 2 (codeR rl 3 132 73)) (KS.potN 10 16 30) (KS.potS 10 16 30) (cutR rl 3 132 73) mk 5 (t + kd) (r + 1) (d + 0) (min m (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) (max M (KS.fK (KS.potN 10 16 30) (KS.potS 10 16 30) kd t r d)) c5) :
    K kd mk t r d m M (pick c0 c1 c2 c3 c4 c5) := kidsK6 _ _ (by simp) h0 h1 h2 h3 h4 h5

theorem stepL (t r d : ℕ) (m M : ℤ) (mk : ℕ) (T : ℕ → W L6) (hT : TOK leafL T mk) (c0 c1 c2 c3 c4 c5 : N) (h : Nat.beq ((codeC capT 2 (codeR rl 3 132 73)) t r d) 1 = false)
    (h0 : K 0 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) (h1 : K 1 0 t r d m M (pick dead dead dead dead dead dead)) :
    S t r d m M (fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) := stepL' wfacts (cutR_mono _ _ _ _) hT h h0 h1

theorem stepH (t r d : ℕ) (m M : ℤ) (mk : ℕ) (T : ℕ → W L6) (hT : TOK leafH T mk) (c0 c1 c2 c3 c4 c5 : N) (h : Nat.beq ((codeC capT 2 (codeR rl 3 132 73)) t r d) 1 = false)
    (h0 : K 0 0 t r d m M (pick dead dead dead dead dead dead)) (h1 : K 1 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) :
    S t r d m M (fun q B => @W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q)) := Auto.stepH wfacts (cutR_mono _ _ _ _) hT h h0 h1

theorem stepB (t r d : ℕ) (m M : ℤ) (mk mk' : ℕ) (T T' : ℕ → W L6) (hT : TOK leafL T mk) (hT' : TOK leafH T' mk') (c0 c1 c2 c3 c4 c5 e0 e1 e2 e3 e4 e5 : N)
    (h : Nat.beq ((codeC capT 2 (codeR rl 3 132 73)) t r d) 1 = false) (h0 : K 0 mk t r d m M (pick c0 c1 c2 c3 c4 c5)) (h1 : K 1 mk' t r d m M (pick e0 e1 e2 e3 e4 e5)) :
    S t r d m M (fun q B => @Bool.rec (fun _ => Bool) false (@W.rec L6 (fun x => Bool) (fun g => g e0 e1 e2 e3 e4 e5 B) (T' q)) (@W.rec L6 (fun x => Bool) (fun g => g c0 c1 c2 c3 c4 c5 B) (T q))) :=
  Auto.stepB wfacts (cutR_mono _ _ _ _) hT hT' h h0 h1

theorem deadG (t r d : ℕ) (m M : ℤ) (h : Nat.beq ((codeC capT 2 (codeR rl 3 132 73)) t r d) 1 = false) (h0 : K 0 0 t r d m M (pick dead dead dead dead dead dead)) (h1 : K 1 0 t r d m M (pick dead dead dead dead dead dead)) :
    S t r d m M dead := Auto.deadG (cutR_mono _ _ _ _) h h0 h1

end F2
end Auto
end SuperpermLowerBounds
