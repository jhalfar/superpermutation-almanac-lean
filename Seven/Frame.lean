import LowerBounds.K16Thm

/- Build rows in order and supply the low part of each new row from earlier ones. -/
namespace SuperpermLowerBounds.Seven
open T5899 T5900 T5901 K16
open PS (SeqCapLt capF)

abbrev Floor (j : ℕ) := SeqCapLt 7 j (capF D16tab j) (97 - 6*j)
abbrev UpTo (s : ℕ) := ∀ j, j < s → Floor j

theorem extendRows {s : ℕ} (a : UpTo s) (b : Floor s) : UpTo (s+1) := by
  intro j hj
  by_cases h : j < s
  · exact a j h
  have : j = s := by omega
  exact this.symm ▸ b

theorem under {s : ℕ} (a : UpTo s) (U : List (List ℕ)) (G : ℕ)
    (w : G + 6*s ≤ 96)
    (m : ∀ j, j < s → ∀ x, x < G+1 → capF D16tab j x ≤ capF U j x) :
    ∀ j, j < s → SeqCapLt 7 j (capF U j) (G+1) := by
  intro j hj
  exact capWeaken (a j hj) (by omega) (m j hj)

abbrev FloorSeed (j b : ℕ) :=
  (∀ t, t < j → Floor t) → SeqCapLt 7 j (capF D16tab j) b

structure Seeds : Prop where
  s0 : FloorSeed 0 66
  s1 : FloorSeed 1 56
  s2 : FloorSeed 2 52
  s3 : FloorSeed 3 49
  s4 : FloorSeed 4 42

theorem above {s b : ℕ}
    (h : UpTo (s+1)) (h0 : b ≤ 97) (hs : b ≤ 97 - 6*s)
    (ck : ∀ x, x < b → ∀ d, d ≤ x →
      capF D16tab 0 d + capF D16tab s (x-d) ≤ capF D16tab (s+1) x) :
    SeqCapLt 7 (s+1) (capF D16tab (s+1)) b := by
  refine cl2_first ?_ ?_ ck
  · exact capWeaken (h 0 (by omega)) h0 (fun _ _ => le_rfl)
  · exact capWeaken (h s (by omega)) hs (fun _ _ => le_rfl)

theorem rising (seed : Seeds) (parts : Kernel16) : TheoremK16 := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := parts
  have E0 : UpTo 0 := fun j h => absurd h (Nat.not_lt_zero j)
  have e0 : Floor 0 := k0 (lowE 0 96 E0 (by decide)) (seed.s0 E0)
  have E1 := extendRows E0 e0
  have e1 : Floor 1 := k1 (lowE 1 90 E1 (by decide)) (seed.s1 E1)
  have E2 := extendRows E1 e1
  have e2 : Floor 2 := k2 (lowE 2 84 E2 (by decide)) (seed.s2 E2)
  have E3 := extendRows E2 e2
  have e3 : Floor 3 := k3 (lowE 3 78 E3 (by decide)) (seed.s3 E3)
  have E4 := extendRows E3 e3
  have e4 : Floor 4 := k4 (lowE 4 72 E4 (by decide)) (seed.s4 E4)
  have E5 := extendRows E4 e4
  have p5 : SeqCapLt 7 5 (capF D16tab 5) 38 :=
    above (s:=4) E5 (by decide) (by decide) (by decide +kernel)
  have e5 : Floor 5 :=
    capWeaken (k5 (under E5 Utab5 66 (by decide) (by decide +kernel))
      (capWeaken p5 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E6 := extendRows E5 e5
  have p6 : SeqCapLt 7 6 (capF D16tab 6) 38 :=
    above (s:=5) E6 (by decide) (by decide) (by decide +kernel)
  have e6 : Floor 6 :=
    capWeaken (k6 (under E6 Utab6 60 (by decide) (by decide +kernel))
      (capWeaken p6 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E7 := extendRows E6 e6
  have p7 : SeqCapLt 7 7 (capF D16tab 7) 36 :=
    above (s:=6) E7 (by decide) (by decide) (by decide +kernel)
  have e7 : Floor 7 :=
    capWeaken (k7 (under E7 Utab7 54 (by decide) (by decide +kernel))
      (capWeaken p7 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E8 := extendRows E7 e7
  have p8 : SeqCapLt 7 8 (capF D16tab 8) 36 :=
    above (s:=7) E8 (by decide) (by decide) (by decide +kernel)
  have e8 : Floor 8 :=
    capWeaken (k8 (under E8 Utab8 48 (by decide) (by decide +kernel))
      (capWeaken p8 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E9 := extendRows E8 e8
  have p9 : SeqCapLt 7 9 (capF D16tab 9) 36 :=
    above (s:=8) E9 (by decide) (by decide) (by decide +kernel)
  have e9 : Floor 9 :=
    capWeaken (k9 (under E9 Utab9 42 (by decide) (by decide +kernel))
      (capWeaken p9 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E10 := extendRows E9 e9
  have p10 : SeqCapLt 7 10 (capF D16tab 10) 36 :=
    above (s:=9) E10 (by decide) (by decide) (by decide +kernel)
  have e10 : Floor 10 :=
    capWeaken (k10 (under E10 Utab10 36 (by decide) (by decide +kernel))
      (capWeaken p10 (by decide) (by decide +kernel))) (by decide) (by decide +kernel)
  have E11 := extendRows E10 e10
  exact fun j h => E11 j (by omega)

theorem precedingRows (k : TheoremK16) :
    ∀ s, s ≤ 8 → SeqCapLt 7 s (capF Ttab s) (KS.Tlen.getD s 0) := by
  have lengths : ∀ s, s ≤ 8 → KS.Tlen.getD s 0 ≤ 97 - 6*s := by decide +kernel
  have cmp : ∀ s, s ≤ 8 → ∀ x, x < KS.Tlen.getD s 0 →
      capF D16tab s x ≤ capF Ttab s x := by decide +kernel
  intro s hs
  exact capWeaken (k s (by omega)) (lengths s hs) (cmp s hs)

theorem earlierRows (k : TheoremK16) :
    ∀ s, s ≤ 5 → SeqCapLt 7 s (capF Ptabs s) (85 - 6*s) := by
  have cmp : ∀ s, s ≤ 5 → ∀ x, x < 85 - 6*s →
      capF D16tab s x ≤ capF Ptabs s x := by decide +kernel
  intro s hs
  exact capWeaken (k s (by omega)) (by omega) (cmp s hs)

end SuperpermLowerBounds.Seven
