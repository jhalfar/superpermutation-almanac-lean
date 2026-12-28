import PivotForced

namespace SuperpermLowerBounds.Seven.Ports.Train

open PS (TRow IsSeq holesT linksT)
open KS (phiAt hdK revA potN potS fK cutF codeF RuleK)

/- Shortest-counterexample argument adapted from Jakub Halfar's
   K16Pot.seqCap_levelK16, L-0027 (Apache 2.0). The witness and the
   orientation use the two-coordinate rule of Seven.Curve. -/
open K16 (NoJS psi psi_le)
open PS (SeqCapLt)

variable {C : Scale} {D : Bounds}


def Wide (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Prop :=
  ∀ d, lo ≤ d+6 → d+6 ≤ hi → P s d + 5 ≤ P s (d+6)

def Secure (js : Bool) (code : ℕ → ℕ → ℕ → ℕ) (fN fS : ℕ → ℕ → ℕ → ℤ)
    (cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool) : Prop :=
  ∀ (x : TRow) (rest : List TRow), IsSeq 7 (x :: rest) → (js = true → NoJS 7 (x :: rest)) →
    Rigid (x :: rest) → (∀ t ∈ x :: rest, t.1 ≤ 1) →
    After (6-x.2.length) rest → Safe 0 rest → ¬ RuleK 7 code fN fS cut 0 1 (6-x.2.length) 0 0 rest

theorem protected_levels {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} {js : Bool} (slope : Slope P s lo hi)
    (wide : Wide P s lo hi)
    (hlow : ∀ j, j < s → SeqCapLt 7 j (P j) (hi + 1))
    (hprev : SeqCapLt 7 s (P s) lo)
    (cert : Sound C ⟨P,s,lo,hi⟩ D)
    (hst : Secure js (codeF P s lo hi) (f C D 0) (f C D 1) (allow D)) :
    SeqCapLt 7 s (P s) (hi + 1) := by
  have hk : 5 ≤ 7 := by decide
  suffices hmain : ∀ n : ℕ, ∀ L : List TRow, L.length = n → IsSeq 7 L → (∀ x ∈ L, x.1 ≤ 1) →
      linksT L = s → holesT 7 L < hi + 1 → L.length ≤ P s (holesT 7 L) from
    fun L h1 h2 h3 h4 => hmain L.length L rfl h1 h2 h3 h4
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hL htag hlinks hholes
    by_cases hlo : holesT 7 L < lo
    · exact hprev L hL htag hlinks hlo
    by_cases hne : L = []
    · subst hne
      simp
    by_contra hnb
    -- every proper part of a sequence with `n` rows obeys its cap
    have hparts : ∀ L' : List TRow, L'.length = n → IsSeq 7 L' → (∀ x ∈ L', x.1 ≤ 1) →
        linksT L' = s → holesT 7 L' < hi + 1 → ∀ U X W, L' = U ++ X ++ W → X ≠ [] →
        X.length < L'.length → X.length ≤ P (linksT X) (holesT 7 X) := by
      intro L' hlen' hL' htag' hlinks' hholes' U X W hUXW _ hXlen
      have hX : IsSeq 7 X := hL'.infix ⟨U, W, hUXW.symm⟩
      have hXtag : ∀ y ∈ X, y.1 ≤ 1 := fun y hy => htag' y (by rw [hUXW]; simp [hy])
      have hXholes : holesT 7 X ≤ holesT 7 L' := by
        rw [hUXW, PS.holesT_append, PS.holesT_append]
        omega
      have hXlinks : linksT X ≤ s := by
        rw [← hlinks', hUXW]
        exact le_trans (KS.linksT_le_left U X) (KS.linksT_le_right (U ++ X) W)
      by_cases hsX : linksT X < s
      · exact hlow _ hsX X hX hXtag rfl (by omega)
      · have hs : linksT X = s := by omega
        rw [hs]
        by_cases hloX : holesT 7 X < lo
        · exact hprev X hX hXtag hs hloX
        · exact ih X.length (by omega) X rfl hX hXtag hs (by omega)
    -- a good counterexample with `n` rows: by the largest `psi`, one without shiftable junction
    have hrev : ∀ L' : List TRow, L'.length = n → IsSeq 7 L' → (∀ x ∈ L', x.1 ≤ 1) →
        linksT L' = s → holesT 7 L' = holesT 7 L → Good C 7 L' → False := by
      suffices hmeas : ∀ D : ℕ, ∀ L' : List TRow, (7 - 1) * n * n - psi L' = D →
          L'.length = n → IsSeq 7 L' → (∀ x ∈ L', x.1 ≤ 1) → linksT L' = s →
          holesT 7 L' = holesT 7 L → Good C 7 L' → False from
        fun L' h1 h2 h3 h4 h5 h6 => hmeas _ L' rfl h1 h2 h3 h4 h5 h6
      intro D
      induction D using Nat.strong_induction_on with
      | h D ihD =>
        intro L' hD hlen' hL' htag' hlinks' hholes' hgood
        by_cases hno : js = true → NoJS 7 L'
        · have hne' : L' ≠ [] := by
            intro h0
            rw [h0] at hlen'
            rw [← hlen] at hlen'
            exact hne (List.length_eq_zero_iff.mp hlen'.symm)
          obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne'
          have gap : Gap ⟨P,s,lo,hi⟩ 7 (x0 :: rest) :=
            ⟨List.cons_ne_nil _ _, htag', hlinks', by change lo ≤ _; omega,
              by change _ ≤ hi; omega, by change P s _ < _; rw [hholes',hlen',←hlen]; omega,
              hparts _ hlen' hL' htag' hlinks' (by omega)⟩
          obtain ⟨z,neg,lb,ready⟩ := cert.ready gap hgood
          have hrule := cert.along gap neg lb rest [x0] 0 0 rfl (by simp) neg ready
          have e1 : linksT [x0] = 0 := rfl
          have e2 : ([x0] : List TRow).length = 1 := rfl
          have e3 : holesT 7 [x0] = 7 - 1 - x0.2.length := by simp [holesT]
          rw [e1, e2, e3] at hrule
          have rig := rigidity slope hlow ih hlen' hlinks' (by omega) (by omega)
            (by rw [hholes',hlen',←hlen]; omega)
          have a := tight_tail (U:=[]) (x:=x0) (V:=rest) (tight_of_rigid hL' htag' rig)
          have prot : Protected (x0 :: rest) := by
            intro N hn tags equal holes rows
            have z := ih N.length (by omega) N rfl hn tags (equal.trans hlinks') (by omega)
            have q := wide (holesT 7 N) (by omega) (by omega)
            rw [holes,hholes'] at q
            omega
          exact hst x0 rest hL' hno rig htag' a (start_safe hL' htag' rig prot) hrule
        · have hno' : js = true ∧ ¬ NoJS 7 L' := by
            by_cases hj : js = true
            · exact ⟨hj, fun h' => hno (fun _ => h')⟩
            · exact absurd (fun h' => absurd h' hj) hno
          obtain ⟨N, hN, htagN, hlenN, hlinksN, hholesN, hpsiN, hgoodN⟩ :=
            shift_dom hk hL' htag' hno'.2
          have hb := psi_le N (fun x hx => hN.size_le x hx)
          rw [hlenN, hlen'] at hb
          exact ihD _ (by omega) N rfl (by omega) hN htagN (by omega) (by omega)
            (Seven.transfer C hgoodN hgood)
    rcases good_or_rev (k := 7) C hne htag with hg | hg
    · exact hrev L hlen hL htag hlinks rfl hg
    · exact hrev (KS.revA 7 0 L) (by rw [KS.length_revA, hlen]) (KS.isSeq_revA (by omega) 0 hL)
        (KS.kinds_revA (Nat.zero_le 1) htag) (by rw [KS.linksT_revA, hlinks])
        (KS.holesT_revA 0 L) hg

end SuperpermLowerBounds.Seven.Ports.Train
