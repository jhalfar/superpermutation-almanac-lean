import Seven.FastWindows
import LowerBounds.FastJ16Sound
import LowerBounds.J16Final

namespace SuperpermLowerBounds.Seven.Djokovic
open T5901J T5901 PS J16 J15

set_option maxHeartbeats 3200000
theorem djsmall : ∀ row ∈ D16tab, ∀ v ∈ row, v ≤ 200 := by decide +kernel
theorem rxsmall : ∀ v ∈ RXRj, v ≤ 200 := by decide +kernel

theorem upper_ring (hK : K16.TheoremK16) {L : List TRow} (h : KS.IsPiece .ring L)
    (hu : holesT 7 L ≤ 89) : KS.valT L ≤ 1000 := by
  obtain ⟨hl,ht,_,_⟩ := h
  have hc := hK 0 (by norm_num) L hl (fun x hx => by rw [ht x hx]; omega)
    (PS.linksT_zero ht) (by omega)
  have he : ∀ H ≤ 89, capF D16tab 0 H ≤ 200 := by decide +kernel
  have hm := he (holesT 7 L) hu
  rw [valT_eq,ring_val ht]
  omega

def qs (lo hi : ℕ) (a : ℤ) : List Q :=
  [((0,lo,hi),a,1000),((8,0,0),-1000,1000)]

theorem coverage {lo hi : ℕ} {a : ℤ} (hK : K16.TheoremK16) (hRX : LimitedRX)
    (hu : hi ≤ 55) :
    CapsOKV 7 (capF D16tab) (fun x => RXRj.getD x 0) 89 8 (qs lo hi a) := by
  constructor
  · intro t ht L hl hx hs hw
    exact hK t (by omega) L hl hx hs (by omega)
  intro q hq
  apply upperRow hRX
  simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact fun _ => hu
  simp

theorem ready {lo hi : ℕ} {a : ℤ} (hl : lo ≤ hi) (hu : hi ≤ 55) (ha : 0 ≤ a) (hb : a ≤ 1000)
    (hK : K16.TheoremK16) (hRX : LimitedRX)
    (h : Cov 91 (tightHigh lo hi a)) : JV 7 (qs lo hi a) 46 89 1 := by
  have hspec : ∀ q ∈ qs lo hi a, q.1.1 < 16 ∧ q.1.2.1 < 256 ∧ q.1.2.2 < 256 := by
    simp [qs]
    omega
  have hs : KS.maxLeN (kdF ((qs lo hi a).map Prod.fst)) (qs lo hi a).length = 8 := by
    rfl
  have hv : ∀ q ∈ qs lo hi a, q.1.1 ≤ 8+1 := by simp [qs]
  have hr : ∀ i < (qs lo hi a).length, vloF (rules a) i = ((qs lo hi a).getD i dq).2.1 ∧
      vhiF (rules a) i = ((qs lo hi a).getD i dq).2.2 := by
    intro i hi'
    change i < 2 at hi'
    interval_cases i <;> exact ⟨rfl,rfl⟩
  have hlo : ∀ i < (qs lo hi a).length, -2^27 ≤ vloF (rules a) i ∧ vloF (rules a) i ≤ 2^27 := by
    intro i hi'
    change i < 2 at hi'
    interval_cases i
    · change -2^27 ≤ a ∧ a ≤ 2^27
      omega
    change -(2:ℤ)^27 ≤ -1000 ∧ (-1000:ℤ) ≤ 2^27
    decide
  have hhi : ∀ i < (qs lo hi a).length, -2^27 ≤ vhiF (rules a) i ∧ vhiF (rules a) i ≤ 2^27 := by
    intro i hi'
    change i < 2 at hi'
    interval_cases i <;> change -(2:ℤ)^27 ≤ 1000 ∧ (1000:ℤ) ≤ 2^27 <;> decide
  have hn : ¬ (rules a).oi+1 < (qs lo hi a).length := by
    change ¬ (9:ℕ)+1 < 2
    decide
  have res := FastJ16Sound.jv_of_fastJ16 (V:=46) (bm:=1) (fuel:=256) (gs:=highGates) (js:=true)
    (by simp [qs]) (by simp [qs]) (by decide) (by decide) (by decide) (by decide)
    djsmall rxsmall hspec (by omega) hs.symm hv (coverage hK hRX hu) hr
    (by change 0 < (10:ℕ); decide) (by change (10:ℕ) ≤ 15; decide)
    (by change 2*(40:ℕ) ≤ 6*(15-10)+5*10; decide)
    (by simp [rules]) (by simp [rules]) (by simp [rules]) (fun x => False.elim (hn x))
    (fun x => False.elim (hn x)) (by simp [rules]) hlo hhi (by decide) (by decide) h
  exact_mod_cast res

theorem close_high {lo hi : ℕ} {a : ℤ} (hl : lo ≤ hi) (hu : hi ≤ 55) (ha : 0 ≤ a) (hb : a ≤ 1000)
    (hK : K16.TheoremK16) (hRX : LimitedRX)
    (h : Cov 91 (tightHigh lo hi a)) : K16.T2up lo hi a := by
  have hJ := ready hl hu ha hb hK hRX h
  unfold K16.T2up
  have hh : ∀ L, KS.IsPiece .ring L → (K16.RIn lo hi L ∧ a ≤ KS.valT L) →
      KS.valT L ≤ 1000 ∨ (1000:ℤ) = 1000000000 :=
    fun _ hp hr => Or.inl (upper_ring hK hp (le_trans hr.1.2 (by omega)))
  exact jp_of_jv hJ (List.Forall₂.cons (rel_ring hK (by norm_num)
    (fun _ _ hP _ => hP.1) (fun _ _ hP => Or.inl hP.2) hh)
    (List.Forall₂.cons (rel_seq _) List.Forall₂.nil))

theorem parts {f : ℕ → ℕ → Bool}
    (h0 : f 0 1 = false) (h1 : f 1 7 = false) (h7 : f 7 28 = false)
    (h28 : f 28 49 = false) (h49 : f 49 70 = false) (h70 : f 70 91 = false) :
    Cov 91 f := by
  intro i hi
  by_cases b1 : i < 1
  · exact ⟨0,1,by omega,by omega,h0⟩
  by_cases b7 : i < 7
  · exact ⟨1,7,by omega,by omega,h1⟩
  by_cases b28 : i < 28
  · exact ⟨7,28,by omega,by omega,h7⟩
  by_cases b49 : i < 49
  · exact ⟨28,49,by omega,by omega,h28⟩
  by_cases b70 : i < 70
  · exact ⟨49,70,by omega,by omega,h49⟩
  exact ⟨70,91,by omega,by omega,h70⟩

end SuperpermLowerBounds.Seven.Djokovic
