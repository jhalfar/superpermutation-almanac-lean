import FareReady
import SpliceGate
import Seven.FusePlan
import Seven.FullTable
import DualAudit

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 Mixed T5901 T5901J
open Paid (closedRow)
set_option maxHeartbeats 3200000

def NinePass : Prop :=
  Grade.seeds9 0 1 = false ∨ nine 0 1 = false ∨ nineFuse 0 1 = false

def UpperPass : Prop := ThreeCov 59 Grade.tail16 upper upperFuse

theorem afterEight (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX)
    (full : J16.RX) (cert : Seeds7.Audit) (e : Grade.Low 8 8)
    (n : NinePass) : Grade.Run 15 := by
  have E : SeedFuseEv closedRow Grade.spec9 Grade.tripleRules 52 82 2 :=
    ⟨Grade.tripleRules,256,[],true,by decide +kernel,Grade.guarded9 cert e,
      fun _ h => ⟨0,1,Nat.zero_le _,h,n⟩⟩
  have run9 : Grade.RunFrom (Grade.headQ 9 15) 9 :=
    runSeedFuse (specs:=Grade.spec9) (R:=Grade.tripleRules) (V:=52) (W:=82) (bm:=2)
      hK (fun q _ => Paid.whole hT hK full (by norm_num) q) (Grade.lift9 hRX e) E
  exact Grade.joinLow e (Grade.recover e Grade.sub9 run9)

theorem slice {f : ℕ → Bool} {i a b : ℕ} (hi : 16 ≤ i)
    (lo : a ≤ i-16) (up : i-16 < b)
    (h : ((List.range' a (b-a)).any fun t => f (t+16)) = false) : f i = false := by
  have m : i-16 ∈ List.range' a (b-a) := by
    rw [List.mem_range'_1]
    omega
  by_contra x
  have z : ((List.range' a (b-a)).any fun t => f (t+16)) = true :=
    List.any_eq_true.mpr ⟨_,m,by rw [Nat.sub_add_cancel hi]; simpa using x⟩
  rw [h] at z
  contradiction

theorem pick {i : ℕ} (a : 16 ≤ i) (b : i ≤ 74) (h : UpperPass) :
    Grade.rim16 i = false ∨ rim i = false ∨ rimFuse i = false := by
  obtain ⟨l,r,lo,up,x⟩ := h (i-16) (by omega)
  rcases x with old | ride | fuse
  · exact Or.inl (slice a lo up old)
  · exact Or.inr (Or.inl (slice a lo up ride))
  exact Or.inr (Or.inr (slice a lo up fuse))

theorem beyond (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (e : Grade.Run 15)
    {i : ℕ} (a : 16 ≤ i) (b : i ≤ 74) (rest : UpperPass) : Grade.Check i := by
  intro f
  have E : RimFuseEv closedRow (Grade.spec16 i) (Grade.rules i) 52 82 2 := by
    refine ⟨Grade.rules i,256,[],true,?_,?_⟩
    · rw [Grade.same16]
      exact Grade.safe16 i b
    rw [Grade.same16]
    exact fun _ h => ⟨0,1,Nat.zero_le _,h,pick a b rest⟩
  have run : Grade.RunFrom (Grade.first i) 16 :=
    runRimFuse hK (fun q _ => Paid.whole hT hK full (by norm_num) q) (Grade.lift16 a b e f) E
  exact Grade.recover (j:=16) e (Grade.sub16 a b) run

theorem mixed (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX) (full : J16.RX)
    (cert : Seeds7.Audit) (book : Audit) (h : Cov 91 fare) (n : NinePass) (rest : UpperPass) :
    Paid.Third := by
  rw [fare_eq] at h
  have e := eight hT hK hRX full cert book (EitherCov.ofNew h)
  have head := afterEight hT hK hRX full cert e n
  exact Grade.third hK hRX head (fun _ a b => beyond hT hK full head a b rest)

theorem t3mix (h : Cov 91 fare) (n : NinePass) (rest : UpperPass) :
    KS.TableT → K16.TheoremK16 → LimitedRX → Paid.Third := by
  intro hT hK hRX
  exact mixed hT hK hRX (fullTable hT) Seeds7.audit audit h n rest

theorem t3 (h : Cov 91 fare) (n : nine 0 1 = false) (rest : Cov 59 upper) :
    KS.TableT → K16.TheoremK16 → LimitedRX → Paid.Third := by
  apply t3mix h (Or.inr (Or.inl n))
  intro i hi
  obtain ⟨l,r,a,b,p⟩ := rest i hi
  exact ⟨l,r,a,b,Or.inr (Or.inl p)⟩

end SuperpermLowerBounds.Seven.Dual
