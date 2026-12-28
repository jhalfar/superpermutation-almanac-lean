import Seven.UpperWord
import Seven.ShortAReady
import Seven.TiltNormal
import Seven.SummitSound
import Seven.TiltAGate

namespace SuperpermLowerBounds.Seven.ShortA
open S PS J15 J16 Seeds7 T5901J T5901 Mixed Paid
set_option maxHeartbeats 3200000
variable {l u : Nat}

theorem charged (a b h : Nat) (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (cert : Audit)
    (prior : Earlier l) (f : Rim.Fence [headQ l u,pathQ] 46 89 1)
    (safe : Safe closedRow (staged [(0,l,u),(8,0,0)] rT2) (tiltRules a b h) 46 89 1 256 jobs)
    (cover : Cov 91 (tiltedA a b h l u jobs)) : K16.T2win l u := by
  have E : SeedFuseEv closedRow [(0,l,u),(8,0,0)] rT2 46 89 1 := by
    refine ⟨tiltRules a b h,256,jobs,true,safe,normalAny (u:=u) cert prior,?_⟩
    intro i hi
    obtain ⟨a,b,t,r,p⟩ := cover i hi
    unfold tiltedA at p
    rw [SeedJ16.PriceA.search_eq] at p
    exact ⟨a,b,t,r,Or.inr (Or.inr p)⟩
  have hJ : JV 7 ([(0,l,u),(8,0,0)].zip rT2.vcl) 46 89 1 := by
    exact_mod_cast runSeedFuse (R:=rT2) (specs:=[(0,l,u),(8,0,0)]) (V:=46) (bm:=1) hK
      (fun q _ => whole hT hK full (le_refl 89) q) f E
  unfold K16.T2win
  exact jp_of_jv hJ (.cons (rel_ring hK (le_refl 89)
    (fun _ _ hp _ => hp) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => Or.inr rfl)) (.cons (rel_seq _) .nil))

theorem tiltedSplit (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX)
    (full : J16.RX) (cert : Audit)
    (h8 : Cov 91 (tiltedA 17 25 66 8 8 jobs)) (h9 : Cov 91 (pricedA 9 15 jobs)) :
    K16.T2win 8 15 := by
  have none : Earlier 8 := by intro d p q; omega
  have low := charged 17 25 66 hT hK full cert none (Rim.first hK hRX 8 _ _) (by decide +kernel) h8
  have below : Earlier 9 := by
    intro d p q
    exact Rim.prev low p (by omega) _ _
  unfold pricedA at h9
  simp only [SeedJ16.PriceA.search_eq] at h9
  have high := window hT hK full cert below (Rim.later low le_rfl (by decide) 15 _ _)
    (by decide +kernel) h9
  exact Paid.contiguous low high

end SuperpermLowerBounds.Seven.ShortA
