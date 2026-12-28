import Seven.ShortANormal
import Seven.Rings
import Seven.TripleGuard
import Seven.TripleTests
import Seven.FusePlan
import Seven.FuseScalar
import Seven.RideScalar
import Seven.WindowUnion
import Seven.PriceASound
import Seven.PriceAGate

namespace SuperpermLowerBounds.Seven.ShortA
open S PS J15 J16 Seeds7
set_option maxHeartbeats 3200000
variable {l u : Nat}

open T5901J T5901 Mixed Paid

def trial (lo hi : Nat) (gs : List (Nat × Nat × Nat)) : Nat → Nat → Bool :=
  SeedJ16.Fuse.jSearch D16tab closedRow [(0,lo,hi),(8,0,0)]
    seedRules 46 89 1 256 gs true

abbrev jobs : List (Nat × Nat × Nat) := [(1,4,13),(1,9,7)]

theorem window (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) (cert : Audit)
    (prior : Earlier l) (f : Rim.Fence [headQ l u,pathQ] 46 89 1)
    (safe : Safe closedRow (staged [(0,l,u),(8,0,0)] rT2) seedRules 46 89 1 256 jobs)
    (h : Cov 91 (trial l u jobs)) : K16.T2win l u := by
  have E : SeedFuseEv closedRow [(0,l,u),(8,0,0)] rT2 46 89 1 := by
    refine ⟨seedRules,256,jobs,true,safe,normal (u:=u) cert prior,?_⟩
    intro i hi
    obtain ⟨a,b,t,r,p⟩ := h i hi
    exact ⟨a,b,t,r,Or.inr (Or.inr p)⟩
  have hJ : JV 7 ([(0,l,u),(8,0,0)].zip rT2.vcl) 46 89 1 := by
    exact_mod_cast runSeedFuse (R:=rT2) (specs:=[(0,l,u),(8,0,0)]) (V:=46) (bm:=1) hK
      (fun q _ => whole hT hK full (le_refl 89) q) f E
  unfold K16.T2win
  exact jp_of_jv hJ (.cons (rel_ring hK (le_refl 89)
    (fun _ _ hp _ => hp) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => Or.inr rfl)) (.cons (rel_seq _) .nil))

end SuperpermLowerBounds.Seven.ShortA
