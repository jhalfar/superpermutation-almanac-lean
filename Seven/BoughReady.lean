import Seven.BoughSound
import Seven.BoughGate

namespace SuperpermLowerBounds.Seven.ShortA
open J15 Paid

theorem twig_eq (a b h l u : Nat) :
    twigA a b h l u = tiltedA a b h l u jobs := by
  funext x y
  simp only [twigA,tiltedA,jobs,SeedJ16.Bough.search_eq,SeedJ16.PriceA.search_eq]

theorem twig (h8 : Cov 91 (twigA 17 25 66 8 8)) (h9 : Cov 91 (twigA 10 15 40 9 15))
    (hT : KS.TableT) (hK : K16.TheoremK16) (hRX : LimitedRX) : K16.T2win 8 15 := by
  rw [twig_eq] at h8 h9
  exact tiltedSplit hT hK hRX (fullTable hT) Seeds7.audit h8 h9

end SuperpermLowerBounds.Seven.ShortA
