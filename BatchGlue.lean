import SplitClass
import BatchRun
namespace SuperpermLowerBounds.Seven.Ports.Bulk
open Diagram

variable {C : Scale} {caps : List (List Nat)} {s lo hi q cap fuel ds nt a step v w j : Nat}

theorem runBatch_at {code : Array Line}
    (h : runBatch code fuel ds nt a step v w = false)
    (l : v ≤ j) (r : j < w) :
    launch code true fuel ds nt (a+step*j) (a+step*j+1) = false := by
  unfold runBatch at h
  exact KS.par_false h j l r

theorem batch_at (h : residueBatch C caps s lo hi q cap fuel ds nt a step v w = false)
    (l : v ≤ j) (r : j < w) :
    peak C caps s lo hi true q cap fuel ds nt (a+step*j) (a+step*j+1) = false := by
  simp only [residueBatch,peak] at h ⊢
  split at h
  · rename_i good
    rw [ite_eq_left good]
    exact runBatch_at h l r
  contradiction

theorem batch_piece (h : residueBatch C caps s lo hi q cap fuel ds nt 0 1 v w = false) :
    Piece C caps s lo hi fuel ds nt v w := by
  intro t l r
  have one := peak_part (batch_at h l r)
  apply one t <;> omega

theorem batch_refine {m : Nat} (hn : 0 < nt) (hm : 0 < m)
    (h : residueBatch C caps s lo hi q cap fuel ds (nt*m) a nt 0 m = false) :
    Piece C caps s lo hi fuel ds nt a (a+1) :=
  peak_refine (q:=q) (cap:=cap) hn hm fun _ r => batch_at h (Nat.zero_le _) r

end SuperpermLowerBounds.Seven.Ports.Bulk
