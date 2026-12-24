-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.PrintFilm

/-! Unbounded ternary streams, so that each digit map is injective
before imposing the lengths of the physical fields. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096

def signCode (_p : Phase) (old : Stream) (s : Signature) : Stream := fun i =>
  if i=0 then s.lamp
  else if (i-1)%11=10 then old ((i-1)/11)
  else if (i-1)%11%2=0 then trits s.count (5*((i-1)/11)+(i-1)%11/2)
  else trits s.terminal (5*((i-1)/11)+(i-1)%11/2)

theorem sign_inj (p : Phase) (x y : Stream) (u v : Signature)
    (e : signCode p x u=signCode p y v) : x=y ∧ u=v := by
  obtain ⟨a,b,l⟩ := u
  obtain ⟨c,d,k⟩ := v
  have eq (i : ℕ) : x i=y i := by
    have t := congrFun e (11*i+10+1)
    simpa only [signCode,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      show (11*i+10)%11=10 by omega,ite_true,show (11*i+10)/11=i by omega] using t
  have count (i : ℕ) : trits a i=trits c i := by
    have t := congrFun e (11*(i/5)+2*(i%5)+1)
    set z := 11*(i/5)+2*(i%5)
    have rz : z%11=2*(i%5) := by omega
    simpa only [signCode,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      ite_eq_right (show z%11≠10 by omega),ite_eq_left (show z%11%2=0 by omega),
      show 5*(z/11)+z%11/2=i by omega] using t
  have terminal (i : ℕ) : trits b i=trits d i := by
    have t := congrFun e (11*(i/5)+2*(i%5)+1+1)
    set z := 11*(i/5)+2*(i%5)+1
    have rz : z%11=2*(i%5)+1 := by omega
    simpa only [signCode,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      ite_eq_right (show z%11≠10 by omega),ite_eq_right (show z%11%2≠0 by omega),
      show 5*(z/11)+z%11/2=i by omega] using t
  have h : l=k := congrFun e 0
  exact ⟨funext eq,by rw [h,trits_inj (funext count),trits_inj (funext terminal)]⟩

def sigWidth (n : ℕ) := 11*((n+4)/5)+1

theorem sign_fits {p : Phase} {x : Stream} {s : Signature} {n : ℕ}
    (h : short x ((n+4)/5)) (a : s.count<3^n) (b : s.terminal<3^n) :
    short (signCode p x s) (sigWidth n) := by
  intro i l
  unfold sigWidth at l
  have t : n≤5*((i-1)/11)+(i-1)%11/2 := by omega
  simp only [signCode,ite_eq_right (show i≠0 by omega),h _ (by omega : (n+4)/5≤(i-1)/11),
    fits a _ t,fits b _ t,ite_self]

end
end Barrier.Lift.Wiring
