-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Chunks
import Mathlib.Tactic.Abel

-- The braid has three record lanes and two pairwise sums.
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096

def trimmed (n : ℕ) (x : Fields) := ∀ i, n≤ i → x i=0

def visible (t : ℕ) (y z : Fields) :=
  trimmed 4 y ∧ trimmed 4 z ∧ y ((t+1)%4)=0 ∧
   ∀ i, i≠(t+1)%4 → i≠(t+2)%4 → z i=0

def braid (x y z : Fields) : Stream := fun i =>
  if i%13<8 then x (i%13%2) (4*(i/13)+i%13/2)
  else if i%13<11 then y (i%13-8) (i/13) - y 3 (i/13)
  else z (i%13-11) (i/13) + z (i%13-9) (i/13)

variable {x y z u v w : Fields} {n i t : ℕ}

theorem trimmed.sub (h : trimmed n x) (g : trimmed n y) : trimmed n (x-y) := by
  intro a l
  rw [Pi.sub_apply,h a l,g a l,sub_self]

theorem visible.sub (h : visible t y z) (g : visible t v w) : visible t (y-v) (z-w) := by
  refine ⟨trimmed.sub h.1 g.1,trimmed.sub h.2.1 g.2.1,?_,?_⟩
  · rw [Pi.sub_apply,h.2.2.1,g.2.2.1,sub_self]
  intro j a b
  rw [Pi.sub_apply,h.2.2.2 _ a b,g.2.2.2 _ a b,sub_self]

theorem braid_sub (x y z u v w : Fields) :
    braid x y z-braid u v w=braid (x-u) (y-v) (z-w) := by
  funext i
  simp only [braid,Pi.sub_apply]
  split_ifs <;> abel

theorem read_x (e : braid x y z=braid u v w) (a : ℕ) (l : a<2) : x a=u a := by
  funext i
  have t := congrFun e (13*(i/4) + 2*(i%4) + a)
  set p := 13*(i/4) + 2*(i%4) + a
  have h : p%13=2*(i%4)+a := by omega
  have u1 : p%13<8 := by omega
  have u2 : p%13%2=a := by omega
  have u3 : 4*(p/13)+p%13/2=i := by omega
  simpa only [braid,ite_eq_left u1,u2,u3] using t

theorem read_y (e : braid x y z=braid u v w) (a : ℕ) (l : a<4) :
    y a-y 3=v a-v 3 := by
  by_cases q : a=3
  · rw [q,sub_self,sub_self]
  funext i
  have t := congrFun e (13*i+a+8)
  set p := 13*i+a+8
  have r : p%13=a+8 := by omega
  simpa only [braid,ite_eq_right (show ¬ p%13<8 by omega),ite_eq_left (show p%13<11 by omega),
    show p%13-8=a by omega,show p/13=i by omega,Pi.sub_apply] using t

theorem read_z (e : braid x y z=braid u v w) (a : ℕ) (l : a<2) :
    z a+z (a+2)=w a+w (a+2) := by
  funext i
  have t := congrFun e (13*i+a+11)
  set p := 13*i+a+11
  have r : p%13=a+11 := by omega
  simpa only [braid,ite_eq_right (show ¬ p%13<8 by omega),ite_eq_right (show ¬ p%13<11 by omega),
    show p%13-11=a by omega,show p%13-9=a+2 by omega,show p/13=i by omega,Pi.add_apply] using t

theorem decode_z (a : visible t y z) (b : visible t v w) (e : braid x y z=braid u v w)
    (j : ℕ) (l : j<2) : z j=w j ∧ z (j+2)=w (j+2) := by
  have q := read_z e j l
  rcases (show (j≠(t+1)%4 ∧ j≠(t+2)%4) ∨ (j+2≠(t+1)%4 ∧ j+2≠(t+2)%4)
    from by omega) with h|h
  · have g := a.2.2.2 j h.1 h.2
    have d := b.2.2.2 j h.1 h.2
    rw [g,d,zero_add,zero_add] at q
    exact ⟨g.trans d.symm,q⟩
  have g := a.2.2.2 (j+2) h.1 h.2
  have d := b.2.2.2 (j+2) h.1 h.2
  rw [g,d,add_zero,add_zero] at q
  exact ⟨q,g.trans d.symm⟩

theorem unbraid (a : trimmed 2 x) (b : visible t y z)
    (c : trimmed 2 u) (d : visible t v w) (e : braid x y z=braid u v w) :
    x=u ∧ y=v ∧ z=w := by
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases h : i<2
    · exact read_x e _ h
    rw [a _ (by omega),c _ (by omega)]
  · have h := read_y e ((t+1)%4) (by omega)
    rw [b.2.2.1,d.2.2.1,zero_sub,zero_sub,neg_inj] at h
    funext i
    by_cases q : i<4
    · have r := read_y e _ q
      rw [h] at r
      exact sub_left_inj.mp r
    rw [b.1 _ (by omega),d.1 _ (by omega)]
  funext i
  by_cases q : i<2
  · exact (decode_z b d e _ q).1
  by_cases m : i<4
  · simpa only [Nat.sub_add_cancel (by omega : 2≤ i)] using
      (decode_z b d e (i-2) (by omega)).2
  rw [b.2.1 _ (by omega),d.2.1 _ (by omega)]

def braidAt (n m : ℕ) := 13*max ((n+3)/4) m

theorem short_braid {m : ℕ} (a : ∀ i, short (x i) n) (b : ∀ i, short (y i) m)
    (c : ∀ i, short (z i) m) : short (braid x y z) (braidAt n m) := by
  intro i l
  unfold braidAt at l
  have h : m ≤ i/13 := by omega
  unfold braid
  split
  · exact a _ _ (by omega)
  split
  · rw [b _ _ h,b _ _ h,sub_self]
  rw [c _ _ h,c _ _ h,zero_add]

def tailLanes (x : Fields) : Fields := fun i j => x i (j+4)

def unpacked (x y z : Fields) : Stream := fun i =>
  if i<8 then x (i%2) (i/2) else braid (tailLanes x) y z (i-8)

theorem tail_trim (h : trimmed 2 x) : trimmed 2 (tailLanes x) := by
  intro i l
  funext j
  rw [tailLanes,h _ l]
  rfl

theorem unpacked_sub (x y z u v w : Fields) :
    unpacked x y z-unpacked u v w=unpacked (x-u) (y-v) (z-w) := by
  have t : tailLanes (x-u)=tailLanes x-tailLanes u := rfl
  funext i
  simp only [unpacked,Pi.sub_apply,t,←braid_sub]
  split <;> rfl

theorem retrieve (a : trimmed 2 x) (b : visible t y z)
    (c : trimmed 2 u) (d : visible t v w) (e : unpacked x y z=unpacked u v w) :
    x=u ∧ y=v ∧ z=w := by
  have g : braid (tailLanes x) y z=braid (tailLanes u) v w := by
    funext j
    simpa only [unpacked,ite_eq_right (by omega : ¬ j+8<8),Nat.add_sub_cancel] using congrFun e (j+8)
  obtain ⟨r,s⟩ := unbraid (tail_trim a) b (tail_trim c) d g
  refine ⟨?_,s⟩
  funext i j
  by_cases k : i<2
  swap
  · rw [a _ (by omega),c _ (by omega)]
  by_cases l : j<4
  · simpa only [unpacked,ite_eq_left (show 2*j+i<8 by omega),show (2*j+i)%2=i by omega,
      show (2*j+i)/2=j by omega] using congrFun e (2*j+i)
  simpa only [tailLanes,Nat.sub_add_cancel (by omega : 4≤j)] using congrFun (congrFun r i) (j-4)

def spaceAt (n m : ℕ) := 8+13*max ((n-1)/4) m

theorem short_unpacked {m : ℕ} (a : ∀ i, short (x i) n) (b : ∀ i, short (y i) m)
    (c : ∀ i, short (z i) m) : short (unpacked x y z) (spaceAt n m) := by
  intro i l
  have u : ∀ i, short (tailLanes x i) (n-4) := by
    intro i j h
    exact a i _ (by omega)
  unfold spaceAt at l
  rw [unpacked,ite_eq_right (by omega : ¬i<8)]
  exact short_braid u b c _ (by unfold braidAt;omega)

-- The first two levels need 24 trits for the count, twelve for its
-- quadratic check and two beacons of four trits. The record lanes use
-- another 36. Move the other cells to the end of the first 112 places.
-- Level three has the first full field as well as that register, so
-- only the last eight places need to vanish there.
def reindex (i : ℕ) :=
  if i<112 then
    match i with
    | 53 => 81
    | 54 => 82
    | 66 => 83
    | 67 => 84
    | 72 => 94
    | 73 => 95
    | 74 => 96
    | 75 => 97
    | 76 => 107
    | 77 => 108
    | 78 => 109
    | 79 => 110
    | 81 => 53
    | 82 => 54
    | 83 => 66
    | 84 => 67
    | 85 => 105
    | 94 => 106
    | 95 => 73
    | 96 => 74
    | 97 => 75
    | 98 => 76
    | 99 => 77
    | 100 => 78
    | 101 => 79
    | 105 => 85
    | 106 => 72
    | 107 => 98
    | 108 => 99
    | 109 => 100
    | 110 => 101
    | k => k
  else i

def restore (i : ℕ) :=
  if i<112 then
    match i with
    | 53 => 81
    | 54 => 82
    | 66 => 83
    | 67 => 84
    | 72 => 106
    | 73 => 95
    | 74 => 96
    | 75 => 97
    | 76 => 98
    | 77 => 99
    | 78 => 100
    | 79 => 101
    | 81 => 53
    | 82 => 54
    | 83 => 66
    | 84 => 67
    | 85 => 105
    | 94 => 72
    | 95 => 73
    | 96 => 74
    | 97 => 75
    | 98 => 107
    | 99 => 108
    | 100 => 109
    | 101 => 110
    | 105 => 85
    | 106 => 94
    | 107 => 76
    | 108 => 77
    | 109 => 78
    | 110 => 79
    | k => k
  else i


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem reindex_twice (i : ℕ) : reindex (restore i)=i := by
  by_cases a : i<112
  · have e : ∀ i : Fin 112, reindex (restore i.val)=i.val := by decide
    exact e ⟨i,a⟩
  simp only [restore,ite_eq_right a,reindex]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem moved_cell (i : ℕ) (lo : 80 ≤ i) (hi : i<112) :
    8 ≤ reindex i ∧
      (let b := (reindex i-8)%13
       let h := (reindex i-8)/13
       let k := 4*h+b/2+4
       (b<8 ∧ (24≤k ∨ (k%4=3 ∧ 4≤k/4)) ∧ (104 ≤ i → 32 ≤ k ∧ k%4≠3)) ∨
       (b=12 ∧ 4≤h)) := by
  have e : ∀ i : Fin 112, 80 ≤ i.val →
      8 ≤ reindex i.val ∧
      (let b := (reindex i.val-8)%13
       let h := (reindex i.val-8)/13
       let k := 4*h+b/2+4
       (b<8 ∧ (24≤k ∨ (k%4=3 ∧ 4≤k/4)) ∧ (104 ≤ i.val → 32 ≤ k ∧ k%4≠3)) ∨
       (b=12 ∧ 4≤h)) := by decide
  exact e ⟨i,hi⟩ lo

def weave (x y z : Fields) : Stream := fun i => unpacked x y z (reindex i)

theorem weave_sub (x y z u v w : Fields) :
    weave x y z-weave u v w=weave (x-u) (y-v) (z-w) := by
  funext i
  exact congrFun (unpacked_sub x y z u v w) (reindex i)

theorem unweave (a : trimmed 2 x) (b : visible t y z)
    (c : trimmed 2 u) (d : visible t v w) (e : weave x y z=weave u v w) :
    x=u ∧ y=v ∧ z=w := by
  apply retrieve a b c d
  funext i
  simpa only [weave,reindex_twice] using congrFun e (restore i)

def packedSpace (j n m : ℕ) :=
  if j≤3 ∧ n≤36 ∧ m≤8 then (if j≤2 then 80 else 104)
  else max 112 (max (8+13*m) (3+13*((n-1)/4)))

theorem short_weave {m j r : ℕ} (a : ∀ i, short (x i) n) (b : ∀ i, short (y i) m)
    (c : ∀ i, short (z i) m) (room : packedSpace j n m ≤ r)
    (dark : r<112 → j≤3 → ∀ i k, (24≤k ∨ (k%4=3 ∧ 4≤k/4)) →
      (j=3 → 32 ≤ k ∧ k%4≠3) → x i k=0)
    (half : r<112 → j≤3 → ∀ i, 4 ≤ i → z 1 i+z 3 i=0) :
    short (weave x y z) r := by
  intro i l
  unfold packedSpace at room
  by_cases f : i<112
  · have w : j≤3 ∧ n≤36 ∧ m≤8 := by split at room <;> omega
    rw [ite_eq_left w] at room
    have lo : 80 ≤ i := by split at room <;> omega
    have big : j=3 → 104 ≤ i := by split at room <;> omega
    obtain ⟨p,g⟩ := moved_cell i lo f
    rw [weave,unpacked,ite_eq_right (not_lt.mpr p),braid]
    rcases g with ⟨s,t,v⟩|⟨s,t⟩
    · rw [ite_eq_left s,tailLanes]
      exact dark (by omega) w.1 _ _ t (fun h => v (big h))
    rw [s,ite_eq_right (by decide : ¬(12:ℕ)<8),ite_eq_right (by decide : ¬(12:ℕ)<11)]
    exact half (by omega) w.1 _ t
  have e : reindex i=i := by simp only [reindex,ite_eq_right f]
  -- The last row need only hold eight pulse entries after both
  -- shorter record streams have ended.
  have q : 8+13*m ≤ i ∧ 3+13*((n-1)/4) ≤ i := by split_ifs at room <;> omega
  have g : m ≤ (i-8)/13 := by omega
  rw [weave,e,unpacked,ite_eq_right (by omega : ¬i<8),braid]
  split
  · rw [tailLanes]
    exact a _ _ (by omega)
  split
  · rw [b _ _ g,b _ _ g,sub_self]
  rw [c _ _ g,c _ _ g,zero_add]

end
end Barrier.Lift.Wiring
