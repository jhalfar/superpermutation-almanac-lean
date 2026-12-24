-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Itinerary
import Triad.WidthSixteen

/-! Finite reduction all the way from disjoint literal walks to a word.
Open paths are lifted without additions. The missing orders use charts. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat Cost
variable {α : Type}

def Different (r t : Passage.Row α) := ¬List.IsRotated r.1 t.1

structure Stats where
  U : ℕ
  E : ℕ
  W : ℕ
  V : ℕ

def volume (k : ℕ) := (k-1).factorial

structure Report (a : List α) (ls : List (Leg α)) (y : Stats) (c : ℕ) : Prop where
  legal : ∀ L∈ls, L.Legal a
  once : (events ls).Pairwise Different
  openCount : unjoined ls ≤ y.E
  mass : (a.length-1)*y.V ≤ (events ls).length+(a.length-1)*(y.W+2*y.E)
  miss : volume a.length ≤ y.U+2*(a.length-1)*y.E+(a.length-1)*y.V
  rare : a.length^3*(y.U+a.length*y.E) ≤ c*volume a.length
  first : a.length^2*y.W ≤ c*volume a.length
  pieces : a.length^2*ls.length ≤ a.length^2*y.E+y.W
  charge : ((events ls).map Prod.snd).sum ≤ 2*y.V+2*y.W

variable {a : List α} {s : α} {ls : List (Leg α)} {y : Stats} {c : ℕ}

theorem Report.seed (g : lawful a s) (r : Report a ls y c) (l : 23≤a.length) :
    ∃ t rs ds, Seed a s rs ds t ∧ Records t a.length c 2 := by
  let R := (events ls).map (emitRow s)
  have b := event_base g r.legal
  have d : DistinctBlocks R := by
    rw [DistinctBlocks,List.pairwise_map]
    exact r.once.imp (fun h eq => h (cyclic_rotated eq))
  obtain ⟨D,u,p,e⟩ := complement g b d
  let z : Totals := ⟨volume a.length,y.U,y.E,y.W,y.V,R.length,D.length,ls.length,0,tax R⟩
  refine ⟨z,R,D,⟨l,rfl,rfl,rfl,rfl,route_events s r.legal,b,u,e⟩,
    ⟨by omega,p,?_,r.miss,r.rare,r.first,r.pieces,rfl,?_⟩⟩
  · simpa only [z,R,List.length_map] using r.mass
  apply le_trans (event_bill g r.legal).le
  exact r.charge.trans (Nat.le_add_right _ _)

variable {n : ℕ} {a' xs ys : Word n} {s' t z : Fin n} {L : List (Leg (Fin n))}

theorem via_walks (nval : n=(ys++(xs++a')).length+3)
    (r : Report a' L y c) (size : 23≤a'.length)
    (floor : Fresh a' s' ((t::ys)++xs)) (last : Last (ys++(xs++a')) t s' z)
    (slots : xs.length=16) (tail : ys.length≤3) (even : a'.length%4=0) :
    HasSuperpermutationOfLengthAtMost n (envelope n (error c 2)) := by
  have g : lawful a' s' :=
    ⟨floor.enough,floor.plain.of_append_right,fun m => floor.apart (List.mem_append_right _ m)⟩
  obtain ⟨_,_,_,b,q⟩ := r.seed g size
  exact via_seed nval q b floor last slots tail even

end Barrier.Assemble
