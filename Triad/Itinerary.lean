-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Complement
import Triad.OpenLift

/-! Keep the original open walks as a family of paths. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound

structure Leg (α : Type) where
  start : List α
  rows : List (Passage.Row α)
  stop : List α
  openEnd : Bool

variable {α : Type} {a : List α} {s : α} {L : Leg α} {ls : List (Leg α)}

def Leg.Legal (a : List α) (L : Leg α) :=
  L.start.Perm a ∧ Passage.Walk L.start L.rows L.stop ∧ (L.openEnd=false → L.stop=L.start)

def events (ls : List (Leg α)) := ls.flatMap Leg.rows
def unjoined (ls : List (Leg α)) := (ls.map (fun L => L.openEnd.toNat)).sum

theorem event_base (g : lawful a s) (h : ∀ L∈ls, L.Legal a) :
    BasedOn a s ((events ls).map (emitRow s)) := by
  intro t m
  obtain ⟨x,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨L,v,w⟩ := List.mem_flatMap.mp y
  obtain ⟨u,p,_⟩ := h L v
  exact walk_base p g u _ (List.mem_map_of_mem w)

theorem event_bill (g : lawful a s) (h : ∀ L∈ls, L.Legal a) :
    tax ((events ls).map (emitRow s))=((events ls).map Prod.snd).sum := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    obtain ⟨e,p,_⟩ := h _ List.mem_cons_self
    rw [show events (L::ls)=L.rows++events ls from List.flatMap_cons,List.map_append,List.map_append,
      tax_append,List.sum_append,walk_bill p (by rw [e.length_eq];exact g.1),
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem Chain.starts {u v : List α} {r : Rows α} (e : Chain u r v) : Starts u r := by
  induction e
  · trivial
  rename_i v t r g ih
  cases t
  · exact ⟨rfl,trivial⟩
  exact ⟨rfl,ih.1.symm,ih.2⟩

theorem route_events (s : α) (h : ∀ L∈ls, L.Legal a) :
    Routed ((events ls).map (emitRow s)) ls.length := by
  induction ls
  · exact Routed.nil
  rename_i L ls ih
  rw [show events (L::ls)=L.rows++events ls from List.flatMap_cons,List.map_append,
     List.length_cons,Nat.add_comm]
  apply Routed.append (i:=1) _ (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
  let t := L.rows.map (emitRow s)
  refine ⟨[t],?_,by simp [t],le_rfl⟩
  intro u m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨_,(walk_chain s (h L List.mem_cons_self).2.1).starts⟩

end Barrier.Assemble
