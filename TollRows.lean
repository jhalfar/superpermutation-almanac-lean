import TollFast
import Omit
import Fast7.TurnSound
import Fast7.Proper

/- Geometric invariant used by the four successor lists. It is defined on
   the actual words, so no additional assertion about marks is needed. -/
namespace SuperpermLowerBounds.Seven.Ports.Toll
open Diagram
open PS (TRow Enc IsSeq holesT linksT)
open S (PermW WLink DoorEq)
open KS (RuleK codeF)
open K16 (tau2)

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ}
  {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}

def spells (ci nxt : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,i => ci i :: spells ci nxt n (nxt i)

theorem spells_more {n i c : ℕ} (h : c ∈ spells ci nxt n i) :
    c ∈ spells ci nxt (n+1) i := by
  induction n generalizing i
  · cases h
  rename_i n ih
  rw [spells] at h ⊢
  rcases List.mem_cons.mp h with e|e
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons.mpr (.inr (ih e))

theorem spelling (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) :
    spells ci nxt (R.length+1) (enc v) = (v::R).map (fun w => ci (enc w)) := by
  induction R generalizing v
  · rfl
  rename_i w R ih
  have p := List.isChain_cons_cons.mp door
  rw [spells,E.nxt_eq v w (perm v List.mem_cons_self) p.1,List.map_cons]
  exact congrArg (List.cons _) (ih (fun u hu => perm u (List.mem_cons_of_mem _ hu)) p.2)

theorem door_links {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) : List.IsChain (WLink 7 2) (v::R) := by
  induction R generalizing v
  · exact List.isChain_singleton _
  rename_i w R ih
  have p := List.isChain_cons_cons.mp door
  refine List.isChain_cons_cons.mpr ⟨?_,ih (fun u hu => perm u (List.mem_cons_of_mem _ hu)) p.2⟩
  have hw : w = tau2 7 v := p.1
  rw [hw]
  exact K16.wlink2_tau2 (by decide) (perm v List.mem_cons_self).2.1

def Own (enc : List ℕ → ℕ) (ci nxt : ℕ → ℕ) (prev : ℕ) (last : List ℕ)
    (used : Tape) : Prop :=
  ∀ c ∈ labels ci nxt (prev == 0) (enc last), ∃ w ∈ used, c = ci (enc w)

theorem target_labels (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) {allSix : Bool}
    (six : allSix = true → R.length = 5) {c : ℕ}
    (hc : c ∈ labels ci nxt allSix (enc v)) : ∃ w ∈ v::R, c = ci (enc w) := by
  cases allSix
  · exact ⟨v,List.mem_cons_self,List.mem_singleton.mp hc⟩
  have e := spelling E perm door
  rw [six rfl] at e
  change c ∈ spells ci nxt 6 (enc v) at hc
  rw [e] at hc
  obtain ⟨w,hw,g⟩ := List.mem_map.mp hc
  exact ⟨w,hw,g.symm⟩

theorem row_owns (E : Enc 7 enc ci nxt s3 s4 jl st)
    {v : List ℕ} {R used : Tape} (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R))
    (pw : List.Pairwise (fun a b => ¬ a ~r b) (v::R))
    (len : R.length ≤ 5) (incl : ∀ w ∈ v::R, w ∈ used) :
    Own enc ci nxt (7-2-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) used := by
  let ne := List.cons_ne_nil v R
  let last := (v::R).getLast ne
  have hl : last ∈ used := incl _ (List.getLast_mem ne)
  intro x hx
  by_cases a : 7-2-R.length = 0
  · have l : R.length = 5 := by omega
    have d : tau2 7 last = v := K16.tau2_getLast_row (by decide) ne perm
      (door_links perm door) pw (by simp [l])
    have e : nxt (enc last) = enc v := E.nxt_eq last v (perm last (List.getLast_mem ne)) d.symm
    rw [a] at hx
    change x ∈ ci (enc last) :: spells ci nxt 5 (nxt (enc last)) at hx
    rcases List.mem_cons.mp hx with g|g
    · exact ⟨last,hl,g⟩
    rw [e] at g
    have m : x ∈ labels ci nxt true (enc v) := by
      change x ∈ spells ci nxt 6 (enc v)
      exact spells_more g
    obtain ⟨w,hw,hc⟩ := target_labels E perm door (fun _ => l) m
    exact ⟨w,incl w hw,hc⟩
  simp only [labels,beq_iff_eq,a,↓reduceIte,List.mem_singleton] at hx
  exact ⟨last,hl,hx⟩

theorem must_six {m j : ℕ} (hj : j ≤ 5) (bit : m / 2^j % 2 = 1) (h : (m == 32) = true) :
    j = 5 := by
  have a := beq_iff_eq.mp h
  subst m
  have k : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd bit (by decide)

def Codes (enc : List ℕ → ℕ) (key : ℕ → ℕ) : Prop :=
  ∀ v, PermW 7 v → key (enc v) = S.code v

theorem realCodes : Codes (PS.encB 7) (fun i => (PS.permCodes 7 7).toArray[i]!) := by
  intro v hv
  exact PS.arr_get _ (PS.mem_perm (by decide) hv)

theorem meets (keys : Codes enc key) {u v : List ℕ} (hu : PermW 7 u) (hv : PermW 7 v)
    (hit : meet key (enc u) (enc v) = true) : WLink 7 3 u v := by
  unfold meet at hit
  rw [keys u hu,keys v hv] at hit
  exact wlink_of_ovlF (by decide) (by decide) (by decide) hu hv hit

private theorem avoid {b : Bool} (h : b = true → False) : (!b) = true := by
  cases b <;> simp_all

def Prior (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Prop :=
  PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+6) ∧
  ∀ d, lo ≤ d → d ≤ hi → P (s-1) (d+5) ≤ P s d

theorem established {P : ℕ → ℕ → ℕ} {s lo hi : ℕ} (before : Prior P s lo hi)
    {x : TRow} {L : List TRow} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool}
    (rule : RuleK 7 (codeF P s lo hi) fN fS cut 0 1 (6-x.2.length) 0 0 L) :
    Stable (x::L) := by
  have a := terminal L rule
  have b : codeF P s lo hi (linksT (x::L)) (x::L).length (holesT 7 (x::L)) = 1 := by
    simpa [linksT,PS.holesT_cons, Nat.add_comm] using a
  unfold codeF at b
  split at b
  · rename_i c
    simp [KS.kBad] at c
    exact fromEarlier before.1 before.2 c.1.1.1 c.1.1.2 c.1.2 c.2
  split_ifs at b <;> contradiction

end SuperpermLowerBounds.Seven.Ports.Toll
