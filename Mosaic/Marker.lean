import Triad.Almanac

/- Insert a new marker once per distinct old permutation. -/
namespace Barrier.Effective.Marker
open SuperpermutationUpperBound
open Finset
open scoped Classical
variable {α : Type} {n : ℕ}

def agrees (n : ℕ) (u w : List α) :=
  ∀ a b, a++b=u → a.length≤n → ∃ t, a++t=w

theorem cons_agrees {w y : List α} (x : α) (h : agrees n w y) :
    agrees n (x::w) (x::y) := by
  intro a b e r
  cases a
  · exact ⟨_,rfl⟩
  rename_i a t
  obtain ⟨rfl,z⟩ := List.cons.inj e
  have k : t.length≤n := by simpa using Nat.le_of_succ_le r
  obtain ⟨u,v⟩ := h t b z k
  exact ⟨u,by rw [List.cons_append,v]⟩

theorem front_agrees {w y : List α} (z : α) (v : List α)
    (h : w.take n = y) :
    agrees n w (y++z::v) := by
  intro a b e r
  subst w
  rw [← h,List.take_append,List.take_of_length_le r,List.append_assoc]
  exact ⟨_,rfl⟩

theorem droppable {w q : List α} (x : α) (h : q <:+: x::w) (l : q.length=n)
    (g : q≠(x::w).take n) : q <:+: w := by
  obtain ⟨a,b,e⟩ := h
  cases a
  · simp only [List.nil_append] at e
    apply False.elim
    apply g
    rw [← e,← l,List.take_left]
  rename_i y t
  exact ⟨t,b,(List.cons.inj e).2⟩

def covered (n : ℕ) (u : List α) (T : Finset (List α)) :=
  ∀ p ∈ T, p.length=n ∧ p <:+: u

def paid (z : α) (n : ℕ) (u : List α) (T : Finset (List α)) :=
  ∃ w, agrees n u w ∧ (∀ p ∈ T, p++z::p <:+: w) ∧ w.length≤u.length+(n+1)*T.card

theorem expand (z : α) (a : 0<n) (u : List α) (T : Finset (List α))
    (ok : covered n u T) : paid z n u T := by
  induction u generalizing T
  · have e : T=∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨l,r⟩ := ok q hq
      have := r.length_le
      simp only [List.length_nil] at this
      omega
    subst T
    exact ⟨[],fun p b h _ => ⟨b,h⟩,by simp,by simp⟩
  rename_i x r ih
  let p := (x::r).take n
  by_cases b : p ∈ T
  · have c : covered n r (T.erase p) := by
      intro q h
      obtain ⟨d,k⟩ := mem_erase.mp h
      obtain ⟨l,e⟩ := ok q k
      exact ⟨l,droppable x e l d⟩
    obtain ⟨w,m,v,g⟩ := ih _ c
    have l := (ok _ b).1
    have f := cons_agrees x m
    refine ⟨p++z::x::w,front_agrees z (x::w) rfl,?_,?_⟩
    · intro q h
      by_cases d : q=p
      · subst q
        obtain ⟨t,t0⟩ := f p ((x::r).drop n) (List.take_append_drop _ _) l.le
        exact ⟨[],t,by simp [List.append_assoc,t0]⟩
      have t := v q (mem_erase.mpr ⟨d,h⟩)
      exact t.trans ⟨p++[z,x],[],by simp [List.append_assoc]⟩
    have d := card_erase_add_one b
    have y : (n+1)*T.card=(n+1)*(T.erase p).card+(n+1) := by
      rw [← d,Nat.mul_add,Nat.mul_one]
    simp only [List.length_append,List.length_cons,l,y]
    omega
  have c : covered n r T := by
    intro q h
    obtain ⟨l,e⟩ := ok q h
    exact ⟨l,droppable x e l (fun d => b (by rw [d] at h; exact h))⟩
  obtain ⟨w,m,v,g⟩ := ih _ c
  refine ⟨x::w,cons_agrees x m,?_,?_⟩
  · intro q h
    exact (v q h).trans ⟨[x],[],by simp⟩
  simp only [List.length_cons]
  omega

theorem insert (a : 0<n) {d : ℕ} (u : HasSuperpermutationOfLengthAtMost n d) :
    HasSuperpermutationOfLengthAtMost (n+1) ((n+1).factorial + d) := by
  obtain ⟨w,ok,bound⟩ := u
  let t := (List.finRange n).map Fin.succ
  let T := t.permutations.toFinset
  have l : t.length=n := by simp [t]
  have c : covered n (w.map Fin.succ) T := by
    intro p h
    have e : p ∈ t.permutations := List.mem_toFinset.mp h
    refine ⟨(List.mem_permutations.mp e).length_eq.trans l,?_⟩
    unfold t at e
    rw [← List.map_permutations] at e
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
    exact (ok q ((isPermutation_iff_perm_finRange q).mpr (List.mem_permutations.mp hq))).map _
  obtain ⟨y,_,cov,g⟩ := expand 0 a _ _ c
  refine ⟨y,?_,?_⟩
  · intro p h
    have e : List.Perm p (0::t) := by
      simpa only [List.finRange_succ,t] using (isPermutation_iff_perm_finRange p).mp h
    obtain ⟨v,z,rfl⟩ := List.mem_iff_append.mp (e.mem_iff.mpr List.mem_cons_self)
    have b := (List.perm_middle.symm.trans e).cons_inv
    have r : z++v ∈ T := List.mem_toFinset.mpr (List.mem_permutations.mpr (List.perm_append_comm.trans b))
    exact List.IsInfix.trans ⟨z,v,by simp [List.append_assoc]⟩ (cov _ r)
  have size : T.card ≤ n.factorial := by
    have a1 := List.toFinset_card_le t.permutations
    rw [List.length_permutations,l] at a1
    exact a1
  rw [List.length_map] at g
  rw [Nat.factorial_succ, Nat.add_comm _ d]
  exact g.trans (Nat.add_le_add bound (Nat.mul_le_mul_left _ size))

end Barrier.Effective.Marker
