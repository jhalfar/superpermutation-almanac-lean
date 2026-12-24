import Triad.SpellFamily

/-! Lift open paths by assigning one continued path to each port. At a row boundary the permutation of ports reorders the suffix paths. No extra rows are required to make the endpoints agree. -/

namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport

variable {α : Type} {r : Row α} {rs us : Rows α} {a : List α} {h m j : ℕ}

def Starts (a : List α) : Rows α → Prop
  | [] => True
  | r :: rs => r.head = a ∧ RowTrailCompatible r rs

theorem Starts.prepend (p : rs ≠ []) (i : RowTrailCompatible (rs.head p) rs.tail)
    (b : Starts (rs.getLast p).tail us) : Starts (rs.head p).head (rs++us) := by
  induction rs
  · contradiction
  rename_i x xs ih
  cases xs
  · cases us
    · exact ⟨rfl,trivial⟩
    rename_i y ys
    exact ⟨rfl,b.1.symm,b.2⟩
  rename_i y ys
  exact ⟨rfl,i.1,(ih (by simp) i.2 b).2⟩

theorem joinColumns {β : Type} (ls : List β) (f g : β → Rows α) :
    (ls.flatMap (fun x => f x ++ g x)).Perm (ls.flatMap f ++ ls.flatMap g) := by
  induction ls
  · exact .refl _
  rename_i x xs ih
  simp only [List.flatMap_cons, List.append_assoc]
  exact List.Perm.append_left _ ((List.Perm.append_left _ ih).trans
    (List.perm_append_comm_assoc _ _ _))

theorem scramble (p : Equiv.Perm (Fin j)) (t : Fin j → Rows α) :
    ((List.finRange j).flatMap (fun i => t (p i))).Perm ((List.finRange j).flatMap t) := by
  have e : ((List.finRange j).map p).Perm (List.finRange j) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map p.injective)
      (List.nodup_finRange _)).mpr ?_
    intro i
    exact ⟨fun _ => List.mem_finRange _,fun _ =>
      List.mem_map.mpr ⟨p.symm i,List.mem_finRange _,p.apply_symm_apply _⟩⟩
  have q := e.flatMap_right t
  rw [List.flatMap_map] at q
  exact q

def Routed (rs : Rows α) (j : ℕ) :=
  ∃ ts : List (Rows α), (∀ t ∈ ts, ∃ a, Starts a t) ∧ ts.flatten.Perm rs ∧ ts.length ≤ j

structure LiftPorts (m : ℕ) (z : α) (f : Row α → Rows α) (g : Row α → ℕ → Rows α) : Prop where
  size : 3 ≤ m
  shape : ∀ r : Row α, r.base.length = m →
    (r.visible = r.base.length ∨ r.visible = r.base.length-2) →
    (((List.finRange (m-1)).flatMap (fun i => g r i.val)).Perm (f r)) ∧
    ∀ j : Fin (m-1), ∀ us : Rows α,
      Starts (insertLetter r.tail z (portTarget r j.val)) us →
      Starts (insertLetter r.head z j.val) (g r j.val ++ us)

namespace LiftPorts
variable {f : Row α → Rows α} {g : Row α → ℕ → Rows α} {z : α}
    (lift : LiftPorts m z f g)
include lift

theorem tracks (s : Starts a rs) (ok : Normal m rs) :
    ∃ t : Fin (m-1) → Rows α, (∀ i, Starts (insertLetter a z i.val) (t i)) ∧
      ((List.finRange (m-1)).flatMap t).Perm (rs.flatMap f) := by
  induction rs generalizing a
  · exact ⟨fun _ => [],fun _ => trivial,by simp⟩
  rename_i x xs ih
  obtain ⟨rfl,comp⟩ := s
  have next : Starts x.tail xs := by
    cases xs
    · trivial
    exact ⟨comp.1.symm,comp.2⟩
  obtain ⟨t,i,p⟩ := ih next (fun _ w => ok _ (List.mem_cons_of_mem _ w))
  obtain ⟨l,k⟩ := ok _ List.mem_cons_self
  obtain ⟨w,v⟩ := lift.shape x l k
  let σ := portPerm m lift.size x
  refine ⟨fun j => g x j.val ++ t (σ j),?_,?_⟩
  · intro j
    apply v
    rw [← portPerm_val_eq_portTarget m lift.size x l j]
    exact i _
  rw [List.flatMap_cons]
  exact (joinColumns _ (fun j : Fin (m-1) => g x j.val) (fun j => t (σ j))).trans
    (w.append ((scramble σ t).trans p))

theorem row (s : Starts a rs) (ok : Normal m rs) : Routed (rs.flatMap f) (m-1) := by
  obtain ⟨t,i,p⟩ := lift.tracks s ok
  refine ⟨(List.finRange (m-1)).map t,?_,?_,by simp⟩
  · intro u e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact ⟨_,i j⟩
  have eq (b : List (Fin (m-1))) : (b.map t).flatten=b.flatMap t := by
    induction b
    · rfl
    rename_i c d ih
    simp [ih]
  rw [eq]
  exact p

end LiftPorts

namespace Routed
variable {i : ℕ}

theorem nil : Routed ([] : Rows α) 0 := ⟨[],by simp,List.Perm.refl _,le_rfl⟩
theorem mono (c : Routed rs i) (e : i≤j) : Routed rs j := by
  obtain ⟨ts,h,f,l⟩ := c
  exact ⟨_,h,f,l.trans e⟩

theorem perm (c : Routed rs i) (e : rs.Perm us) : Routed us i := by
  obtain ⟨ts,h,f,l⟩ := c
  exact ⟨_,h,f.trans e,l⟩

theorem append (c : Routed rs i) (b : Routed us j) : Routed (rs++us) (i+j) := by
  obtain ⟨ts,h,f,l⟩ := c
  obtain ⟨vs,q,a,w⟩ := b
  refine ⟨ts++vs,?_,by rw [List.flatten_append]; exact f.append a,by simp;omega⟩
  intro u e
  exact (List.mem_append.mp e).elim (h u) (q u)

theorem many {β : Type} (xs : List β) (f : β → Rows α)
    (step : ∀ x∈xs, Routed (f x) i) : Routed (xs.flatMap f) (xs.length*i) := by
  induction xs
  · simpa using (nil (α:=α))
  rename_i x xs ih
  rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact (step _ List.mem_cons_self).append (ih (fun y e => step y (List.mem_cons_of_mem _ e)))

theorem each (c : Routed rs j) (f : Row α → Rows α)
    (step : ∀ u : Rows α, (∃ a, Starts a u) → (∀ r ∈ u, r∈rs) → Routed (u.flatMap f) i) :
    Routed (rs.flatMap f) (j*i) := by
  obtain ⟨ts,h,e,l⟩ := c
  have d := many ts (fun u => u.flatMap f) (i:=i) (fun u w =>
    step u (h _ w) (fun _ a => e.mem_iff.mp (List.mem_flatten.mpr ⟨_,w,a⟩)))
  have eq : ts.flatMap (fun u => u.flatMap f)=ts.flatten.flatMap f := by
    clear e h l d
    induction ts
    · rfl
    rename_i a t ih
    simp [ih]
  rw [eq] at d
  exact (d.perm (e.flatMap_right f)).mono (Nat.mul_le_mul_right _ l)

theorem promote {f : Row α → Rows α} {g : Row α → ℕ → Rows α} {z : α}
    (c : Routed rs j) (p : LiftPorts m z f g) (ok : Normal m rs) :
    Routed (rs.flatMap f) (j*(m-1)) := by
  apply c.each
  rintro t ⟨a,d⟩ inc
  exact p.row d (fun _ q => ok _ (inc _ q))

theorem lift (c : Routed rs j) (z : α) (n : 3≤m) (ok : Normal m rs) :
    Routed (packingRows rs z) (j*(m-1)) := by
  apply c.promote (g:=fun r => portPath r z) (z:=z) _ ok
  refine ⟨n,?_⟩
  intro r len kind
  have v : 3 ≤ r.base.length := by omega
  constructor
  · have w := portPaths_flatten_perm r z (by omega)
    rw [len,← map_val_finRange,List.map_map] at w
    exact w
  intro k us hyp
  have kj : k.val < r.base.length - 1 := by rw [len]; exact k.isLt
  have p := portPath_nonempty r z k.val
  rw [← portPath_head z v kind kj]
  apply Starts.prepend p (portPath_internal r z k.val (by omega))
  rw [portPath_last_tail z v kind kj]
  exact hyp

theorem complete (c : Routed rs j) (z : α) (n : 3≤m) (ok : Normal m rs) :
    Routed (Completion.packingRows rs z) (j*(m-1)) := by
  apply c.promote (g:=fun r => Completion.portPath r z) (z:=z) _ ok
  refine ⟨n,?_⟩
  intro r len kind
  have v : 3 ≤ r.base.length := by omega
  constructor
  · have w := Completion.portPaths_flatten_perm z (by omega) kind
    rw [len,← map_val_finRange,List.map_map] at w
    exact w
  intro k us hyp
  have kj : k.val < r.base.length - 1 := by rw [len]; exact k.isLt
  have p := Completion.portPath_nonempty r z k.val
  rw [← Completion.portPath_head z v kind kj]
  apply Starts.prepend p (Completion.portPath_internal z k.val v kind)
  rw [Completion.portPath_last_tail z v kind kj]
  exact hyp

theorem one_cost (c : ∃ a, Starts a rs) (ok : sizes h rs) (l : 1≤h) :
    Spells rs (fee h rs+h) := by
  obtain ⟨_,u⟩ := c
  cases rs
  · exact ⟨[],by simp [Shows],Nat.zero_le _⟩
  rename_i r rs
  have a (t) (m : t∈r::rs) : 1≤t.visible ∧ t.base.length+1=h+3 := by
    obtain ⟨v,b⟩ := ok _ m
    exact ⟨v,by omega⟩
  have n : 4≤h+3 := by omega
  obtain ⟨len,w⟩ := rowTrail_spelling_spec n u.2 a
  refine ⟨_,w,?_⟩
  unfold fee
  rw [len,show h+3+1=h+4 by omega]
  omega

end Routed

theorem Closed.routed (c : Closed rs j) : Routed rs j := by
  obtain ⟨ts,d,e,g⟩ := c
  refine ⟨ts,?_,e,g⟩
  intro t m
  have p := d t m
  cases t
  · exact ⟨[],trivial⟩
  rename_i r u
  have cl := p.2
  change ∀ a∈(r::u).zip (rot (r::u) 1), a.1.Compatible a.2 at cl
  rw [rot_cons_one] at cl
  exact ⟨r.head,rfl,(loop ((rowTrailCompatible_loop_iff_zip _ _ _).mpr cl)).1⟩

end Barrier.Assemble

namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {rs : Rows α} {a : List α} {s z : α} {h j : ℕ}

theorem payPaths (l : 1≤h) (ts : List (Rows α)) (c : ∀ t∈ts, ∃ a, Starts a t)
  (ok : sizes h ts.flatten) : Spells ts.flatten (fee h ts.flatten + h*ts.length) := by
  induction ts
  · simpa [fee] using (Spells.nil (α:=α))
  rename_i t ts ih
  rw [List.flatten_cons] at ok ⊢
  have p := Routed.one_cost (c _ List.mem_cons_self)
    (fun r m => ok r (List.mem_append_left _ m)) l
  have q := ih (fun u m => c u (List.mem_cons_of_mem _ m))
    (fun r m => ok r (List.mem_append_right _ m))
  refine (p.append q).mono ?_
  rw [fee_append,List.length_cons,Nat.mul_succ]
  omega

theorem Routed.pay (c : Routed rs j) (l : 1≤h) (ok : sizes h rs) :
    Spells rs (fee h rs+h*j) := by
  obtain ⟨ts,d,e,g⟩ := c
  obtain ⟨x,v,b⟩ := payPaths l ts d (fun r m => ok _ (e.mem_iff.mp m))
  rw [fee_perm h e] at b
  exact ⟨_,v.transfer e.symm,b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _)⟩

theorem Routed.spell (c : Routed rs j) (b : BasedOn a s rs) (l : a.length=h+1)
    (size : 2≤h) (fresh : z∉a) (diff : z≠s) :
    Spells (Completion.packingRows rs z)
      (Cost.price h*rs.length+(rs.map Row.charge).sum+h^2*j) := by
  have ok : sizes h (Completion.packingRows rs z) := by
    intro r e
    obtain ⟨v,d⟩ := Completion.packingRows_valid b fresh diff _ e
    exact ⟨v.2.2.1,by omega⟩
  have w := (c.complete z (by omega) (normal b)).pay (by omega) ok
  rw [price_of_rows b z l,l,Nat.add_sub_cancel,show h*(j*h)=h^2*j by ring] at w
  exact w

end Barrier.Assemble
