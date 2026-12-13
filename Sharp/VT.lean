import Sharp.Orientation

open Finset

namespace TwoErasures

namespace Deletion

variable {α β : Type}

def Lost (x y : List α) : Prop :=
  ∃ (l r : List α) (a : α), x=l ++ a::r ∧ y=l++r

def adj (f : α → α → β) : List α → List β
  | [] => []
  | [_] => []
  | a::b::t => f a b :: adj f (b::t)

theorem adj_length (f : α → α → β) (x : List α) : (adj f x).length=x.length-1 := by
  induction x
  · rfl
  rename_i a t ih
  cases t
  · rfl
  · simp [adj,ih]

theorem Lost.cons {x y : List α} (e : Lost x y) (a : α) : Lost (a::x) (a::y) := by
  obtain ⟨l,r,c,rfl,rfl⟩ := e
  exact ⟨a::l,r,c,rfl,rfl⟩

theorem adj_lost_split (f : α → α → β) (u : α)
    (l : List α) (a : α) (r : List α)
    (e : ∀ i ∈ u::l, ∀ b ∈ r, f i b=f i a ∨ f i b=f a b) :
    Lost (adj f (u::l++a::r)) (adj f (u::l++r)) := by
  induction l generalizing u
  · cases r
    · exact ⟨[],[],f u a,rfl,rfl⟩
    rename_i b t
    simp only [List.cons_append,List.nil_append,adj]
    rcases e u (by simp) b (by simp) with h|h
    · exact ⟨[f u a],adj f (b::t),f a b,rfl,by rw [h]; rfl⟩
    · exact ⟨[],(f a b)::adj f (b::t),f u a,rfl,by rw [h]; rfl⟩
  · rename_i b t ih
    simp only [List.cons_append,adj]
    apply Lost.cons
    exact ih b (fun i hi => e i (List.mem_cons_of_mem u hi))

theorem adj_lost (f : α → α → β) (l : List α) (a : α) (r : List α)
    (ne : 0<(l++r).length)
    (e : ∀ i ∈ l, ∀ b ∈ r, f i b=f i a ∨ f i b=f a b) :
    Lost (adj f (l++a::r)) (adj f (l++r)) := by
  cases l
  · cases r
    · simp at ne
    · rename_i b t
      exact ⟨[],adj f (b::t),f a b,rfl,rfl⟩
  · exact adj_lost_split f _ _ _ _ e

def ones (l : List Bool) := (l.map Bool.toNat).sum

@[simp] theorem ones_nil : ones [] = 0 := rfl

@[simp] theorem ones_cons (b : Bool) (x) : ones (b::x) = b.toNat + ones x := by
  simp [ones]

@[simp] theorem ones_add (a b) : ones (a++b)=ones a+ones b := by
  simp [ones]

theorem ones_le (x : List Bool) : ones x ≤ x.length := by
  induction x
  · decide
  · rename_i b t ih
    cases b <;> simp <;> omega

def weight : List Bool → ℕ
  | [] => 0
  | a::r => ones (a::r) + weight r

def delta (l : List Bool) (a : Bool) (r : List Bool) := (l.length+1)*a.toNat + ones r

theorem inserted (l : List Bool) (a : Bool) (r : List Bool) :
    weight (l++a::r) = weight (l++r)+delta l a r := by
  induction l
  · simp [delta,weight,add_comm]
  · rename_i b l ih
    simp only [List.cons_append,weight,ones_cons,ones_add,ih]
    unfold delta
    simp only [List.length_cons]
    ring

theorem delta_le (l : List Bool) (a : Bool) (r : List Bool) :
    delta l a r ≤ (l++r).length+1 := by
  have := ones_le r
  cases a <;> simp [delta] <;> omega

theorem slide (l m r : List Bool) (b : Bool)
    (e : delta l b (m++r)=delta (l++m) b r) : b::m=m++[b] := by
  induction m
  · rfl
  rename_i a t ih
  have same : a=b := by
    have := ones_le t
    cases a <;> cases b <;> simp [delta] at e ⊢ <;> omega
  have inner : delta l b (t++r)=delta (l++t) b r := by
    subst a
    cases b <;> simp [delta] at e ⊢ <;> omega
  simpa [same] using congrArg (List.cons b) (ih inner)

theorem binary_uniqueness {x y z : List Bool} {n : ℕ}
    (hx : Lost x z) (hy : Lost y z) (size : z.length+1<n)
    (cc : (ones x:ZMod 2)=↑(ones y)) (ww : (weight x:ZMod n)=↑(weight y)) :
    x=y := by
  obtain ⟨l,r,a,rfl,rfl⟩ := hx
  obtain ⟨u,v,b,rfl,e⟩ := hy
  have digit : a=b := by
    have c := congrArg ones e
    simp only [ones_add,ones_cons] at cc c
    rw [ZMod.natCast_eq_natCast_iff] at cc
    unfold Nat.ModEq at cc
    cases a <;> cases b <;> simp at cc ⊢ <;> omega
  subst b
  rw [inserted,inserted,e,Nat.cast_add,Nat.cast_add,add_right_inj] at ww
  have d := (ZMod.natCast_eq_natCast_iff ..).mp ww
  have equal := d.eq_of_lt_of_lt ((delta_le ..).trans_lt size) ((delta_le ..).trans_lt (by rwa [←e]))
  rcases List.append_eq_append_iff.mp e with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · have sh := congrArg (fun w => l ++ w ++ v) (slide l m v a equal)
    simpa using sh
  · have sh := congrArg (fun w => u ++ w ++ r) (slide u m r a equal.symm)
    simpa using sh.symm

def cmp (a b : ℕ) : Bool := decide (a ≤ b)

theorem cmp_chain (a b d : ℕ) {c : Bool} (h : cmp a b=c) (e : cmp b d=c) :
    cmp a d=c := by
  cases c <;> simp [cmp] at * <;> omega

theorem cmp_total (a b d : ℕ) : cmp a d=cmp a b ∨ cmp a d=cmp b d := by
  by_cases h : cmp a b=cmp b d
  · exact Or.inr (cmp_chain _ _ _ h rfl)
  · cases e : cmp a b <;> cases f : cmp b d <;> cases g : cmp a d <;> simp_all

theorem adj_cons_tail (f : α → α → β) (a : α) (m) :
    (adj f (a::m)).tail=adj f m := by
  cases m <;> rfl

theorem adj_cancel {f : α → α → β} {m r : List α} (l : List α)
    (e : adj f (l++m)=adj f (l++r)) : adj f m=adj f r := by
  induction l
  · exact e
  · rename_i a t ih
    apply ih
    simpa [adj_cons_tail] using congrArg List.tail e

theorem chain_ends (a b : ℕ) (m r : List ℕ) (c : Bool)
    (e : c::adj cmp (a::m++r)=adj cmp (a::m++b::r)) :
    cmp a b=c ∧ ∀ x∈m, cmp a x=c ∧ cmp x b=c := by
  induction m generalizing a c
  · simp [adj] at e ⊢
    exact e.1.symm
  · rename_i x t ih
    simp only [List.cons_append,adj,List.cons.injEq] at e
    obtain ⟨eq,each⟩ := ih x _ e.2
    rw [e.1]
    refine ⟨cmp_chain a x b rfl eq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h|h
    · exact h.symm ▸ ⟨rfl,eq⟩
    exact ⟨cmp_chain _ _ _ rfl (each y h).1,(each y h).2⟩

theorem cmp_back {a b : ℕ} (e : cmp a b=cmp b a) : a=b := by
  unfold cmp at e
  by_cases h : a≤b <;> simp [h] at e <;> omega

theorem common_sig (a : ℕ) (l m r : List ℕ)
    (e : adj cmp (l++a::(m++r))=adj cmp (l++m++a::r)) :
    l++a::(m++r)=l++m++a::r := by
  rw [List.append_assoc] at e ⊢
  have same := adj_cancel l e
  suffices h : m=List.replicate m.length a by
    have swap : a::m=m++[a] := by rw [h,←List.replicate_succ,List.replicate_succ']
    simpa using congrArg (fun w => l ++ w ++ r) swap
  apply List.eq_replicate_of_mem
  cases m
  · simp
  rename_i b m
  obtain ⟨eq,each⟩ := chain_ends b a m r (cmp a b) same
  have h := cmp_back eq
  subst b
  intro y hy
  rcases List.mem_cons.mp hy with first|other
  · exact first
  · exact cmp_back ((each y other).2.trans (each y other).1.symm)

theorem Lost.project {x z : List ℕ} (e : Lost x z) (ne : 0<z.length) :
    Lost (adj cmp x) (adj cmp z) := by
  obtain ⟨l,r,a,rfl,rfl⟩ := e
  exact adj_lost cmp l a r ne (fun i _ b _ => cmp_total i a b)

theorem Lost.len {x z : List α} (e : Lost x z) : x.length=z.length+1 := by
  obtain ⟨l,r,a,rfl,rfl⟩ := e
  simp [add_assoc]

def sig (n q : ℕ) (x : List ℕ) : ZMod q × ZMod 2 × ZMod n :=
  (↑x.sum,↑(ones (adj cmp x)),↑(weight (adj cmp x)))

def Limited (q : ℕ) (x : List ℕ) := ∀ i∈x, i<q

theorem vt {x y z : List ℕ} {n q : ℕ}
    (hx : Lost x z) (hy : Lost y z) (size : z.length<n)
    (bx : Limited q x) (byy : Limited q y)
    (e : sig n q x=sig n q y) : x=y := by
  simp only [sig,Prod.mk.injEq] at e
  have same : adj cmp x=adj cmp y := by
    by_cases ne : 0<z.length
    · apply binary_uniqueness (hx.project ne) (hy.project ne) _ e.2.1 e.2.2
      rw [adj_length]
      omega
    · have h := hx.len
      have j := hy.len
      exact (List.eq_nil_of_length_eq_zero (by rw [adj_length]; omega)).trans
        (List.eq_nil_of_length_eq_zero (by rw [adj_length]; omega)).symm
  obtain ⟨l,r,a,rfl,rfl⟩ := hx
  obtain ⟨u,v,b,rfl,eq⟩ := hy
  have val := e.1
  have s := congrArg List.sum eq
  simp only [List.sum_cons,List.sum_append] at val s
  rw [add_left_comm,add_left_comm u.sum,s,Nat.cast_add a,Nat.cast_add b,add_left_inj] at val
  have ab := ((ZMod.natCast_eq_natCast_iff ..).mp val).eq_of_lt_of_lt
    (bx a (by simp)) (byy b (by simp))
  subst b
  rcases List.append_eq_append_iff.mp eq with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact common_sig a l m v same
  · exact (common_sig a u m r same.symm).symm
#print axioms TwoErasures.Deletion.vt
end Deletion
end TwoErasures
