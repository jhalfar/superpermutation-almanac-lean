import Triad.Heights
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! A cyclic ternary word is determined by its three possible boundary
crossings. A one-letter change that remains in the family is forced
at every good state. -/
namespace Triad.Cylinder
noncomputable section
open scoped Classical
variable {s : ℕ} [NeZero s] {w v : Tape s} {c : Color} {i j : Fin s}

def hit (c a b : Color) : Prop := a≠b ∧ (a=c ∨ b=up c)
instance (c a b : Color) : Decidable (hit c a b) := by unfold hit; infer_instance

def nxt (i : Fin s) : Fin s := if e : i.val+1<s then ⟨i.val+1,e⟩ else 0
def prv (i : Fin s) : Fin s := if e : 0<i.val then ⟨i.val-1, by omega⟩ else ⟨s-1, by omega⟩

def mark (w : Tape s) (c : Color) (i : Fin s) : Prop := hit c (w i) (w (nxt i))

def valid (w : Tape s) : Prop := ∀ c i j, mark w c i → mark w c j → i=j

def full (w : Tape s) : Prop := ∀ a, ∃ i, w i = a

def good (w : Tape s) (c : Color) : Prop :=
  full w ∧ ∃ i j, i ≠ j ∧ w i = c ∧ w j = c

@[simp] theorem prv_nxt (i : Fin s) : prv (nxt i) = i := by
  apply Fin.ext
  unfold nxt
  split <;> simp [prv]; omega

@[simp] theorem nxt_prv (i : Fin s) : nxt (prv i) = i := by
  apply Fin.ext
  unfold prv
  split <;> simp [nxt] <;> split_ifs <;> simp <;> omega

theorem hit.trans (a b d c : Color) : hit c a d → hit c a b ∨ hit c b d := by
  decide +revert

def arc (i j k : Fin s) : Prop :=
  (i≤k ∧ k<j) ∨ (j≤i ∧ (i≤k ∨ k<j))

theorem line {R : Color → Color → Prop} (spl : ∀ a b d, R a d → R a b ∨ R b d)
    (irr : ∀ a, ¬R a a) (e : R (w i) (w j)) (le : i≤j) :
    ∃ k, (i≤k ∧ k<j) ∧ R (w k) (w (nxt k)) := by
  have ne : i≠j := fun t => irr _ (t ▸ e)
  induction H : j.val generalizing j
  · omega
  rename_i n ih
  have p : (prv j).val = n := by simp [prv,H]
  rcases spl _ (w (prv j)) _ e with g|g
  · have u : i≠prv j := fun t => irr _ (t ▸ g)
    obtain ⟨k,⟨a,b⟩,m⟩ := ih (j:=prv j) g (by omega) u (by omega)
    exact ⟨k,⟨a,by omega⟩,m⟩
  exact ⟨prv j,⟨by omega,by omega⟩,by simpa using g⟩

theorem circle {R : Color → Color → Prop} (spl : ∀ a b d, R a d → R a b ∨ R b d)
    (irr : ∀ a, ¬R a a) (e : R (w i) (w j)) :
    ∃ k, arc i j k ∧ R (w k) (w (nxt k)) := by
  rcases le_total i j with le|le
  · obtain ⟨k,u,v⟩ := line spl irr e le
    exact ⟨k,Or.inl u,v⟩
  let m := prv (0 : Fin s)
  have last : ∀ t : Fin s, t≤m := by
    intro t
    have d : m.val=s-1 := by simp [m,prv]
    omega
  rcases spl _ (w m) _ e with a|a
  · obtain ⟨k,u,v⟩ := line spl irr a (last i)
    exact ⟨k,Or.inr ⟨le,.inl u.1⟩,v⟩
  rcases spl _ (w 0) _ a with b|b
  · exact ⟨m,Or.inr ⟨le,.inl (last i)⟩,by simpa [m] using b⟩
  obtain ⟨k,u,v⟩ := line spl irr b (Fin.zero_le _)
  exact ⟨k,Or.inr ⟨le,.inr u.2⟩,v⟩

theorem exit_at (a : ∃ i, w i=c) (b : ∃ j, w j≠c) :
    ∃ k, w k=c ∧ w (nxt k)≠c := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  obtain ⟨k,_,v⟩ := circle (R:=fun x y => x=c ∧ y≠c) (by grind)
    (by simp) (w:=w) (i:=i) (j:=j) ⟨h,g⟩
  exact ⟨k,v⟩

theorem full.exit (a : full w) (c : Color) : ∃ k, w k=c ∧ mark w c k := by
  obtain ⟨j,e⟩ := a (up c)
  obtain ⟨k,d,b⟩ := exit_at (a c) ⟨j,e ▸ up_ne _⟩
  exact ⟨k,d,fun h => b (h.symm.trans d),Or.inl d⟩

theorem origin (a : valid w) (f : full w) (e : mark w c i) : w i=c := by
  obtain ⟨k,d,m⟩ := f.exit c
  rw [a c i k e m,d]

theorem forward (a : valid w) (f : full w) (e : w i ≠ w (nxt i)) :
    w (nxt i) = up (w i) := by
  have b := origin (c:=down (w (nxt i))) a f (i:=i) ⟨e,.inr (up_down _).symm⟩
  rw [b,up_down]

theorem target (a : valid w) (f : full w) (e : mark w c i) : w (nxt i)=up c :=
  (forward a f e.1).trans (congrArg up (origin a f e))

theorem mark_iff (a : valid w) (f : full w) : mark w c i ↔ w i=c ∧ w (nxt i)=up c := by
  refine ⟨fun h => ⟨origin a f h,target a f h⟩,?_⟩
  rintro ⟨p,q⟩
  exact ⟨by rw [p,q];simp,.inl p⟩

omit [NeZero s] in
theorem move_good (e : Switch w v c i) : good w c ↔ good v (up c) := by
  have hh (f : Tape s) (a : Color) (u : f i=a) : good f a ↔ ∀ b, ∃ j, j≠i ∧ f j=b := by
    constructor
    · rintro ⟨z,k,l,n,p,q⟩ b
      by_cases d : b=a
      · by_cases s : k=i
        · exact ⟨l,s ▸ n.symm,q.trans d.symm⟩
        exact ⟨k,s,p.trans d.symm⟩
      obtain ⟨j,t⟩ := z b
      exact ⟨j,fun r => d (t.symm.trans (r ▸ u)),t⟩
    intro h
    obtain ⟨j,n,p⟩ := h a
    exact ⟨fun b => (h b).imp fun _ f => f.2,j,i,n,p,u⟩
  rw [hh _ _ e.1,hh _ _ e.2.1]
  exact forall_congr' fun b => exists_congr fun j => and_congr_right fun d => by rw [e.2.2 _ d]

theorem relay (a : valid w) (e : mark w c i) (f : full v)
    (u : ∀ d k, mark v d k → (k=j ∧ d=c) ∨ (k≠i ∧ mark w d k)) : valid v ∧ mark v c j := by
  have move (d k) (p : mark v d k) : (k=j ∧ d=c) ∨ (d≠c ∧ mark w d k) := by
    refine (u _ _ p).imp_right fun ⟨ne,q⟩ => ⟨?_,q⟩
    exact fun r => ne (a _ _ _ (r ▸ q) e)
  constructor
  · intro d l k p q
    rcases move _ _ p with ⟨t,rfl⟩|⟨t,r⟩ <;> rcases move _ _ q with ⟨y,z⟩|⟨y,z⟩
    · exact t.trans y.symm
    · exact (y rfl).elim
    · exact (t z).elim
    exact a _ _ _ r z
  obtain ⟨l,_,p⟩ := f.exit c
  exact ((move _ _ p).resolve_right (fun v => v.1 rfl)).1 ▸ p

theorem hit_left (c d x : Color) : hit d x (up c) → d=c ∨ hit d x c := by decide +revert
theorem hit_right (c d x : Color) : hit d c x → d=c ∨ hit d (up c) x := by decide +revert

theorem shift (k : Fin s) : nxt k=i ↔ k=prv i := by
  constructor
  · intro e
    simpa using congrArg prv e
  intro e
  rw [e,nxt_prv]

theorem switch_iff (e : Switch w v c i) (h : good w c) :
    (valid w ∧ mark w c i) ↔ (valid v ∧ mark v c (prv i)) := by
  have f := ((move_good e).mp h).1
  constructor
  · rintro ⟨a,p⟩
    refine relay a p f ?_
    intro d k r
    have ne : k≠i := by
      rintro rfl
      have g : nxt k≠k := fun t => p.1 (congrArg w t.symm)
      exact r.1 (e.2.1.trans ((target a h.1 p).symm.trans (e.2.2 _ g)))
    have eq := e.2.2 k ne
    unfold mark at r
    rw [←eq] at r
    by_cases b : nxt k=i
    · rw [b,e.2.1] at r
      exact (hit_left _ _ _ r).imp (fun t => ⟨(shift k).mp b,t⟩)
        (fun m => ⟨ne,by unfold mark;rw [b,e.1];exact m⟩)
    exact .inr ⟨ne,by unfold mark;rw [e.2.2 _ b];exact r⟩
  rintro ⟨a,p⟩
  refine relay a p h.1 ?_
  intro d k r
  have ne : k≠prv i := by
    intro l
    have g : prv i≠i := fun t => p.1 (by rw [nxt_prv,t])
    rw [l] at r
    exact r.1 ((e.2.2 _ g).trans ((origin a f p).trans (by rw [nxt_prv,e.1])))
  have eq := e.2.2 (nxt k) (mt (shift k).mp ne)
  unfold mark at r
  rw [eq] at r
  by_cases b : k=i
  · rw [b,e.1] at r
    exact (hit_right _ _ _ r).imp (fun t => ⟨b,t⟩)
      (fun m => ⟨ne,by unfold mark;rw [b,e.2.1];exact m⟩)
  exact .inr ⟨ne,by unfold mark;rw [←e.2.2 _ b];exact r⟩

theorem only_switch (e : Switch w v c i) (b : valid v) (h : good w c) :
    mark w c i := by
  have f := ((move_good e).mp h).1
  obtain ⟨k,_,p⟩ := h.1.exit c
  have ne : nxt i≠i := by
    intro l
    have d : s=1 := by unfold nxt at l;split at l <;> simp only [Fin.ext_iff,Fin.val_zero] at l <;> omega
    exact p.1 (congrArg w (by omega))
  refine ⟨?_,.inl e.1⟩
  intro l
  have t : v (nxt i)=c := (e.2.2 _ ne).symm.trans (l.symm.trans e.1)
  have u := forward b f (i:=i) (by rw [e.2.1,t];simp)
  rw [t,e.2.1] at u
  exact (by decide : ∀ a : Color, a ≠ up (up a)) c u

theorem arc_sep {t : ℕ} [NeZero t] {g : Fin s → Fin t} (u : StrictMono g)
    {k : Fin t} (a : arc (g i) (g (nxt i)) k) (b : arc (g j) (g (nxt j)) k)
    (e : i<j) : False := by
  have h : i<nxt i ∧ nxt i≤j := by
    have f : i.val+1<s := by omega
    simp only [nxt,dite_eq_left f,Fin.lt_def,Fin.le_def]
    omega
  have p := u h.1
  have q := u.monotone h.2
  unfold arc at a b
  by_cases r : j.val+1<s
  · have c := u (show j<nxt j by simp [nxt,r,Fin.lt_def])
    omega
  have f : nxt j≤i := by simp [nxt,r]
  have z := u.monotone f
  omega

theorem restrict {t : ℕ} [NeZero t] {p : Tape t} {g : Fin s → Fin t} (u : StrictMono g)
    (a : valid p) : valid (p ∘ g) := by
  intro d i j e f
  obtain ⟨k,b,r⟩ := circle (w:=p) (R:=hit d) (fun x y z => hit.trans x y z d)
    (by simp [hit]) (i:=g i) (j:=g (nxt i)) e
  obtain ⟨l,c,t⟩ := circle (w:=p) (R:=hit d) (fun x y z => hit.trans x y z d)
    (by simp [hit]) (i:=g j) (j:=g (nxt j)) f
  rw [a d l k t r] at c
  exact le_antisymm (le_of_not_gt (arc_sep u c b)) (le_of_not_gt (arc_sep u b c))

end
end Triad.Cylinder
