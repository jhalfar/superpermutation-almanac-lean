import HingeMark

namespace SuperpermLowerBounds.Seven.Ports.Hinge

variable {enc : List ℕ → ℕ} {ci : ℕ → ℕ} {top occ : ℕ} {B Z : ByteArray}
    {S : ℕ → Prop} {used : Words} {k x y : Reach} {u v : UInt8}

theorem Returns.unpaint (h : Returns Z (paint k u v B)) :
    Returns (paint k 0 0 Z) B := by
  intro i hi
  unfold paint at hi
  obtain ⟨h5,a5⟩ := S.marked_clear _ _ _ hi
  obtain ⟨h4,a4⟩ := S.marked_clear _ _ _ h5
  obtain ⟨h3,a3⟩ := S.marked_clear _ _ _ h4
  obtain ⟨h2,a2⟩ := S.marked_clear _ _ _ h3
  obtain ⟨h1,a1⟩ := S.marked_clear _ _ _ h2
  obtain ⟨h0,a0⟩ := S.marked_clear _ _ _ h1
  have e := h i h0
  simp only [paint,S.get!_set!,Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm a4,
    Ne.symm a5,↓reduceIte] at e ⊢
  exact e

def choose (s : ℕ → Prop) (n i : ℕ) (j : ℕ) := (j < n ∧ s j) ∨ j = n+i

theorem Assignment.next (h : Assignment S top occ) (room : top < 62) (i : ℕ) (bit : i ≤ 1) :
    Assignment (choose S top i) (top+2) occ := by
  have a := h.start
  have b := h.even
  refine ⟨by omega,by omega,by omega,?_,.inl ⟨by omega,h.one⟩,?_,?_⟩
  · intro no
    rcases no with p|p
    · exact h.zero p.2
    omega
  · intro j low ne
    by_cases small : j < top
    · exact .inl ⟨h.peer small,h.other j small (fun t => ne (.inl ⟨small,t⟩))⟩
    have d : j ≠ top+i := fun e => ne (.inr e)
    right
    rw [peer_small (by omega)]
    split <;> omega
  intro j u
  obtain ⟨t,c⟩ := h.active j u
  exact ⟨by omega,.inl ⟨t,c⟩⟩

def Member (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (used : Words) (i : ℕ) :=
  ∃ w ∈ used, i = ci (enc w)

def Owns (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (used : Words) (k : Reach) :=
  ∀ c ∈ [k.c0,k.c1,k.c2,k.c3,k.c4,k.c5], Member enc ci used c

theorem Explains.fresh (h : Explains enc ci B top S used)
    (i : ℕ) (more : Words) :
    Explains enc ci B (top+2) (choose S top i) (used++more) := by
  intro c m
  have now : top ≤ (B.get! c).toNat ∨ S (B.get! c).toNat := by
    rcases m with z|⟨_,z⟩|z
    · left; omega
    · exact .inr z
    left; omega
  obtain ⟨w,hw,e⟩ := h c now
  exact ⟨w,List.mem_append_left _ hw,e⟩

theorem Explains.write (h : Explains enc ci B top S used)
    (a : Assignment S top occ) {c : ℕ} {v : UInt8}
    (own : top ≤ v.toNat ∨ S v.toNat → Member enc ci used c) :
    Explains enc ci (B.set! c v) top S used := by
  intro i test
  rw [SuperpermLowerBounds.S.get!_set!] at test
  by_cases e : c = i
  · subst i
    rw [ite_eq_left rfl] at test
    split at test
    · exact own test
    have t := a.start
    simp only [UInt8.toNat_zero] at test
    exact (test.elim (fun h => by omega) a.zero).elim
  rw [ite_eq_right e] at test
  exact h i test

theorem Explains.colour (h : Explains enc ci B top S used)
    (a : Assignment S top occ)
    (edge : Member enc ci used k.c0 ∧ Member enc ci used k.c5)
    (body : top ≤ v.toNat ∨ S v.toNat → Owns enc ci used k) :
    Explains enc ci (paint k 1 v B) top S used := by
  unfold paint
  refine Explains.write ?_ a (fun _ => edge.2)
  refine Explains.write ?_ a (fun t => body t _ (by simp))
  refine Explains.write ?_ a (fun t => body t _ (by simp))
  refine Explains.write ?_ a (fun t => body t _ (by simp))
  refine Explains.write ?_ a (fun t => body t _ (by simp))
  exact Explains.write h a (fun _ => edge.1)

theorem Visible.together (h : Visible enc ci B top occ used) (room : top < 62)
    (more : Words) (i : ℕ) (bit : i ≤ 1)
    (first : x.c0 = y.c5) (last : x.c5 = y.c0)
    (ownX : i = 0 → Owns enc ci (used++more) x)
    (ownY : i = 1 → Owns enc ci (used++more) y) :
    Visible enc ci (paint y 1 (top+1).toUInt8 (paint x 1 top.toUInt8 B))
      (top+2) occ (used++more) := by
  obtain ⟨s,a,b⟩ := h
  have next := a.next room i bit
  have both : Member enc ci (used++more) x.c0 ∧ Member enc ci (used++more) x.c5 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bit with u|u
    · exact ⟨ownX u _ (by simp),ownX u _ (by simp)⟩
    rw [first,last]
    exact ⟨ownY u _ (by simp),ownY u _ (by simp)⟩
  have round : ∀ t : ℕ, t < 63 → t.toUInt8.toNat = t := by
    have ck : Diagram.checkAll (fun t => decide (t.toUInt8.toNat = t)) 63 = true := by
      decide +kernel
    exact fun _ u => of_decide_eq_true (Diagram.checkAll_get ck u)
  have hl := round top (by omega)
  have hr := round (top+1) (by omega)
  refine ⟨_,next,?_⟩
  refine Explains.colour ?_ next (by rw [←last,←first]; exact both.symm) ?_
  · refine (b.fresh i more).colour next both ?_
    intro z
    rw [hl] at z
    unfold choose at z
    apply ownX
    omega
  intro z
  rw [hr] at z
  unfold choose at z
  apply ownY
  omega

end SuperpermLowerBounds.Seven.Ports.Hinge
