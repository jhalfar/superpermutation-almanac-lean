import Short

/- Once the windows 8..j−1 are certified, the other ring only needs
   weights j and above. This also supplies the previous endpoint that
   shortening across a ring boundary can reach. -/
namespace SuperpermLowerBounds.Seven.Grade
open PS J15 J16 Mixed T5901 T5901J
set_option maxHeartbeats 3200000

abbrev AnyRear (q : Q) := ∀ L, IsPieceV 7 q L → IsPieceV 7 rear L
abbrev trimmed (q : Q) (j : ℕ) := [q,headQ j 82,line]
abbrev RunFrom (q : Q) (j : ℕ) := JV 7 (trimmed q j) 52 82 2
variable {q : Q} {j : ℕ} {a b : List TRow}

theorem rearOf {l u : ℕ} {v : ℤ} (hm : 8 ≤ l) (hu : u ≤ 82) (hg : 7 ≤ v) :
    AnyRear ((0,l,u),v,1000) := by
  intro L h
  obtain ⟨hl,hz,n,c,x,y⟩ := h.1
  exact ⟨⟨hl,hz,n,c,hm.trans x,y.trans hu⟩,fun _ => ⟨hg.trans (h.2 rfl).1,(h.2 rfl).2⟩⟩

theorem swapJV {r : Q} (h : JV 7 [q,r,line] 52 82 2) : JV 7 [r,q,line] 52 82 2 := by
  intro Ls hp sh hw
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  cases t
  rename_i C Cs hc t
  cases t
  have hs : KS.SharedLe [B,A,C] 2 :=
    Paid.orderedShare (Rim.shared sh) (List.Perm.swap _ _ [C])
  have z := h [B,A,C] (.cons hb (.cons ha (.cons hc .nil))) (sh_of_sharedLe hs)
    (by simp at hw ⊢; omega)
  simp at z ⊢
  omega

theorem swapEarly (p : Prior j) (sub : AnyRear q) :
    JV 7 [q,headQ 8 (j-1),line] 52 82 2 := by
  apply swapJV
  intro Ls hp sh hw
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  exact p (A::B::Bs) (.cons ha (.cons (sub B hb) t)) sh hw

theorem recover (p : Prior j) (sub : AnyRear q) (h : RunFrom q j) :
    JV 7 [q,rear,line] 52 82 2 := by
  intro Ls hp sh hw
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  obtain ⟨h0,hz,n,c,x,y⟩ := hb.1
  by_cases d : j ≤ holesT 7 B
  · exact h (A::B::Bs) (.cons ha (.cons ⟨⟨h0,hz,n,c,d,y⟩,hb.2⟩ t)) sh hw
  have e : holesT 7 B ≤ j-1 := by omega
  exact swapEarly p sub (A::B::Bs) (.cons ha (.cons ⟨⟨h0,hz,n,c,x,e⟩,hb.2⟩ t)) sh hw

theorem restrictRear (hj : 8 ≤ j) (h : JV 7 [q,rear,line] 52 82 2) :
    RunFrom q j := by
  intro Ls hp sh hw
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  exact h (A::B::Bs) (.cons ha (.cons (rearOf hj le_rfl le_rfl B hb) t)) sh hw

theorem shrinkFence (hj : 9 ≤ j) (p : Prior j) (sub : AnyRear q)
    (f : Rim.Fence [q,rear,line] 52 82 2) :
    Rim.Fence (trimmed q j) 52 82 2 := by
  intro a w b he ht
  cases a
  · simp only [trimmed,List.nil_append,List.cons.injEq] at he
    rw [← he.1] at ht
    rw [← he.1, ← he.2]
    have z := f [] q [rear,line] rfl ht
    exact ⟨z.1,restrictRear (by omega) z.2⟩
  rename_i x xs
  cases xs
  · simp only [trimmed,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.1, ← he.2.1, ← he.2.2]
    refine ⟨by change 8 ≤ j; omega,?_⟩
    intro Ls hp sh hw
    cases hp
    rename_i A As ha t
    cases t
    rename_i B Bs hb t
    obtain ⟨h0,hz,n,c,d,y⟩ := hb.1
    have low : 8 ≤ j-1 := by omega
    exact swapEarly p sub (A::B::Bs)
      (.cons ha (.cons ⟨⟨h0,hz,n,c,low.trans d,y⟩,hb.2⟩ t)) sh hw
  rename_i y ys
  cases ys
  · simp only [trimmed,List.nil_append,List.cons_append,List.cons.injEq] at he
    rw [← he.2.2.1] at ht
    contradiction
  simp [trimmed] at he

theorem toBig (hj : 8 ≤ j) {Ls : List (List TRow)}
    (h : CEV 7 (trimmed q j) 52 82 2 Ls) : CEV 7 [q,rear,line] 52 82 2 Ls := by
  obtain ⟨hp,s,w,v⟩ := h
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  exact ⟨.cons ha (.cons ⟨rearOf hj le_rfl le_rfl B hb.1,hb.2⟩ t),s,w,v⟩

theorem toSmall (p : Prior j) (sub : AnyRear q) {Ls : List (List TRow)}
    (h : CEV 7 [q,rear,line] 52 82 2 Ls) : CEV 7 (trimmed q j) 52 82 2 Ls := by
  obtain ⟨hp,s,w,v⟩ := h
  cases hp
  rename_i A As ha t
  cases t
  rename_i B Bs hb t
  obtain ⟨h0,hz,n,c,x,y⟩ := hb.1.1
  by_cases d : j ≤ holesT 7 B
  · exact ⟨.cons ha (.cons ⟨⟨⟨h0,hz,n,c,d,y⟩,hb.1.2⟩,hb.2⟩ t),s,w,v⟩
  have e : holesT 7 B ≤ j-1 := by omega
  have z := swapEarly p sub (A::B::Bs)
    (.cons ha.1 (.cons ⟨⟨h0,hz,n,c,x,e⟩,hb.1.2⟩ (t.imp (fun _ _ hp => hp.1)))) s w
  omega

theorem trimNormal (hj : 8 ≤ j) (p : Prior j) (sub : AnyRear q)
    (orig : Seeds7.Normal [q,rear,line] 2 10 16 43 9 52 82 2) :
    Seeds7.Normal (trimmed q j) 2 10 16 43 9 52 82 2 := by
  intro bad
  obtain ⟨L,ce,m,n,no,start⟩ := orig (fun h => bad (restrictRear hj h))
  exact ⟨L,toSmall p sub ce,fun Ls h => m Ls (toBig hj h),⟨n.good,n.ord⟩,no,start⟩

end SuperpermLowerBounds.Seven.Grade
