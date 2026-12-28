import Seven.Thin

/- Removing five classes can move a ring down by one hole. Fence covers that endpoint. -/
namespace SuperpermLowerBounds.Seven.Rim
open J15 J16 PS Ports Thin
open S (WLink)

set_option maxHeartbeats 2600000
variable {qs : List Q} {V : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)}
  {q : Q} {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

def before (q : Q) : Q := ((0,q.1.2.1-1,q.1.2.1-1),q.2)

def Fence (qs : List Q) (V : ℤ) (W B : ℕ) : Prop :=
  ∀ (a : List Q) (q : Q) (b : List Q), qs = a ++ q :: b → q.1.1 = 0 →
    8 ≤ q.1.2.1 ∧ JV 7 (a ++ before q :: b) V W B

theorem short {x : TRow} {U Z : List TRow}
    (hseq : IsSeq 7 (U ++ x :: Z)) (hu : U ≠ [])
    (he : x.1 = 0) (hl : x.2.length = 5)
    (hc : Closes 7 (U ++ x :: Z)) :
    Closes 7 (U ++ Z) := by
  cases Z
  · rw [List.append_nil]
    have hn := hseq.pieces_ne x (by simp)
    have hw := in_wheel hseq (x:=x) (by simp) hl hn
    have hz' := hseq.pieces_ne (U.getLast hu) (List.mem_append_left _ (List.getLast_mem hu))
    have rel := List.isChain_append.mp hseq.links
    have hh := rel.2.2 (U.getLast hu) (by simp [List.getLast?_eq_some_getLast hu]) x rfl hz' hn
    intro u hu' v hv
    have top := hc (x.2.getLast hn) (by simp [List.getLast?_eq_some_getLast hn]) v
      (by cases U <;> first | contradiction | exact hv)
    have hu'' : (U.getLast hu).2.getLast hz' = u := by
      simpa [List.getLast?_eq_some_getLast hu,List.getLast?_eq_some_getLast hz',eq_comm] using hu'
    rw [← hu'']
    exact (hh.1 he).trans (hw.symm.trans top)
  rename_i y Z
  intro u hu' v hv
  apply hc u _ v
  · cases U <;> first | contradiction | exact hv
  · simpa only [List.getLast?_append,List.getLast?_cons,Option.getD_some] using hu'

theorem replaceAt (F : Fence qs V W B) (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    (hr : q.1.1 = 0) {T : List TRow} (ht : IsSeq 7 T) (hz : ∀ t ∈ T, t.1 = 0)
    (hc : Closes 7 T) (hd : holesT 7 T + 1 = holesT 7 S) (hn : T.length + 1 = S.length)
    (hsub : (blocksR T).Sublist (blocksR S)) : False := by
  obtain ⟨hlow,hprev⟩ := F _ _ _ M.hspec hr
  have hp := M.hS.1.1
  unfold IsPieceW at hp
  rw [ite_eq_left hr] at hp
  obtain ⟨_,hs,_,_,hl,hh⟩ := hp
  have hlen : 2 ≤ T.length := by
    by_contra hb
    have hu : holesT 7 T ≤ 6 := by
      cases T
      · simp [holesT]
      rename_i a t
      have hte : t = [] := by simpa using hb
      subst t
      simp [holesT]
    omega
  have hw : wtK 7 T ≤ wtK 7 S := by rw [ring_wt hz,ring_wt hs]; omega
  have hv : valK 7 T = valK 7 S := by rw [ring_val hz,ring_val hs]; omega
  have hslot : ∀ q' : Q, q'.1.1 = 0 → q'.2 = q.2 → q'.1.2.1 ≤ holesT 7 T →
      holesT 7 T ≤ q'.1.2.2 → List.Forall₂ (IsPieceV 7) (qpre ++ q' :: qpost) (Pre ++ T :: Post) := by
    intro q' hr' eq hlow' hhigh'
    have hT : IsPieceV 7 q' T := by
      constructor
      · unfold IsPieceW
        rw [ite_eq_left hr']
        exact ⟨ht,hz,hlen,hc,hlow',hhigh'⟩
      intro
      rw [eq,hv]
      exact M.hS.1.2 hr
    exact forall₂_app (M.hPre.imp (fun _ _ h => h.1)) (.cons hT (M.hPost.imp (fun _ _ h => h.1)))
  have hb : Sh B (Pre ++ T :: Post) := by
    have hs' := M.hSh
    unfold Sh at hs' ⊢
    simp only [List.flatten_append,List.flatten_cons,blocksR_append] at hs' ⊢
    have hsl := (List.Sublist.refl (blocksR Pre.flatten)).append
      (hsub.append (List.Sublist.refl (blocksR Post.flatten)))
    have := clsCount_sublist hsl
    omega
  have hw' : ((Pre ++ T :: Post).map (wtK 7)).sum ≤ W := by
    have := M.sumW
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have hv' : V ≤ ((Pre ++ T :: Post).map (valK 7)).sum := by
    have := M.sumV
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,hv]
    omega
  by_cases ho : q.1.2.1 ≤ holesT 7 T
  · have hq := hslot q hr rfl ho (by omega)
    rw [← M.hspec] at hq
    obtain ⟨Ls,hrel,hperm,hwt,hval,hlen',_⟩ := normV _ _ hq
    have hbs : Sh B Ls := by
      unfold Sh at hb ⊢
      rw [hperm.length_eq, clsCount_perm hperm]
      exact hb
    have hmin := M.hmin Ls ⟨hrel,hbs,hwt.symm ▸ hw',hval.symm ▸ hv'⟩
    rw [hlen'] at hmin
    simp only [List.flatten_append,List.flatten_cons,List.length_append] at hmin
    omega
  have hq := hslot (before q) rfl rfl (by simp only [before]; omega) (by simp only [before]; omega)
  exact (not_lt.mpr hv') (hprev _ hq hb hw')

theorem edge (F : Fence qs V W B) (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    {U Z : List TRow} {x : TRow} (hs : S = U ++ x :: Z) (hu : U ≠ [])
    (he : x.1 = 0) : x.2.length ≠ 5 := by
  by_cases hr : q.1.1 = 0
  case neg => exact Thin.edge M hr hs hu he
  intro hl
  subst S
  have hp := M.hS.1.1
  unfold IsPieceW at hp
  rw [ite_eq_left hr] at hp
  obtain ⟨hseq,htags,_,hc,_⟩ := hp
  have ht : IsSeq 7 (U ++ Z) := by
    cases Z
    · rw [List.append_nil]
      exact hseq.infix ⟨[],[x],by simp⟩
    rename_i y Z
    simpa [Ports.join,he] using skip hseq hl (Or.inl he)
  refine replaceAt F M hr ht ?_ (short hseq hu he hl hc) ?_ ?_ ?_
  · intro t h
    apply htags
    simp only [List.mem_append,List.mem_cons] at h ⊢
    tauto
  · simp only [holesT_append,holesT_cons,hl]
    omega
  · simp [Nat.add_assoc]
  rw [blocksR_append,blocksR_append]
  apply (List.Sublist.refl _).append
  rw [show blocksR (x :: Z) = x.2 ++ blocksR Z by simp [blocksR]]
  exact List.sublist_append_right _ _

def Clear : List TRow → Prop
  | [] => True
  | x :: xs => (x.1 = 0 → x.2.length ≠ 5) ∧ Clear xs

theorem clearTail (F : Fence qs V W B) (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    {U Z tail : List TRow} (hs : S = U ++ Z) (hu : U ≠ [])
    (ht : Clear tail) : Clear (Z ++ tail) := by
  induction Z generalizing U
  · exact ht
  rename_i x Z ih
  exact ⟨edge F M hs hu,ih (U:=U++[x]) (by simp [hs]) (by simp)⟩

theorem nextPieces (F : Fence qs V W B) (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) :
    Clear (flatJ Post) := by
  induction Post generalizing qpre Pre q S qpost
  · exact True.intro
  rename_i L Post ih
  have hpost := M.hPost
  cases qpost
  · cases hpost
  rename_i q' qpost
  obtain ⟨hp,_⟩ := List.forall₂_cons.mp hpost
  obtain ⟨⟨t,R⟩,Z,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1.ne_nil
  change Clear ((2,R) :: (Z ++ flatJ Post))
  exact ⟨fun h => by contradiction, clearTail F M.next (U:=[(t,R)]) (Z:=Z) rfl (by simp) (ih M.next)⟩

theorem allPieces {x : TRow} {Z : List TRow} (F : Fence qs V W B)
    (M : MinAtV 7 qs V W B qpre Pre q (x :: Z) qpost Post) : Clear (Z ++ flatJ Post) := by
  exact clearTail F M (U:=[x]) rfl (by simp) (nextPieces F M)

end SuperpermLowerBounds.Seven.Rim
