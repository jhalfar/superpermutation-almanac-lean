import Omit

/- A singleton cut at a charged junction. These rules consume six
   more holes. They are separate from the five-block omissions. -/
namespace SuperpermLowerBounds.Seven.Ports.Toll.Divide
open S (PermW WLink)
open PS (TRow IsSeq linksT holesT)

def Stable (L : List TRow) : Prop :=
  ∀ M : List TRow, IsSeq 7 M → (∀ t ∈ M, t.1 ≤ 1) → M.length = L.length + 1 →
    holesT 7 M = holesT 7 L + 6 → linksT M + 1 = linksT L → False

theorem fromEarlier {P : ℕ → ℕ → ℕ} {s lo hi : ℕ}
    (low : PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+7))
    (rate : ∀ d, lo ≤ d → d ≤ hi → P (s-1) (d+6) ≤ P s d + 1)
    {L : List TRow} (links : linksT L = s)
    (l : lo ≤ holesT 7 L) (u : holesT 7 L ≤ hi)
    (bad : P s (holesT 7 L) < L.length) : Stable L := by
  intro M hm tm m d t
  have f := low M hm tm (by omega) (by omega)
  rw [d] at f
  have w := rate _ l u
  omega

theorem middle {α : Type} {R : α → α → Prop} {U W : List α} {x y x' z y' : α}
    (h : List.IsChain R (U ++ x :: y :: W)) (hin : ∀ w, R w x → R w x')
    (hx : R x' z) (hy : R z y') (hout : ∀ w, R y w → R y' w) :
    List.IsChain R (U ++ x' :: z :: y' :: W) := by
  rw [List.isChain_append_cons_cons] at h ⊢
  obtain ⟨h1,_,h3⟩ := h
  refine ⟨?_,hx,List.isChain_cons_cons.mpr ⟨hy,?_⟩⟩
  · rw [List.isChain_append] at h1 ⊢
    obtain ⟨hU,_,hUx⟩ := h1
    refine ⟨hU,List.isChain_singleton _,?_⟩
    intro w hw v hv
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    subst v
    exact hin w (hUx w hw x rfl)
  rw [List.isChain_cons] at h3 ⊢
  exact ⟨fun w hw => hout w (h3.1 w hw),h3.2⟩

theorem divide {U V : List TRow} {e : ℕ} {A B C D : Tape} {w z : List ℕ}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V))
    (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) (d : D ≠ [])
    (ac : C.head c = A.head a) (bd : D.getLast d = B.getLast b)
    (ca : C.Sublist A) (db : D.Sublist B)
    (cc : List.IsChain (WLink 7 2) C) (dd : List.IsChain (WLink 7 2) D)
    (split : A ++ B = C ++ w :: D) (same : z ~r w) (hz : PermW 7 z)
    (first : WLink 7 3 (C.getLast c) z) (last : WLink 7 3 z (D.head d)) : False := by
  have ha := h.size_le (e,A) (by simp)
  have hb := h.size_le (1,B) (by simp)
  change A.length ≤ 6 at ha
  change B.length ≤ 6 at hb
  have hc := ca.length_le
  have hd := db.length_le
  have count := congrArg List.length split
  simp only [List.length_append,List.length_cons] at count
  have before : List.Pairwise (fun a b => ¬ a ~r b)
      (((U.map Prod.snd).flatten ++ C) ++ w :: (D ++ (V.map Prod.snd).flatten)) := by
    have old := h.classes
    have reshape : A ++ (B ++ (V.map Prod.snd).flatten) = C ++ w :: (D ++ (V.map Prod.snd).flatten) := by
      rw [← List.append_assoc,split,List.append_assoc,List.cons_append]
    simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,reshape] at old
    rw [List.append_assoc]
    exact old
  apply r (U ++ (e,C)::(0,[z])::(0,D)::V)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro t ht u hu
      rcases List.mem_append.mp ht with g|g
      · exact h.words t (by simp [g]) u hu
      rcases List.mem_cons.mp g with rfl|g
      · exact h.words (e,A) (by simp) u (ca.subset hu)
      rcases List.mem_cons.mp g with rfl|g
      · exact (List.mem_singleton.mp hu).symm ▸ hz
      rcases List.mem_cons.mp g with rfl|g
      · exact h.words (1,B) (by simp) u (db.subset hu)
      exact h.words t (by simp [g]) u hu
    · intro t ht
      rcases List.mem_append.mp ht with g|g
      · exact h.pieces_ne t (by simp [g])
      rcases List.mem_cons.mp g with rfl|g
      · exact c
      rcases List.mem_cons.mp g with rfl|g
      · exact List.cons_ne_nil _ _
      rcases List.mem_cons.mp g with rfl|g
      · exact d
      exact h.pieces_ne t (by simp [g])
    · intro t ht
      rcases List.mem_append.mp ht with g|g
      · exact h.size_le t (by simp [g])
      rcases List.mem_cons.mp g with rfl|g
      · exact hc.trans ha
      rcases List.mem_cons.mp g with rfl|g
      · exact Nat.succ_le_succ (Nat.zero_le _)
      rcases List.mem_cons.mp g with rfl|g
      · exact hd.trans hb
      exact h.size_le t (by simp [g])
    · intro t ht
      rcases List.mem_append.mp ht with g|g
      · exact h.doors t (by simp [g])
      rcases List.mem_cons.mp g with rfl|g
      · exact cc
      rcases List.mem_cons.mp g with rfl|g
      · exact List.isChain_singleton _
      rcases List.mem_cons.mp g with rfl|g
      · exact dd
      exact h.doors t (by simp [g])
    · refine middle h.links ?_ ?_ ?_ ?_
      · intro t ht htx hy
        change PS.LinkK 7 e _ (C.head c)
        rw [ac]
        exact ht htx a
      · intro _ _
        exact ⟨fun _ => first,fun e => by contradiction⟩
      · intro _ _
        exact ⟨fun _ => last,fun e => by contradiction⟩
      intro t ht hx ht'
      change PS.LinkK 7 t.1 (D.getLast d) _
      rw [bd]
      exact ht b ht'
    simpa only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,
      List.append_assoc,List.cons_append,List.nil_append] using K16.pairwise_replace before same
  · intro t ht
    rcases List.mem_append.mp ht with g|g
    · exact tags t (by simp [g])
    rcases List.mem_cons.mp g with rfl|g
    · exact tags (e,A) (by simp)
    rcases List.mem_cons.mp g with rfl|g
    · exact Nat.zero_le _
    rcases List.mem_cons.mp g with rfl|g
    · exact Nat.zero_le _
    exact tags t (by simp [g])
  · simp [Nat.add_assoc]
  · simp only [PS.holesT_append, PS.holesT_cons,List.length_singleton]
    omega
  · cases U <;> simp [PS.linksT,List.countP_cons]
    omega

theorem firstCut {p q : List ℕ} (h : WLink 7 2 p q) (hq : q.length = 7) :
    WLink 7 3 p (q.rotate 1) := by
  obtain ⟨a,b,c,d,m,Z,rfl,l⟩ := K16.decomp5 (k:=7) (by decide) hq
  obtain ⟨e,f,rfl⟩ := S.list_len2 l
  unfold WLink at h
  have t := congrArg (List.drop 1) h
  rw [List.drop_drop] at t
  exact t

theorem finalCut {v w : List ℕ} (h : WLink 7 2 v w) (hv : v.length = 7) :
    WLink 7 3 (v.rotate 6) w := by
  obtain ⟨a,b,c,d,m,Z,rfl,l⟩ := K16.decomp5 (k:=7) (by decide) hv
  obtain ⟨e,f,rfl⟩ := S.list_len2 l
  unfold WLink at h
  have t := congrArg (List.take 4) h
  rw [List.take_take] at t
  exact t

theorem left {U V : List TRow} {e : ℕ} {A B : Tape} {w : List ℕ}
    (h : IsSeq 7 (U ++ (e,A++[w])::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A++[w])::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A++[w])::(1,B)::V))
    (a : A ≠ []) (b : B ≠ []) : ¬ WLink 7 3 (w.rotate 1) (B.head b) := by
  intro link
  let ne : A ++ [w] ≠ [] := by simp
  have hw := h.words (e,A++[w]) (by simp) w (by simp)
  have f := h.doors (e,A++[w]) (by simp)
  obtain ⟨head,_,edge⟩ := List.isChain_append.mp f
  have q := edge (A.getLast a) (by rw [List.getLast?_eq_some_getLast a]; rfl) w rfl
  have rot : w ~r w.rotate 1 := ⟨1,rfl⟩
  exact divide h tags r ne b a b (by rw [List.head_append_of_ne_nil a]) rfl
    (List.sublist_append_left _ _) (List.Sublist.refl _) head (h.doors (1,B) (by simp))
    (by simp) rot.symm (hw.rotate 1) (firstCut q hw.2.1) link

theorem right {U V : List TRow} {e : ℕ} {A B : Tape} {w : List ℕ}
    (h : IsSeq 7 (U ++ (e,A)::(1,w::B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,w::B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,w::B)::V))
    (a : A ≠ []) (b : B ≠ []) : ¬ WLink 7 3 (A.getLast a) (w.rotate 6) := by
  intro link
  have hw := h.words (1,w::B) (by simp) w (by simp)
  have f := h.doors (1,w::B) (by simp)
  obtain ⟨edge,tail⟩ := List.isChain_cons.mp f
  have q := edge (B.head b) (by rw [List.head?_eq_some_head b]; rfl)
  have rot : w ~r w.rotate 6 := ⟨6,rfl⟩
  exact divide h tags r a (List.cons_ne_nil _ _) a b rfl
    (by change B.getLast b = ([w] ++ B).getLast _; rw [List.getLast_append_of_ne_nil _ b])
    (List.Sublist.refl _) ((List.Sublist.refl _).cons w) (h.doors (e,A) (by simp)) tail
    rfl rot.symm (hw.rotate 6) link (finalCut q hw.2.1)

def Safe : ℕ → List ℕ → List TRow → Prop
  | _,_,[] => True
  | _,_,(_,[])::_ => True
  | prev,last,(e,v::R)::W =>
      (e = 1 → prev ≤ 4 → ¬ WLink 7 3 (last.rotate 1) v) ∧
      (e = 1 → 0 < R.length → ¬ WLink 7 3 last (v.rotate 6)) ∧
      Safe (6-(v::R).length) ((v::R).getLast (List.cons_ne_nil _ _)) W

theorem safe_tail {U : List TRow} {x : TRow} {V : List TRow} (h : IsSeq 7 (U ++ x :: V))
    (tag : ∀ t ∈ U ++ x :: V, t.1 ≤ 1) (r : Stable (U ++ x :: V)) (ne : x.2 ≠ []) :
    Safe (6-x.2.length) (x.2.getLast ne) V := by
  induction V generalizing U x
  · trivial
  rename_i y W ih
  rcases y with ⟨e,A⟩
  cases A
  · trivial
  rename_i v R
  rcases x with ⟨f,B⟩
  let a := List.cons_ne_nil v R
  refine ⟨?_,?_,?_⟩
  · intro heavy long
    subst e
    obtain ⟨C,w,rfl⟩ : ∃ C w, B = C ++ [w] :=
      ⟨B.dropLast,B.getLast ne,(List.dropLast_append_getLast ne).symm⟩
    have nz : C ≠ [] := by intro nil; subst C; simp at long
    simpa only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w []),
      List.getLast_singleton,List.head_cons] using left h tag r nz a
  · intro heavy long
    subst e
    exact right h tag r ne (List.ne_nil_of_length_pos long)
  apply ih (U:=U++[(f,B)]) (x:=(e,v::R)) (ne:=a)
  · simpa using h
  · simpa using tag
  simpa using r

end SuperpermLowerBounds.Seven.Ports.Toll.Divide
