import Fast7.Slide

/- A heavy seam admits replacement by a light seam if five terminal
   blocks of a full incident row can be removed. -/
namespace SuperpermLowerBounds.Seven.Ports.Toll
open PS (TRow IsSeq linksT holesT)
open S (WLink)

abbrev Tape := List (List ℕ)

def Stable (L : List TRow) : Prop :=
  ∀ M : List TRow, IsSeq 7 M → (∀ t ∈ M, t.1 ≤ 1) → M.length = L.length →
    holesT 7 M = holesT 7 L + 5 → linksT M + 1 = linksT L → False

theorem shrink {U V : List TRow} {e : ℕ} {A B C D : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V))
    (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) (d : D ≠ [])
    (ac : C.head c = A.head a) (bd : D.getLast d = B.getLast b)
    (ca : C.Sublist A) (db : D.Sublist B)
    (cc : List.IsChain (WLink 7 2) C) (dd : List.IsChain (WLink 7 2) D)
    (count : C.length + D.length + 5 = A.length + B.length)
    (bridge : WLink 7 3 (C.getLast c) (D.head d)) : False := by
  have ha := h.size_le (e,A) (by simp)
  have hb := h.size_le (1,B) (by simp)
  change A.length ≤ 6 at ha
  change B.length ≤ 6 at hb
  have hc := ca.length_le
  have hd := db.length_le
  have cl : ((U ++ [(e,C),(0,D)] ++ V).map (fun x : TRow => x.2)).flatten.Sublist
      ((U ++ [(e,A),(1,B)] ++ V).map (fun x : TRow => x.2)).flatten := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil]
    exact ((List.Sublist.refl _).append (ca.append db)).append (List.Sublist.refl _)
  have sub : ((U ++ (e,C)::(0,D)::V).map (fun x : TRow => x.2)).flatten.Sublist
      ((U ++ (e,A)::(1,B)::V).map (fun x : TRow => x.2)).flatten := by simpa using cl
  apply r (U ++ (e,C)::(0,D)::V)
  · refine ⟨?_,?_,?_,?_,?_,h.classes.sublist sub⟩
    · intro t ht w hw
      apply h.mem_perm
      apply sub.subset
      exact List.mem_flatten.mpr ⟨t.2,List.mem_map_of_mem ht,hw⟩
    · intro t ht
      rcases List.mem_append.mp ht with g | g
      · exact h.pieces_ne t (by simp [g])
      rcases List.mem_cons.mp g with rfl | g
      · exact c
      rcases List.mem_cons.mp g with rfl | g
      · exact d
      exact h.pieces_ne t (by simp [g])
    · intro t ht
      rcases List.mem_append.mp ht with g | g
      · exact h.size_le t (by simp [g])
      rcases List.mem_cons.mp g with rfl | g
      · exact hc.trans ha
      rcases List.mem_cons.mp g with rfl | g
      · exact hd.trans hb
      exact h.size_le t (by simp [g])
    · intro t ht
      rcases List.mem_append.mp ht with g | g
      · exact h.doors t (by simp [g])
      rcases List.mem_cons.mp g with rfl | g
      · exact cc
      rcases List.mem_cons.mp g with rfl | g
      · exact dd
      exact h.doors t (by simp [g])
    · refine K16.chain_replace h.links ?_ ?_ ?_
      · intro z hz hzx hy
        change PS.LinkK 7 e _ (C.head c)
        rw [ac]
        exact hz hzx a
      · intro _ _
        exact ⟨fun _ => bridge,fun e => by contradiction⟩
      intro z hz hx hz'
      change PS.LinkK 7 z.1 (D.getLast d) _
      rw [bd]
      exact hz b hz'
  · intro t ht
    rcases List.mem_append.mp ht with g | g
    · exact tags t (by simp [g])
    rcases List.mem_cons.mp g with rfl | g
    · exact tags (e,A) (by simp)
    rcases List.mem_cons.mp g with rfl | g
    · exact Nat.zero_le 1
    exact tags t (by simp [g])
  · simp
  · simp only [PS.holesT_append, PS.holesT_cons]
    omega
  · cases U <;> simp [PS.linksT,List.countP_cons]
    omega

theorem left {U V : List TRow} {e : ℕ} {A B : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V)) (a : A ≠ []) (b : B ≠ [])
    (full : A.length = 6) : ¬ WLink 7 3 (A.head a) (B.head b) := by
  intro link
  exact shrink h tags r a b (List.cons_ne_nil (A.head a) []) b rfl rfl
    (by simp) (List.Sublist.refl _) (List.isChain_singleton _)
    (h.doors (1,B) (by simp)) (by simp [full]; omega) link

theorem right {U V : List TRow} {e : ℕ} {A B : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V)) (a : A ≠ []) (b : B ≠ [])
    (full : B.length = 6) : ¬ WLink 7 3 (A.getLast a) (B.getLast b) := by
  intro link
  exact shrink h tags r a b a (List.cons_ne_nil (B.getLast b) []) rfl rfl
    (List.Sublist.refl _) (by simp) (h.doors (e,A) (by simp))
    (List.isChain_singleton _) (by simp [full]) link

theorem fromEarlier {P : ℕ → ℕ → ℕ} {s lo hi : ℕ}
    (low : PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+6))
    (rate : ∀ d, lo ≤ d → d ≤ hi → P (s-1) (d+5) ≤ P s d)
    {L : List TRow} (links : linksT L = s)
    (l : lo ≤ holesT 7 L) (u : holesT 7 L ≤ hi)
    (bad : P s (holesT 7 L) < L.length) : Stable L := by
  intro M hm tm m d t
  have f := low M hm tm (by omega) (by omega)
  rw [d] at f
  have w := rate _ l u
  omega

theorem wrap {L : List TRow} (h : IsSeq 7 L) {x : TRow} (hx : x ∈ L)
    (ne : x.2 ≠ []) (l : x.2.length = 6) :
    K16.tau2 7 (x.2.getLast ne) = x.2.head ne := by
  apply K16.tau2_getLast_row (by decide) ne (h.words x hx) (h.doors x hx) _ l
  have sub : List.Sublist [x] L := by simpa using hx
  simpa using h.classes.sublist (List.Sublist.flatten (sub.map Prod.snd))

theorem back_next {w : List ℕ} (h : w.length = 7) : back (K16.tau2 7 w) = w := by
  obtain ⟨a,b,c,d,m,Z,q,l⟩ := K16.decomp5 (k:=7) (by decide) h
  obtain ⟨e,f,rfl⟩ := S.list_len2 l
  subst w
  simp only [List.cons_append,List.nil_append,back,turn7]

def Safe : ℕ → List ℕ → List TRow → Prop
  | _,_,[] => True
  | _,_,(_,[])::_ => True
  | prev,last,(e,v::R)::W =>
      (e = 1 → prev = 0 → ¬ WLink 7 3 (K16.tau2 7 last) v) ∧
      (e = 1 → R.length = 5 → ¬ WLink 7 3 last (back v)) ∧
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
  · intro heavy full
    subst e
    have le := h.size_le (f,B) (by simp)
    have b : B.length = 6 := by simp only at full le; omega
    rw [wrap h (x := (f,B)) (by simp) ne b]
    exact left h tag r ne a b
  · intro heavy full
    subst e
    have b : (v::R).length = 6 := by simp [full]
    have q : K16.tau2 7 ((v::R).getLast a) = v := wrap h (x := (1,v::R)) (by simp) a b
    have hw := h.words (1,v::R) (by simp) _ (List.getLast_mem a)
    rw [← q, back_next hw.2.1]
    exact right h tag r ne a b
  apply ih (U:=U++[(f,B)]) (x:=(e,v::R)) (ne:=a)
  · simpa using h
  · simpa using tag
  simpa using r

end SuperpermLowerBounds.Seven.Ports.Toll
