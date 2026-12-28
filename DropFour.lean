import Omit

/- A four-entry row incident to a paid seam can sometimes be
   deleted. The same code test in Omit applies. -/
namespace SuperpermLowerBounds.Seven.Ports.Toll.DropFour
open PS (TRow IsSeq linksT holesT)
open S (WLink)

def Stable (L : List TRow) : Prop :=
  ∀ M : List TRow, IsSeq 7 M → (∀ t ∈ M, t.1 ≤ 1) → M.length + 1 = L.length →
    holesT 7 M + 2 = holesT 7 L → linksT M + 1 = linksT L → False

theorem fromEarlier {P : ℕ → ℕ → ℕ} {s lo hi : ℕ}
    (low : PS.SeqCapLt 7 (s-1) (P (s-1)) (hi+1))
    (rate : ∀ d, lo ≤ d → d ≤ hi → P (s-1) (d-2) < P s d)
    {L : List TRow} (links : linksT L = s)
    (l : lo ≤ holesT 7 L) (u : holesT 7 L ≤ hi)
    (bad : P s (holesT 7 L) < L.length) : Stable L := by
  intro M hm tm m d t
  have f := low M hm tm (by omega) (by omega)
  have w := rate _ l u
  rw [show holesT 7 L-2 = holesT 7 M by omega] at w
  omega

theorem boundary {A : Tape} (a : A ≠ []) (len : A.length = 4)
    (perm : ∀ w ∈ A, S.PermW 7 w) (doors : List.IsChain (WLink 7 2) A)
    (classes : A.Pairwise (fun x y => ¬ x ~r y)) :
    WLink 7 3 (K16.tau2 7 (A.getLast a)) (A.head a) ∧
    WLink 7 3 (A.getLast a) (back (A.head a)) := by
  have ch := S.door_chain (show 3 ≤ 7 by decide) A perm doors classes
  obtain ⟨w,W,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨b,c,d,e,m,Z,rfl,hZ⟩ := K16.decomp5 (k:=7) (by decide) (perm w List.mem_cons_self).2.1
  obtain ⟨u,v,rfl⟩ := S.list_len2 hZ
  have t := K16.chain_last (k:=7) (by decide) W [b,c,d,e,u,v] m rfl ch
  rw [show W.length = 3 by simpa using len] at t
  rw [show [b,c,d,e,u,v].rotate 3 = [e,u,v,b,c,d] by rfl] at t
  simp only [List.cons_append,List.nil_append] at t ⊢
  rw [t]
  simp only [List.head_cons,back,turn7]
  exact ⟨rfl,rfl⟩

theorem inside {L : List TRow} (h : IsSeq 7 L) {x : TRow} (hx : x ∈ L)
    (a : x.2 ≠ []) (len : x.2.length = 4) :
    WLink 7 3 (K16.tau2 7 (x.2.getLast a)) (x.2.head a) ∧
    WLink 7 3 (x.2.getLast a) (back (x.2.head a)) := by
  have sub : [x].Sublist L := by simpa using hx
  refine boundary a len (h.words x hx) (h.doors x hx) ?_
  simpa using h.classes.sublist (List.Sublist.flatten (sub.map Prod.snd))

theorem middle {α : Type} {R : α → α → Prop} {U W : List α} {x y z : α}
    (h : List.IsChain R (U ++ x :: y :: W)) (hin : ∀ w, R w x → R w z)
    (hout : ∀ w, R y w → R z w) :
    List.IsChain R (U ++ z :: W) := by
  rw [List.isChain_append] at h ⊢
  obtain ⟨p,q,r⟩ := h
  have e := List.isChain_cons.mp (List.isChain_cons_cons.mp q).2
  refine ⟨p,List.isChain_cons.mpr ⟨fun w hw => hout w (e.1 w hw),e.2⟩,?_⟩
  intro w hw v hv
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
  subst v
  exact hin w (r w hw x rfl)

theorem erase {U V : List TRow} {e : ℕ} {A B C : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V))
    (which : (C = B ∧ A.length = 4) ∨ (C = A ∧ B.length = 4))
    (hin : ∀ w, seam w (e,A) → seam w (e,C))
    (hout : ∀ w, seam (1,B) w → seam (e,C) w) : False := by
  have sm : List.Sublist ((U ++ (e,C)::V).map Prod.snd)
      ((U ++ (e,A)::(1,B)::V).map Prod.snd) := by
    simp only [List.map_append, List.map_cons]
    apply List.Sublist.append (List.Sublist.refl _)
    rcases which with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (List.Sublist.refl _).cons _
    exact ((List.Sublist.refl _).cons _).cons_cons _
  have lift : ∀ t ∈ U ++ (e,C)::V, ∃ z ∈ U ++ (e,A)::(1,B)::V, t.2 = z.2 := by
    intro t ht
    obtain ⟨z,hz,a⟩ := List.mem_map.mp (sm.subset (List.mem_map_of_mem (f:=Prod.snd) ht))
    exact ⟨z,hz,a.symm⟩
  apply r (U ++ (e,C)::V)
  · refine ⟨?_,?_,?_,?_,middle h.links hin hout,h.classes.sublist (List.Sublist.flatten sm)⟩
    · intro t ht
      obtain ⟨z,hz,a⟩ := lift t ht
      rw [a]
      exact h.words z hz
    · intro t ht
      obtain ⟨z,hz,a⟩ := lift t ht
      rw [a]
      exact h.pieces_ne z hz
    · intro t ht
      obtain ⟨z,hz,a⟩ := lift t ht
      rw [a]
      exact h.size_le z hz
    intro t ht
    obtain ⟨z,hz,a⟩ := lift t ht
    rw [a]
    exact h.doors z hz
  · intro t ht
    rcases List.mem_append.mp ht with g|g
    · exact tags t (by simp [g])
    rcases List.mem_cons.mp g with rfl|g
    · exact tags (e,A) (by simp)
    exact tags t (by simp [g])
  · simp [Nat.add_assoc]
  · simp only [PS.holesT_append, PS.holesT_cons]
    rcases which with ⟨rfl,k⟩|⟨rfl,k⟩ <;> omega
  · cases U <;> simp [PS.linksT,List.countP_cons]
    omega

theorem left {U V : List TRow} {e : ℕ} {A B : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V)) (a : A ≠ []) (b : B ≠ [])
    (four : A.length = 4) : ¬ WLink 7 3 (K16.tau2 7 (A.getLast a)) (B.head b) := by
  intro link
  have edge := inside h (x:=(e,A)) (by simp) a four
  refine erase h tags r (C:=B) (.inl ⟨rfl,four⟩) ?_ (fun _ q => q)
  intro w edge' hw _
  exact skip_right (edge' hw a) edge.1 link

theorem right {U V : List TRow} {e : ℕ} {A B : Tape}
    (h : IsSeq 7 (U ++ (e,A)::(1,B)::V))
    (tags : ∀ t ∈ U ++ (e,A)::(1,B)::V, t.1 ≤ 1)
    (r : Stable (U ++ (e,A)::(1,B)::V)) (a : A ≠ []) (b : B ≠ [])
    (four : B.length = 4) : ¬ WLink 7 3 (A.getLast a) (back (B.head b)) := by
  intro link
  have edge := inside h (x:=(1,B)) (by simp) b four
  refine erase h tags r (C:=A) (.inr ⟨rfl,four⟩) (fun _ q => q) ?_
  intro w edge' _ hw
  exact skip_light link edge.2 (edge' b hw)

def Safe : ℕ → List ℕ → List TRow → Prop
  | _,_,[] => True
  | _,_,(_,[])::_ => True
  | prev,last,(e,v::R)::W =>
      (e = 1 → prev = 2 → ¬ WLink 7 3 (K16.tau2 7 last) v) ∧
      (e = 1 → R.length = 3 → ¬ WLink 7 3 last (back v)) ∧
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
  · intro heavy four
    subst e
    exact left h tag r ne a (by simp only at four; omega)
  · intro heavy four
    subst e
    exact right h tag r ne a (by simp [four])
  apply ih (U:=U++[(f,B)]) (x:=(e,v::R)) (ne:=a)
  · simpa using h
  · simpa using tag
  simpa using r

end SuperpermLowerBounds.Seven.Ports.Toll.DropFour
