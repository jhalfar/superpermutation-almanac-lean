import Seven.JointShape

namespace SuperpermLowerBounds.Seven.JointSlide
open J15 J16 PS KS
open Ports (back)

variable {qs : List Q} {V : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)} {q : Q}
  {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

def Valid (qs : List Q) : ℕ → ℕ → List ℕ → List TRow → Prop
  | _,_,_,[] => True
  | _,_,_,(_,[])::_ => True
  | i,prev,last,(e,v::R)::Z =>
      ((qs.getD i dq).1.1 ≠ 0 → e = 0 →
        prev ≠ 1 ∧ (prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v)) ∧
        Valid qs (if e < 2 then i else i+1) (6-(v::R).length)
          ((v::R).getLast (List.cons_ne_nil _ _)) Z

theorem slot (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) :
    qs.getD Pre.length dq = q := by
  rw [M.hspec,M.len,List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
  rfl

theorem adjacent (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    {U Z : List TRow} {x : TRow} {v : List ℕ} {R : List (List ℕ)}
    (hs : S = U ++ x :: (0,v::R) :: Z) (hx : x.2 ≠ [])
    (h0 : (qs.getD Pre.length dq).1.1 ≠ 0) :
    6-x.2.length ≠ 1 ∧ (6-x.2.length ≤ 4 → 6-x.2.length = 0 ∨ R.length = 3 →
      ¬ x.2.getLast hx ~r back v) := by
  rw [slot M] at h0
  have hp := M.hS.1.1
  rw [IsPieceW, ite_eq_right h0] at hp
  obtain ⟨h,_,tag,_⟩ := hp
  have hs2 : 2 ≤ S.length := by
    simp only [hs,List.length_append,List.length_cons]
    omega
  have r := stiff M h0 hs2
  have le := h.size_le x (by simp [hs])
  constructor
  · intro hn
    obtain ⟨_,_,y,W,hy,ty⟩ := tight_of_stiff h tag r U _ _ hs (by omega)
    cases hy
    contradiction
  intro many bad
  exact right_banned h tag r hs hx (List.cons_ne_nil _ _) rfl (by omega)
    (by simp only [List.length_cons]; omega)

theorem suffix (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    {U Z tail : List TRow} {x : TRow} (hs : S = U ++ x :: Z) (hx : x.2 ≠ [])
    (ht : ∀ prev last, Valid qs Pre.length prev last tail) :
    Valid qs Pre.length (6-x.2.length) (x.2.getLast hx) (Z ++ tail) := by
  induction Z generalizing U x
  · exact ht _ _
  rename_i y Z ih
  rcases y with ⟨e,A⟩
  cases A
  · trivial
  rename_i v R
  constructor
  · intro hn he
    subst e
    exact adjacent M hs hx hn
  have he : e < 2 := by
    have piece := M.hS.1.1
    rw [IsPieceW] at piece
    have mem : (e,v::R) ∈ S := by simp [hs]
    split at piece
    · have h : e = 0 := piece.2.1 _ mem
      omega
    exact Nat.lt_succ_of_le (piece.2.2.1 _ mem)
  rw [ite_eq_left he]
  exact ih (U:=U++[x]) (x:=(e,v::R)) (by simp [hs]) (List.cons_ne_nil _ _)

theorem further (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) :
    ∀ prev last, Valid qs Pre.length prev last (flatJ Post) := by
  induction Post generalizing qpre Pre q S qpost
  · exact fun _ _ => True.intro
  rename_i L Post ih
  have hpost := M.hPost
  cases qpost
  · cases hpost
  rename_i q' qpost
  obtain ⟨hp,_⟩ := List.forall₂_cons.mp hpost
  obtain ⟨⟨t,R⟩,Z,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1.ne_nil
  intro prev last
  change Valid qs Pre.length prev last ((2,R) :: (Z ++ flatJ Post))
  cases R
  · trivial
  rename_i v R
  constructor
  · intro _ h
    contradiction
  have hj := suffix M.next (U:=[]) (x:=(t,v::R)) (Z:=Z) rfl (List.cons_ne_nil _ _) (ih M.next)
  rw [ite_eq_right (Nat.lt_irrefl 2)]
  simpa only [List.length_append,List.length_singleton] using hj

theorem allPieces {x : TRow} {Z : List TRow}
    (M : MinAtV 7 qs V W B qpre Pre q (x :: Z) qpost Post) (hx : x.2 ≠ []) :
    Valid qs Pre.length (6-x.2.length) (x.2.getLast hx) (Z ++ flatJ Post) := by
  exact suffix M (U:=[]) rfl hx (further M)

end SuperpermLowerBounds.Seven.JointSlide
