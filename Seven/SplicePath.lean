import Seven.Splice

namespace SuperpermLowerBounds.Seven.Splice
open S (PermW)
open PS (TRow)
open J15 (IsPieceW)
open J16 (MinAtV Q dq)
open K16 (tau2)

variable {U : List TRow} {x : TRow}
variable {qs : List Q} {Z : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)} {q : Q}
  {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

def Trace (U : List TRow) (n : ℕ) (u : List ℕ) : Prop :=
  n ≤ U.length → ∃ A x D, U = A ++ x :: D ∧ D.length+1 = n ∧
    ∃ nx : x.2 ≠ [], x.2.getLast nx = u

theorem newest {w : List ℕ} (hx : x.2 ≠ []) (eq : x.2.getLast hx = w) :
    Trace (U++[x]) 1 w := by
  intro _
  exact ⟨U,x,[],rfl,rfl,hx,eq⟩

theorem Trace.push {u : List ℕ} {n : ℕ} (h : Trace U n u) (x : TRow) :
    Trace (U++[x]) (n+1) u := by
  intro len
  simp only [List.length_append,List.length_singleton] at len
  obtain ⟨A,z,D,rfl,nd,hz,eq⟩ := h (by omega)
  exact ⟨A,z,D++[x],by simp,by simp [nd],hz,eq⟩

def Ready (qs : List Q) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List TRow → Prop
  | _,_,_,_,_,_,_,[] => True
  | _,_,_,_,_,_,_,(_,[])::_ => True
  | i,r,a,b,c,d,last,(e,v::R)::Z =>
      (e < 2 → (qs.getD i dq).1.1 ≠ 0 → 5 ≤ r → PermW 7 a ∧ v ≠ tau2 7 a) ∧
        Ready qs (if e < 2 then i else i+1) (if e < 2 then r+1 else 1)
          b c d last ((v::R).getLast (List.cons_ne_nil _ _)) Z

theorem suffix (M : MinAtV 7 qs Z W B qpre Pre q S qpost Post)
    {R tail : List TRow} (eq : S = U ++ x :: R) (hx : x.2 ≠ [])
    (tailOk : ∀ a b c d last r, Ready qs Pre.length r a b c d last tail)
    {a b c d : List ℕ} (a4 : Trace U 4 a) (b3 : Trace U 3 b)
    (c2 : Trace U 2 c) (d1 : Trace U 1 d) :
    Ready qs Pre.length (U.length+1) a b c d (x.2.getLast hx) (R++tail) := by
  induction R generalizing U x a b c d
  · exact tailOk _ _ _ _ _ _
  rename_i y R ih
  rcases y with ⟨e,A⟩
  cases A
  · trivial
  rename_i v row
  constructor
  · intro _ hn hr
    rw [JointSlide.slot M] at hn
    obtain ⟨F,z,D,rfl,nd,hz,rfl⟩ := a4 (by omega)
    have hp := M.hS.1.1
    rw [IsPieceW, ite_eq_right hn] at hp
    have hzv := hp.1.words z (by simp [eq]) _ (List.getLast_mem hz)
    refine ⟨hzv,?_⟩
    exact forbid (U:=F) (x:=z) (G:=D++[x]) (y:=(e,v::row)) (V:=R) M hn (by simpa using eq) (by simp; omega) hz (List.cons_ne_nil _ _)
  have he : e < 2 := by
    have piece := M.hS.1.1
    rw [IsPieceW] at piece
    have mem : (e,v::row) ∈ S := by simp [eq]
    split at piece
    · have h : e = 0 := piece.2.1 _ mem
      omega
    exact Nat.lt_succ_of_le (piece.2.2.1 _ mem)
  rw [ite_eq_left he,ite_eq_left he]
  have nextState := ih (U:=U++[x]) (x:=(e,v::row)) (by simp [eq]) (List.cons_ne_nil _ _) (b3.push x) (c2.push x) (d1.push x) (newest hx rfl)
  rw [List.length_append,List.length_singleton] at nextState
  exact nextState

theorem further (M : MinAtV 7 qs Z W B qpre Pre q S qpost Post) :
    ∀ a b c d last r, Ready qs Pre.length r a b c d last (J15.flatJ Post) := by
  induction Post generalizing qpre Pre q S qpost
  · exact fun _ _ _ _ _ _ => True.intro
  rename_i L Post ih
  have hpost := M.hPost
  cases qpost
  · cases hpost
  rename_i q' qpost
  obtain ⟨hp,_⟩ := List.forall₂_cons.mp hpost
  obtain ⟨⟨t,R⟩,Y,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1.ne_nil
  intro a b c d last r
  change Ready qs Pre.length r a b c d last ((2,R) :: (Y ++ J15.flatJ Post))
  cases R
  · trivial
  rename_i v row
  constructor
  · intro hn
    exact (Nat.lt_irrefl 2 hn).elim
  have nextState := suffix M.next (U:=[]) (x:=(t,v::row)) (R:=Y) rfl (List.cons_ne_nil _ _) (ih M.next)
    (a:=b) (b:=c) (c:=d) (d:=last) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  rw [ite_eq_right (Nat.lt_irrefl 2),ite_eq_right (Nat.lt_irrefl 2)]
  simpa only [List.length_append,List.length_singleton,List.length_nil] using nextState

theorem allPieces {Y : List TRow}
    (M : MinAtV 7 qs Z W B qpre Pre q (x :: Y) qpost Post) (hx : x.2 ≠ [])
    (a b c d : List ℕ) :
    Ready qs Pre.length 1 a b c d (x.2.getLast hx) (Y ++ J15.flatJ Post) := by
  exact suffix M (U:=[]) rfl hx (further M) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)

end SuperpermLowerBounds.Seven.Splice
