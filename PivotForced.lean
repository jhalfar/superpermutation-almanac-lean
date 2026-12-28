import PivotFour
import Safe

namespace SuperpermLowerBounds.Seven.Ports.Train
open PS (TRow IsSeq linksT holesT)
open K16 (tau2)

def Protected (L : List TRow) : Prop :=
  ∀ M : List TRow, IsSeq 7 M → (∀ t ∈ M, t.1 ≤ 1) → linksT M = linksT L →
    holesT 7 M + 6 = holesT 7 L → M.length + 5 = L.length → False

variable {L U V : List TRow} {x y a b c d : TRow}

theorem four (s : IsSeq 7 L) (tags : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    (e : L = U ++ x::a::b::c::d::y::V)
    (pa : a.1 = 0 ∧ a.2.length = 6) (pb : b.1 = 0 ∧ b.2.length = 6)
    (pc : c.1 = 0 ∧ c.2.length = 6) (pd : d.1 = 0 ∧ d.2.length = 6)
    (py : y.1 = 0) (hx : x.2 ≠ []) (hy : y.2 ≠ []) :
    y.2.head hy = tau2 7 (x.2.getLast hx) := by
  have ha := s.pieces_ne a (by simp [e])
  have hb := s.pieces_ne b (by simp [e])
  have hc := s.pieces_ne c (by simp [e])
  have hd := s.pieces_ne d (by simp [e])
  have xa := handoff s tags r e hx ha pa.1 (.inr pa.2)
  have ab := handoff s tags r (U:=U++[x]) (V:=c::d::y::V) (by simp [e]) ha hb pb.1 (.inl pa.2)
  have bc := handoff s tags r (U:=U++[x,a]) (V:=d::y::V) (by simp [e]) hb hc pc.1 (.inl pb.2)
  have cd := handoff s tags r (U:=U++[x,a,b]) (V:=y::V) (by simp [e]) hc hd pd.1 (.inl pc.2)
  have dy := handoff s tags r (U:=U++[x,a,b,c]) (V:=V) (by simp [e]) hd hy py (.inl pd.2)
  rw [(saturation s (x:=a) (by simp [e]) ha pa.2).1] at ab
  rw [(saturation s (x:=b) (by simp [e]) hb pb.2).1] at bc
  rw [(saturation s (x:=c) (by simp [e]) hc pc.2).1] at cd
  rw [(saturation s (x:=d) (by simp [e]) hd pd.2).1,cd,bc,ab,xa] at dy
  have u := s.words x (by simp [e]) _ (List.getLast_mem hx)
  have v := s.words y (by simp [e]) _ (List.head_mem hy)
  refine door_five u v ?_ (apart s (G:=[a,b,c,d]) e _ (List.getLast_mem hx) _ (List.head_mem hy))
  rw [dy]
  have size : ((tau2 7 (x.2.getLast hx)).take 5).length = 5 := by
    rw [List.length_take,(K16.permW_tau2 (by decide) u).2.1]
    rfl
  simp only [List.rotate_rotate]
  have z := List.rotate_length ((tau2 7 (x.2.getLast hx)).take 5)
  rw [size] at z
  exact z

theorem forbid (s : IsSeq 7 L) (tags : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L) (p : Protected L)
    (e : L = U ++ x::a::b::c::d::y::V)
    (pa : a.1 = 0 ∧ a.2.length = 6) (pb : b.1 = 0 ∧ b.2.length = 6)
    (pc : c.1 = 0 ∧ c.2.length = 6) (pd : d.1 = 0 ∧ d.2.length = 6)
    (py : y.1 = 0) : False := by
  have door := four s tags r e pa pb pc pd py (s.pieces_ne _ (by simp [e])) (s.pieces_ne _ (by simp [e]))
  subst L
  have ok := Splice.legal (G:=[a,b,c,d]) s _ _ door
  have z := ok.size_le (Splice.glue x y) (by simp)
  simp only [Splice.glue,List.length_append] at z
  apply p _ ok
  · intro t h
    rcases List.mem_append.mp h with h | h
    · exact tags t (by simp [h])
    rcases List.mem_cons.mp h with rfl | h
    · exact tags x (by simp)
    exact tags t (by simp [h])
  · cases U <;> simp [PS.linksT,Splice.glue,List.countP_cons,pa.1,pb.1,pc.1,pd.1,py]
  · simp only [PS.holesT_append,PS.holesT_cons,Splice.glue,List.length_append,
      pa.2,pb.2,pc.2,pd.2]
    omega
  simp only [List.length_append,List.length_cons]
  omega

theorem safe (s : IsSeq 7 L) (tags : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L) (p : Protected L)
    {F : List TRow} (e : L = U ++ x :: (F ++ V)) (few : F.length ≤ 4)
    (full : ∀ t ∈ F, t.1 = 0 ∧ t.2.length = 6) : Safe F.length V := by
  induction V generalizing U x F
  · trivial
  rename_i y V ih
  have bound : y.1 = 0 → F.length < 4 := by
    intro hy
    by_contra n
    have z : F.length = 4 := by omega
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, F = [a,b,c,d] := by
      match F,z with
      | a::b::c::d::[], _ => exact ⟨a,b,c,d,rfl⟩
      | [], h | [_], h | [_,_], h | [_,_,_], h | _::_::_::_::_::_, h =>
        simp at h
    exact forbid s tags r p (U:=U) (x:=x) (y:=y) (a:=a) (b:=b) (c:=c) (d:=d) (V:=V) e
      (full a (by simp)) (full b (by simp)) (full c (by simp)) (full d (by simp)) hy
  refine ⟨bound,?_⟩
  split
  · rename_i h
    have z := ih (U:=U) (x:=x) (F:=F++[y]) (by simp [e]) (by simp; exact bound h.1)
      (by
        intro t ht
        rcases List.mem_append.mp ht with h'|h'
        · exact full _ h'
        rwa [List.mem_singleton.mp h'])
    simpa using z
  exact ih (U:=U++x::F) (x:=y) (F:=[]) (by simp [e]) (by simp) (by simp)

theorem start_safe {R : List TRow} (s : IsSeq 7 (x::R))
    (tags : ∀ t ∈ x::R, t.1 ≤ 1) (r : Rigid (x::R)) (p : Protected (x::R)) :
    Safe 0 R :=
  safe s tags r p (U:=[]) (x:=x) (F:=[]) (V:=R) rfl (by simp) (by simp)

end SuperpermLowerBounds.Seven.Ports.Train
