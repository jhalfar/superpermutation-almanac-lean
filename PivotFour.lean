import Fast7.Slide
import Seven.Splice

/- The five-symbol projection of a light seam incident to a full row
   is a single rotation. Four intervening full rows therefore force a
   door and a contraction. This file uses the original row words. -/
namespace SuperpermLowerBounds.Seven.Ports.Train
open PS (TRow IsSeq linksT holesT)
open K16 (tau2)
open S (PermW WLink)

theorem tail_two {a b : ℕ} {v : List ℕ} (p : v.Perm [a,b]) :
    v = [a,b] ∨ v = [b,a] := by
  obtain ⟨c,d,rfl⟩ := S.list_len2 (p.length_eq.trans rfl)
  have m := p.subset List.mem_cons_self
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with e|e <;> subst c
  · have := List.perm_singleton.mp p.cons_inv
    left
    rw [this]
  have z : [b,d].Perm [b,a] := p.trans (List.Perm.swap _ _ _)
  have := List.perm_singleton.mp z.cons_inv
  right
  rw [this]

theorem tail_three {g a b : ℕ} {v : List ℕ} (p : v.Perm [g,a,b]) :
    v = [g,a,b] ∨ v = [g,b,a] ∨ v = [a,g,b] ∨ v = [a,b,g] ∨
    v = [b,g,a] ∨ v = [b,a,g] := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < v.length by rw [p.length_eq]; simp))
  have m := p.subset List.mem_cons_self
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with e|e|e <;> subst x
  · rcases tail_two p.cons_inv with rfl|rfl <;> simp
  · have z : (a::l).Perm [a,g,b] := p.trans (List.Perm.swap _ _ _)
    rcases tail_two z.cons_inv with rfl|rfl <;> simp
  have z : (b::l).Perm [b,g,a] :=
    p.trans ((List.Perm.cons g (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  rcases tail_two z.cons_inv with rfl|rfl <;> simp

theorem rearrange {x y : List ℕ} (a : PermW 7 x) (b : PermW 7 y) : x.Perm y :=
  (List.perm_ext_iff_of_nodup a.1 b.1).mpr fun c => (a.2.2 c).trans (b.2.2 c).symm

theorem seven {q : List ℕ} (h : PermW 7 q) :
    ∃ a b c d e f g, q = [a,b,c,d,e,f,g] := by
  obtain ⟨a,b,c,d,g,Z,e,l⟩ := K16.decomp5 (k:=7) (by decide) h.2.1
  obtain ⟨i,j,rfl⟩ := S.list_len2 l
  exact ⟨a,b,c,d,i,j,g,e⟩

theorem rotate_five {q v : List ℕ} (w : PermW 7 q) (y : PermW 7 v)
    (link : WLink 7 3 q v) (a : ¬ q ~r v) (b : ¬ q ~r back v)
    (c : ¬ v ~r tau2 7 q) (d : v ≠ tau2 7 (tau2 7 q)) :
    v.take 5 = ((tau2 7 q).take 5).rotate 1 := by
  obtain ⟨u,r,s,t,i,j,z,rfl⟩ := seven w
  have e : [s,t,i,j] ++ v.drop 4 = v := by
    have r : [s,t,i,j] = v.take 4 := link
    rw [r,List.take_append_drop]
  have p : ([s,t,i,j] ++ v.drop 4).Perm [s,t,i,j,z,u,r] := by
    rw [e]
    exact rearrange y (w.rotate 2)
  have k := tail_three (v:=v.drop 4) p.cons_inv.cons_inv.cons_inv.cons_inv
  rcases k with k|k|k|k|k|k <;> rw [k] at e <;> subst v
  · exact (a ⟨2,rfl⟩).elim
  · exfalso
    apply b
    refine ⟨1,?_⟩
    simp only [back,List.cons_append,List.nil_append,turn7]
    rfl
  · exact (c ⟨6,rfl⟩).elim
  · exact (d rfl).elim
  · rfl
  rfl

theorem door_five {q v : List ℕ} (w : PermW 7 q) (y : PermW 7 v)
    (e : v.take 5 = (tau2 7 q).take 5) (d : ¬ q ~r v) : v = tau2 7 q := by
  obtain ⟨a,b,c,i,j,f,g,rfl⟩ := seven w
  have h : [b,c,i,j,f] ++ v.drop 5 = v := by
    have t : v.take 5 = [b,c,i,j,f] := e
    rw [←t,List.take_append_drop]
  have p : ([b,c,i,j,f] ++ v.drop 5).Perm [b,c,i,j,f,a,g] := by
    rw [h]
    exact rearrange y (K16.permW_tau2 (by decide) w)
  rcases tail_two (v:=v.drop 5) p.cons_inv.cons_inv.cons_inv.cons_inv.cons_inv with k|k
  · rw [k] at h
    exact h.symm
  rw [k] at h
  exact (d ⟨1,h⟩).elim

variable {L U V G : List TRow} {x y : TRow}

theorem apart (s : IsSeq 7 L) (e : L = U ++ x :: (G ++ y :: V)) :
    ∀ q ∈ x.2, ∀ v ∈ y.2, ¬ q ~r v := by
  have c := s.classes
  rw [e] at c
  simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons] at c
  intro q hq v hv
  exact (List.pairwise_append.mp (List.pairwise_append.mp c).2.1).2.2 q hq v
    (List.mem_append_right _ (List.mem_append_left _ hv))

theorem saturation (s : IsSeq 7 L) (m : x ∈ L) (n : x.2 ≠ []) (l : x.2.length = 6) :
    tau2 7 (x.2.getLast n) = x.2.head n ∧
    ∀ w ∈ x.2, tau2 7 w ∈ x.2 := by
  have sub : List.Sublist [x] L := by simpa using m
  have pw : x.2.Pairwise (fun a b => ¬ a ~r b) := by
    simpa using s.classes.sublist (List.Sublist.flatten (sub.map Prod.snd))
  have endPt := K16.tau2_getLast_row (by decide) n (s.words x m) (s.doors x m) pw l
  have links := S.door_chain (show 3 ≤ 7 by decide) x.2 (s.words x m) (s.doors x m) pw
  refine ⟨endPt,?_⟩
  intro w hw
  obtain ⟨A,B,h⟩ := List.append_of_mem hw
  cases B with
  | nil =>
      have t : x.2.getLast n = w := by simp [h]
      rw [← t,endPt]
      exact List.head_mem n
  | cons v B =>
      rw [h] at links ⊢
      have z : v = tau2 7 w := (List.isChain_cons_cons.mp (List.isChain_append.mp links).2.1).1
      rw [← z]
      simp

theorem transfer (s : IsSeq 7 L) (tags : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    (e : L = U ++ x::y::V) (hx : x.2 ≠ []) (hy : y.2 ≠ [])
    (lit : y.1 = 0) (long : y.2.length = 6) :
    ¬ y.2.head hy ~r tau2 7 (x.2.getLast hx) := by
  rcases x with ⟨a,A⟩
  rcases y with ⟨b,B⟩
  change b = 0 at lit
  subst b
  change B ≠ [] at hy
  obtain ⟨v,B,rfl⟩ := List.exists_cons_of_ne_nil hy
  change (v::B).length = 6 at long
  rw [List.length_cons] at long
  exact cannot s tags r e hx (List.ne_nil_of_length_pos (by omega)) (.inr (by omega))

theorem handoff (s : IsSeq 7 L) (tags : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    (e : L = U ++ x::y::V) (hx : x.2 ≠ []) (hy : y.2 ≠ [])
    (lit : y.1 = 0) (one : x.2.length = 6 ∨ y.2.length = 6) :
    (y.2.head hy).take 5 = ((tau2 7 (x.2.getLast hx)).take 5).rotate 1 := by
  have xm : x ∈ L := by simp [e]
  have ym : y ∈ L := by simp [e]
  have hq := List.getLast_mem hx
  have hv := List.head_mem hy
  have d := apart s (G:=[]) e
  have link := (s.infix ⟨U,V,by simp [e]⟩ : IsSeq 7 [x,y]).links
  refine rotate_five (s.words x xm _ hq) (s.words y ym _ hv)
    ((List.isChain_pair.mp link hx hy).1 lit) (d _ hq _ hv) ?_ ?_ ?_
  · rcases one with a|b
    · exact right_banned s tags r e hx hy lit (by omega) (.inl a)
    have z := (saturation s ym hy b).2
    exact d _ hq _ (z _ (z _ (z _ (z _ (z _ hv)))))
  · rcases one with a|b
    · exact fun col => d _ ((saturation s xm hx a).2 _ hq) _ hv col.symm
    exact transfer s tags r e hx hy lit b
  intro t
  rcases one with a|b
  · have z := (saturation s xm hx a).2
    exact d _ (z _ (z _ hq)) _ hv ⟨0,by rw [List.rotate_zero]; exact t.symm⟩
  have z := (saturation s ym hy b).2
  have v := z _ (z _ (z _ (z _ hv)))
  rw [t] at v
  have roll : tau2 7 (tau2 7 (tau2 7 (tau2 7 (tau2 7 (tau2 7 (x.2.getLast hx)))))) =
      x.2.getLast hx := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := seven (s.words x xm _ hq)
    rw [h]
    simp only [turn7]
  rw [roll] at v
  exact d _ hq _ v (List.IsRotated.refl _)

end SuperpermLowerBounds.Seven.Ports.Train
