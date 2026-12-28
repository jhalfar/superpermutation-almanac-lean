import DualReplace
import Short

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 S Seeds7
set_option maxHeartbeats 3200000

def Found : Prop :=
  ∃ Ls, CEV 7 spec 52 82 2 Ls ∧
    (∀ Ls', CEV 7 spec 52 82 2 Ls' → Ls.flatten.length ≤ Ls'.flatten.length) ∧
    NF 7 spec 2 10 16 43 9 Ls ∧ (∀ L ∈ Ls, K16.NoJS 7 L) ∧
    ∃ kd0 R1 S1 Post1, Ls = ((kd0,List.range' 1 7 :: R1)::S1)::Post1 ∧
      Allowed 0 1 (5-R1.length) (List.range' 1 7) (List.range' 1 7 :: R1) (S1 ++ flatJ Post1)

theorem found {kd : ℕ} {R : Batch7} {S x y : Piece7}
    (h : Main ((kd,List.range' 1 7 :: R)::S) x y)
    (n : K16.NoJS 7 ((kd,List.range' 1 7 :: R)::S))
    (ok : Seeds7.Allowed 0 1 (5-R.length) (List.range' 1 7 :: R) (S ++ flatJ [x,y]))
    (last : Last ((kd,List.range' 1 7 :: R)::S) x) : Found := by
  let a : Piece7 := (kd,List.range' 1 7 :: R)::S
  obtain ⟨ha,t⟩ := List.forall₂_cons.mp h.bad.1
  obtain ⟨hx,t⟩ := List.forall₂_cons.mp t
  have hy := (List.forall₂_cons.mp t).1
  refine ⟨[a,x,y],h.bad,h.least,h.nf,?_,kd,R,S,[x,y],rfl,⟨ok,path ha hx hy last⟩⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl|rfl
  · exact n
  · exact h.nx
  exact h.ny

theorem start {kd : ℕ} {R : Batch7} {S x y : Piece7}
    (h : Main ((kd,List.range' 1 7 :: R)::S) x y)
    (good : ∀ M, SeedMask.take M 0 ((kd,List.range' 1 7 :: R)::S).length
      (holesT 7 ((kd,List.range' 1 7 :: R)::S)) (codeOf x) = true) :
    Seeds7.Allowed 0 1 (5-R.length) (List.range' 1 7 :: R) (S ++ flatJ [x,y]) := by
  obtain ⟨h0,ht⟩ := List.forall₂_cons.mp h.bad.1
  have hx := (List.forall₂_cons.mp ht).1.1.1
  have small : ∀ t ∈ S, t.1 < 2 := by
    intro t ht
    have d := h0.1.1.le_one t (List.mem_cons_of_mem _ ht)
    omega
  obtain ⟨⟨j,L⟩,post,rfl⟩ := List.exists_cons_of_ne_nil hx.ne_nil
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil (hx.isSeq.pieces_ne _ List.mem_cons_self)
  intro _ U k v vs tail eq s M _
  simp only [flatJ,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,retag] at eq
  obtain ⟨rfl,e⟩ := Seeds7.boundary small s (le_refl 2) (by simp) eq
  have hw : w = v := (List.cons.inj (Prod.mk.inj e).2).1
  subst v
  have r := good M
  rw [List.length_cons,show holesT 7 ((kd,List.range' 1 7 :: R)::S) = (5-R.length)+holesT 7 S from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at r
  rwa [Nat.add_comm 1]

theorem standard {f : Form} {y : Piece7} (p : Main A f.piece y)
    (n : K16.NoJS 7 A) (g : Good f) (m : f ∈ forms) : Found := by
  have q : ∀ M, SeedMask.take M 0 A.length (holesT 7 A) (codeOf f.piece) = true := by
    intro M
    have eq := g.2.2.2.2.2.2.1
    have r := g.2.2.2.2.2.2.2.1
    rw [← eq,SeedMask.take]
    simp only [ne_eq,not_true_eq_false,ite_false]
    rw [ite_eq_left (show A.length = 16 ∧ holesT 7 A = 8 by decide +kernel),r]
    simp
  have z : Last A f.piece := fun M _ => g.persist m M
  have e : ∃ kd R S, A = ((kd,List.range' 1 7 :: R)::S : Piece7) :=
    ⟨0,(SeedMask.line [1,2,3,4,5,6,7] 6).tail,A.tail,rfl⟩
  obtain ⟨kd,R,S,eq⟩ := e
  rw [eq] at p n q z
  exact found p n (start p q) z

theorem normalize (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX)
    (cert : Seeds7.Audit) (book : Audit) :
    Normal spec 2 10 16 43 9 52 82 2 := by
  intro fail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl,old⟩ :=
    Grade.normalized (l:=8) (u:=8) cert Grade.none fail
  have two := List.Forall₂.length_eq h.1
  unfold Grade.lowQ at two
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  obtain ⟨y,rest,rfl⟩ := List.exists_cons_of_ne_nil (show tail ≠ [] from by
    intro z
    simp [z] at two)
  have last : rest = [] := by simpa using two.symm
  subst rest
  let a : Piece7 := (k,List.range' 1 7 :: R)::S
  have p : Main a x y := ⟨h,m,n,no x (by simp),no y (by simp)⟩
  by_cases ok : Last a x
  · exact found p (no a List.mem_cons_self) old ok
  unfold Last at ok
  push Not at ok
  obtain ⟨M,I,deny⟩ := ok
  obtain ⟨m,hm,t⟩ : ∃ m ∈ moves, reject M x.length (holesT 7 x) (make m) = true := by
    unfold accept at deny
    split at deny
    · simp at deny
      obtain ⟨t,mt,ok⟩ := deny.2
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mt
      exact ⟨a,ma,ok⟩
    exact (deny rfl).elim
  have v := book.2.2 m hm
  have g := book.2.1 _ v.mem
  exact standard (replace p (help p hT hK full) cert v g I t) (clean_ok book.1) g v.mem

end SuperpermLowerBounds.Seven.Dual
