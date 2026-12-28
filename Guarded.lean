import Window
import Seven.TripleGuard

/- Apply the two existing first-ring symmetry checks separately in
   [8,8] and [9,15]. A replacement displaced below a window is charged
   to the earlier search. -/
namespace SuperpermLowerBounds.Seven.Grade
open PS J15 J16 S Seeds7
open scoped Classical
set_option maxHeartbeats 3200000

abbrev headQ (l u : ℕ) : Q := ((0,l,u),(7,1000))
abbrev lowQ (l u : ℕ) := [headQ l u,rear,line]
abbrev Low (l u : ℕ) := JV 7 (lowQ l u) 52 82 2
abbrev Prior (l : ℕ) := Low 8 (l-1)

structure Selected (l u : ℕ) (a x y : Piece7) : Prop where
  bad : CEV 7 (lowQ l u) 52 82 2 [a,x,y]
  least : ∀ Ls, CEV 7 (lowQ l u) 52 82 2 Ls → [a,x,y].flatten.length ≤ Ls.flatten.length
  nf : NF 7 (lowQ l u) 2 10 16 43 9 [a,x,y]
  nx : K16.NoJS 7 x
  ny : K16.NoJS 7 y

variable {l u : ℕ} {a x y b : Piece7}

theorem Selected.choose (h : Selected l u a x y) :
    ∃ z t, Selected l u a z t ∧ Choice a z := by
  let P (n : ℕ) := ∃ z w, Selected l u a z w ∧ firstCode z = n
  have ok : ∃ n, P n := ⟨_,x,y,h,rfl⟩
  obtain ⟨z,t,hz,eq⟩ := Nat.find_spec ok
  refine ⟨z,t,hz,?_⟩
  intro e he sub
  rw [eq]
  apply Nat.find_min' ok
  obtain ⟨hx,tail⟩ := List.forall₂_cons.mp (List.forall₂_cons.mp hz.bad.1).2
  have hy := (List.forall₂_cons.mp tail).1
  refine ⟨relabSeq e z,relabSeq e t,⟨Triple.move_right hz.bad he sub,?_,⟨?_,?_⟩,
    no_move he hx.1.1.isSeq hz.nx,no_move he hy.1.1.isSeq hz.ny⟩,rfl⟩
  · intro L hL
    simpa only [List.flatten_cons,List.length_append,length_relab] using hz.least L hL
  · intro d ring
    exact good_relab e (L:=t) (hz.nf.good d ring)
  intro f
  simp [lowQ] at f

theorem Selected.displaced (h : Selected l u a x y) (prev : Prior l)
    {M : ByteArray} (I : inv M (blocksR a)) (s : SeedMask.covers M (SeedMask.mask b) = true)
    (f : IsPieceCV 7 ringQ b) (short : b.length < a.length)
    (d : holesT 7 b ≤ holesT 7 a) (v : a.length + holesT 7 b ≤ b.length + holesT 7 a) :
    False := by
  obtain ⟨ha,t⟩ := List.forall₂_cons.mp h.bad.1
  have za : ∀ p ∈ a, p.1 = 0 := ha.1.1.2.1
  have zb : ∀ p ∈ b, p.1 = 0 := f.1.1.2.1
  have sub := marked ha.1.1.isSeq f.1.1.isSeq I s
  have dw : wtK 7 b ≤ wtK 7 a := by rw [ring_wt za,ring_wt zb]; exact d
  have dv : valK 7 a ≤ valK 7 b := by rw [ring_val za,ring_val zb]; omega
  have hi : holesT 7 a ≤ u := ha.1.1.2.2.2.2.2
  have low : 7 ≤ valK 7 a := (ha.1.2 rfl).1
  have top : valK 7 b ≤ 1000 := (f.1.2 rfl).2
  obtain ⟨i,p,n,q,lo,_⟩ := f.1.1
  by_cases inside : l ≤ holesT 7 b
  · have good : IsPieceCV 7 (headQ l u) b :=
      ⟨⟨⟨i,p,n,q,inside,d.trans hi⟩,fun _ => ⟨low.trans dv,top⟩⟩,f.2⟩
    exact Triple.dominate h.bad h.least good short dw dv sub
  have earlier : IsPieceV 7 (headQ 8 (l-1)) b :=
    ⟨⟨i,p,n,q,lo,by change holesT 7 b ≤ l-1; omega⟩,fun _ => ⟨low.trans dv,top⟩⟩
  have sh := Triple.swap ha.1.1.isSeq f.1.1.isSeq sub h.bad.2.1
  have wt := h.bad.2.2.1
  have val := h.bad.2.2.2
  have z := prev [b,x,y] (.cons earlier (t.imp (fun _ _ hp => hp.1))) sh (by simp at wt ⊢; omega)
  simp at val z
  omega

theorem Selected.accept {v : Word7} {vs : Batch7} {post : Piece7} {k : ℕ}
    (h : Selected l u a ((k,v::vs)::post) y) (hu : Audit) (prev : Prior l)
    {M : ByteArray} (I : inv M (blocksR a)) (g : Choice a ((k,v::vs)::post)) :
    SeedMask.take M 0 a.length (holesT 7 a) (encB 7 v) = true := by
  obtain ⟨h0,ht⟩ := List.forall₂_cons.mp h.bad.1
  have hx := (List.forall₂_cons.mp ht).1.1.1.isSeq
  have hv := hx.words (k,v::vs) List.mem_cons_self v List.mem_cons_self
  simp only [SeedMask.take,ne_eq,not_true_eq_false,ite_false]
  split
  · rename_i h8
    by_cases hc : SeedMask.covers M SeedMask.smallMask = true
    · have r := one_per_orbit hu h0.1.1.isSeq hv h8.1 h8.2 I hc g
      simp [r]
    simp [hc]
  split
  · rename_i h14
    apply rejected
    intro ht
    obtain ⟨m,hm,hit⟩ := List.any_eq_true.mp ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have pe := valid_letter (hu.2.2.1 e he)
    obtain ⟨ok,len,d⟩ := move_ok hu.1 (by decide) (by decide) (by decide) pe
    exact h.displaced prev I hit ok (by omega) (by omega) (by omega)
  split
  · rename_i h15
    apply rejected
    intro hit
    obtain ⟨ok,len,d⟩ := ring_ok hu.2.1 (by decide) (by decide) (by decide)
    exact h.displaced prev I hit ok (by omega) (by omega) (by omega)
  rfl

theorem Selected.allowed {kd : ℕ} {R : Batch7} {S : Piece7}
    (h : Selected l u ((kd,List.range' 1 7 :: R)::S) x y)
    (hu : Audit) (prev : Prior l) (g : Choice ((kd,List.range' 1 7 :: R)::S) x) :
    Allowed 0 1 (5-R.length) (List.range' 1 7 :: R) (S ++ flatJ [x,y]) := by
  obtain ⟨h0,ht⟩ := List.forall₂_cons.mp h.bad.1
  have hx := (List.forall₂_cons.mp ht).1.1.1
  have small : ∀ t ∈ S, t.1 < 2 := by
    intro t ht
    have z : ∀ y ∈ ((kd,List.range' 1 7 :: R)::S : Piece7), y.1 = 0 := h0.1.1.2.1
    rw [z t (List.mem_cons_of_mem _ ht)]
    decide
  obtain ⟨⟨j,L⟩,post,rfl⟩ := List.exists_cons_of_ne_nil hx.ne_nil
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil (hx.isSeq.pieces_ne _ List.mem_cons_self)
  intro _ A k v vs tail eq s M I
  simp only [flatJ,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,retag] at eq
  obtain ⟨rfl,e⟩ := Seeds7.boundary small s (le_refl 2) (by simp) eq
  have hw : w = v := (List.cons.inj (Prod.mk.inj e).2).1
  subst v
  have J : inv M (blocksR ((kd,List.range' 1 7 :: R)::S)) := I
  have r := h.accept hu prev J g
  rw [List.length_cons,show holesT 7 ((kd,List.range' 1 7 :: R)::S) = (5-R.length)+holesT 7 S from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at r
  rwa [Nat.add_comm 1]

theorem normalized (hu : Audit) (prev : Prior l) :
    Normal (lowQ l u) 2 10 16 43 9 52 82 2 := by
  intro hfail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl⟩ :=
    FastJ16Sound.exists_nf_noJS 2 10 16 43 9 (by simp [lowQ]) (by simp [lowQ]) hfail
  have two := List.Forall₂.length_eq h.1
  unfold lowQ at two
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  obtain ⟨y,rest,rfl⟩ := List.exists_cons_of_ne_nil (show tail ≠ [] from by
    intro z
    simp [z] at two)
  have last : rest = [] := by simpa using two.symm
  subst rest
  let a : Piece7 := (k,List.range' 1 7 :: R)::S
  have t : Selected l u a x y := ⟨h,m,n,no x (by simp),no y (by simp)⟩
  obtain ⟨z,w,hz,g⟩ := t.choose
  refine ⟨[a,z,w],hz.bad,hz.least,hz.nf,?_,k,R,S,[z,w],rfl,hz.allowed hu prev g⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl|rfl
  · exact no a List.mem_cons_self
  · exact hz.nx
  exact hz.ny

end SuperpermLowerBounds.Seven.Grade
