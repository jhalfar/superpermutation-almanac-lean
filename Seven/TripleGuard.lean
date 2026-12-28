import Seven.SeedGuard

namespace SuperpermLowerBounds.Seven.Seeds7.Triple
open PS J15 J16 S
open scoped Classical
set_option maxHeartbeats 3200000
abbrev front : Q := ((0,8,41),(7,1000))
abbrev rear : Q := ((0,8,82),(7,1000))
abbrev seq5 : Q := ((6,0,0),(-1000,1000))
abbrev spec : List Q := [front,rear,seq5]

theorem price {a : Piece7} {xs : List Piece7} {B : ℕ} (h : IsSeq 7 a) :
    Sh B (a::xs) ↔
      (blocksR xs.flatten).length +
        (labels (blocksR a) ∩ labels (blocksR xs.flatten)).card ≤
        (labels (blocksR xs.flatten)).card + B := by
  have t := Finset.card_union_add_card_inter (labels (blocksR a)) (labels (blocksR xs.flatten))
  rw [inject a h] at t
  unfold Sh
  rw [List.flatten_cons,blocksR_append,List.length_append]
  rw [show clsCount (blocksR a ++ blocksR xs.flatten) =
      (labels (blocksR a) ∪ labels (blocksR xs.flatten)).card from by
    simp only [clsCount,labels,List.map_append,List.toFinset_append]]
  omega

theorem swap {a b : Piece7} {xs : List Piece7} {B : ℕ}
    (h : IsSeq 7 a) (f : IsSeq 7 b) (le : labels (blocksR b) ⊆ labels (blocksR a))
    (s : Sh B (a::xs)) : Sh B (b::xs) := by
  refine (price f).mpr ?_
  have sub : labels (blocksR b) ∩ labels (blocksR xs.flatten) ⊆
      labels (blocksR a) ∩ labels (blocksR xs.flatten) := by
    intro w hw
    exact Finset.mem_inter.mpr ⟨le (Finset.mem_inter.mp hw).1,(Finset.mem_inter.mp hw).2⟩
  exact le_trans (Nat.add_le_add_left (Finset.card_le_card sub) _) ((price h).mp s)

theorem dominate {a b x y : Piece7} {B W : ℕ} {V : ℤ} {q p r : Q}
    (h : CEV 7 [q,p,r] V W B [a,x,y])
    (m : ∀ Ls, CEV 7 [q,p,r] V W B Ls → [a,x,y].flatten.length ≤ Ls.flatten.length)
    (f : IsPieceCV 7 q b) (l : b.length < a.length)
    (d : wtK 7 b ≤ wtK 7 a) (v : valK 7 a ≤ valK 7 b)
    (sub : labels (blocksR b) ⊆ labels (blocksR a)) : False := by
  obtain ⟨hx,ys,low,hi⟩ := h
  obtain ⟨ha,hx⟩ := List.forall₂_cons.mp hx
  have sh := swap ha.1.1.isSeq f.1.1.isSeq sub ys
  have bad : CEV 7 [q,p,r] V W B [b,x,y] := by
    refine ⟨.cons f hx,sh,?_,?_⟩
    · simp at low ⊢
      omega
    · simp at hi ⊢
      omega
  have := m [b,x,y] bad
  simp at this
  omega

theorem move_right {q p r : Q} {B W : ℕ} {V : ℤ} {a x y : Piece7} {e : Word7}
    (h : CEV 7 [q,p,r] V W B [a,x,y]) (he : PermW 7 e)
    (sub : labels (blocksR a) ⊆ labels (blocksR (relabSeq e a))) :
    CEV 7 [q,p,r] V W B [a,relabSeq e x,relabSeq e y] := by
  have g : CEV 7 [q,p,r] V W B [relabSeq e a,relabSeq e x,relabSeq e y] := (h.relabel he).1
  obtain ⟨ha,hx⟩ := List.forall₂_cons.mp h.1
  obtain ⟨hga,hgx⟩ := List.forall₂_cons.mp g.1
  have sh := swap hga.1.1.isSeq ha.1.1.isSeq sub g.2.1
  refine ⟨.cons ha hgx,sh,?_,?_⟩
  · simpa only [List.map_cons,List.map_nil,wtK_relab] using h.2.2.1
  · simpa only [List.map_cons,List.map_nil,valK_relab] using h.2.2.2

def Suitable (B W pa pb ph : ℕ) (V : ℤ) (a x y : Piece7) : Prop :=
  CEV 7 spec V W B [a,x,y] ∧
  NF 7 spec 2 pa pb ph 9 [a,x,y] ∧ K16.NoJS 7 x ∧ K16.NoJS 7 y ∧
  (∀ Ls, CEV 7 spec V W B Ls → [a,x,y].flatten.length ≤ Ls.flatten.length)

theorem Suitable.rename {B W pa pb ph : ℕ} {V : ℤ} {a x y : Piece7} {e : Word7}
    (h : Suitable B W pa pb ph V a x y) (he : PermW 7 e)
    (sub : labels (blocksR a) ⊆ labels (blocksR (relabSeq e a))) :
    Suitable B W pa pb ph V a (relabSeq e x) (relabSeq e y) := by
  obtain ⟨ce,nf,no,noy,m⟩ := h
  obtain ⟨hx,tail⟩ := List.forall₂_cons.mp (List.forall₂_cons.mp ce.1).2
  have hy := (List.forall₂_cons.mp tail).1
  refine ⟨move_right ce he sub,⟨?_,?_⟩,no_move he hx.1.1.isSeq no,no_move he hy.1.1.isSeq noy,?_⟩
  · intro l ring
    exact good_relab e (L:=y) (nf.good l ring)
  · intro f
    simp [spec] at f
  intro L hL
  simpa only [List.flatten_cons,List.length_append,length_relab] using m L hL

theorem minimal {B W pa pb ph : ℕ} {V : ℤ} {a x y : Piece7}
    (h : Suitable B W pa pb ph V a x y) :
    ∃ z t, Suitable B W pa pb ph V a z t ∧ Choice a z := by
  let P (n : ℕ) := ∃ z w, Suitable B W pa pb ph V a z w ∧ firstCode z = n
  have ok : ∃ n, P n := ⟨_,x,y,h,rfl⟩
  obtain ⟨z,t,hz,eq⟩ := Nat.find_spec ok
  refine ⟨z,t,hz,?_⟩
  intro e he sub
  rw [eq]
  exact Nat.find_min' ok ⟨_,_,hz.rename he sub,rfl⟩

theorem enough {a x y b : Piece7} {B W pa pb ph : ℕ} {V : ℤ} {M : ByteArray}
    (h : Suitable B W pa pb ph V a x y)
    (I : inv M (blocksR a)) (s : SeedMask.covers M (SeedMask.mask b) = true)
    (f : IsPieceCV 7 ringQ b) (l : b.length < a.length)
    (d : holesT 7 b ≤ holesT 7 a) (v : a.length + holesT 7 b ≤ b.length + holesT 7 a) :
    False := by
  have ha := (List.forall₂_cons.mp h.1.1).1
  have za : ∀ t ∈ a, t.1 = 0 := ha.1.1.2.1
  have zb : ∀ t ∈ b, t.1 = 0 := f.1.1.2.1
  have sub := marked ha.1.1.isSeq f.1.1.isSeq I s
  have good : IsPieceCV 7 front b := by
    obtain ⟨hb,r⟩ := f
    obtain ⟨i,p,n,q,lo,hi⟩ := hb.1
    refine ⟨⟨⟨i,p,n,q,lo,hi.trans (by decide : 15 ≤ 41)⟩,?_⟩,r⟩
    intro _
    have low : 7 ≤ valK 7 a := (ha.1.2 rfl).1
    have top : valK 7 b ≤ 1000 := (hb.2 rfl).2
    rw [ring_val za] at low
    refine ⟨?_,top⟩
    rw [ring_val zb]
    change 7 ≤ _
    omega
  apply dominate h.1 h.2.2.2.2 good l _ _ sub
  · rw [ring_wt za,ring_wt zb]
    exact d
  rw [ring_val za,ring_val zb]
  omega

theorem take_ok {a y : Piece7} {v : Word7} {vs : Batch7} {post : Piece7} {k : ℕ}
    {B W pa pb ph : ℕ} {V : ℤ} {M : ByteArray}
    (hu : Audit) (h : Suitable B W pa pb ph V a ((k,v::vs)::post) y)
    (I : inv M (blocksR a)) (g : Choice a ((k,v::vs)::post)) :
    SeedMask.take M 0 a.length (holesT 7 a) (encB 7 v) = true := by
  obtain ⟨h0,ht⟩ := List.forall₂_cons.mp h.1.1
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
    exact enough h I hit ok (by omega) (by omega) (by omega)
  split
  · rename_i h15
    apply rejected
    intro hit
    obtain ⟨ok,len,d⟩ := ring_ok hu.2.1 (by decide) (by decide) (by decide)
    exact enough h I hit ok (by omega) (by omega) (by omega)
  rfl

theorem start {B W pa pb ph : ℕ} {V : ℤ} {kd : ℕ} {R : Batch7} {S x y : Piece7}
    (hu : Audit)
    (h : Suitable B W pa pb ph V ((kd,List.range' 1 7 :: R)::S) x y)
    (g : Choice ((kd,List.range' 1 7 :: R)::S) x) :
    Allowed 0 1 (5-R.length) (List.range' 1 7 :: R) (S ++ flatJ [x,y]) := by
  obtain ⟨h0,ht⟩ := List.forall₂_cons.mp h.1.1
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
  obtain ⟨rfl,e⟩ := boundary small s (le_refl 2) (by simp) eq
  have hw : w = v := (List.cons.inj (Prod.mk.inj e).2).1
  subst v
  have J : inv M (blocksR ((kd,List.range' 1 7 :: R)::S)) := I
  have r := take_ok hu h J g
  rw [List.length_cons,show holesT 7 ((kd,List.range' 1 7 :: R)::S) = (5-R.length)+holesT 7 S from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at r
  rwa [Nat.add_comm 1]

theorem normalized (hu : Audit) (pa pb ph : ℕ) (V : ℤ) (W B : ℕ) :
    Normal spec 2 pa pb ph 9 V W B := by
  intro hfail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl⟩ :=
    FastJ16Sound.exists_nf_noJS 2 pa pb ph 9 (by simp [spec]) (by simp [spec]) hfail
  have two := List.Forall₂.length_eq h.1
  unfold spec at two
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  obtain ⟨y,rest,rfl⟩ := List.exists_cons_of_ne_nil (show tail ≠ [] from by
    intro z
    simp [z] at two)
  have last : rest = [] := by simpa using two.symm
  subst rest
  let a : Piece7 := (k,List.range' 1 7 :: R)::S
  have t : Suitable B W pa pb ph V a x y :=
    ⟨h,n,no x (by simp),no y (by simp),m⟩
  obtain ⟨z,w,hz,g⟩ := minimal t
  refine ⟨[a,z,w],hz.1,hz.2.2.2.2,hz.2.1,?_,k,R,S,[z,w],rfl,start hu hz g⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl|rfl
  · exact no a List.mem_cons_self
  · exact hz.2.2.1
  exact hz.2.2.2.1

end SuperpermLowerBounds.Seven.Seeds7.Triple
