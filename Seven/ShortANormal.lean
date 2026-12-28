import Seven.SeedGuard
import Seven.Fence

namespace SuperpermLowerBounds.Seven.ShortA
open S PS J15 J16 Seeds7
set_option maxHeartbeats 3200000

abbrev headQ (l u : Nat) : Q := ((0,l,u),(-1000,1000))

def Earlier (l : Nat) : Prop :=
  ∀ d, 8 ≤ d → d < l → JV 7 [headQ d d,pathQ] 46 89 1

variable {l u : Nat}

theorem displace {a b x : Piece7} {M : ByteArray} (prior : Earlier l)
    (h : Suitable (headQ l u) pathQ 1 89 10 15 40 46 a x)
    (I : inv M (blocksR a)) (s : SeedMask.covers M (SeedMask.mask b) = true)
    (f : IsPieceCV 7 ringQ b) (short : b.length < a.length)
    (d : holesT 7 b ≤ holesT 7 a) (v : a.length + holesT 7 b ≤ b.length + holesT 7 a) :
    False := by
  obtain ⟨ha,t⟩ := List.forall₂_cons.mp h.1.1
  have za : ∀ p ∈ a, p.1 = 0 := ha.1.1.2.1
  have zb : ∀ p ∈ b, p.1 = 0 := f.1.1.2.1
  have sub := marked ha.1.1.isSeq f.1.1.isSeq I s
  have dw : wtK 7 b ≤ wtK 7 a := by rw [ring_wt za,ring_wt zb]; exact d
  have dv : valK 7 a ≤ valK 7 b := by rw [ring_val za,ring_val zb]; omega
  have hi : holesT 7 a ≤ u := ha.1.1.2.2.2.2.2
  obtain ⟨i,p,n,q,lo,_⟩ := f.1.1
  by_cases inside : l ≤ holesT 7 b
  · have good : IsPieceCV 7 (headQ l u) b :=
      ⟨⟨⟨i,p,n,q,inside,d.trans hi⟩,f.1.2⟩,f.2⟩
    exact dominate h.1 h.2.2.2 good short dw dv sub
  have smaller : IsPieceV 7 (headQ (holesT 7 b) (holesT 7 b)) b :=
    ⟨⟨i,p,n,q,le_rfl,le_rfl⟩,f.1.2⟩
  have g := (List.forall₂_cons.mp t).1
  have sh := replace_first ha.1.1.isSeq f.1.1.isSeq g.1.1.isSeq sub h.1.2.1
  have wt := h.1.2.2.1
  have val := h.1.2.2.2
  have z := prior _ lo (Nat.lt_of_not_ge inside) [b,x] (.cons smaller (.cons g.1 .nil)) sh
    (by simp at wt ⊢; omega)
  simp at val z
  omega
theorem accept {a : Piece7} {v : Word7} {vs : Batch7} {post : Piece7} {k : ℕ}
    {M : ByteArray} (prior : Earlier l)
    (hu : Audit) (h : Suitable (headQ l u) pathQ 1 89 10 15 40 46 a ((k,v::vs)::post))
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
    exact displace prior h I hit ok (by omega) (by omega) (by omega)
  split
  · rename_i h15
    apply rejected
    intro hit
    obtain ⟨ok,len,d⟩ := ring_ok hu.2.1 (by decide) (by decide) (by decide)
    exact displace prior h I hit ok (by omega) (by omega) (by omega)
  rfl
theorem beginAt (prior : Earlier l) {kd : ℕ} {R : Batch7} {S x : Piece7}
    (hu : Audit)
    (h : Suitable (headQ l u) pathQ 1 89 10 15 40 46 ((kd,List.range' 1 7 :: R)::S) x)
    (g : Choice ((kd,List.range' 1 7 :: R)::S) x) :
    Allowed 0 1 (5-R.length) (List.range' 1 7 :: R) (S ++ flatJ [x]) := by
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
  have r := accept prior hu h J g
  rw [List.length_cons,show holesT 7 ((kd,List.range' 1 7 :: R)::S) = (5-R.length)+holesT 7 S from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at r
  rwa [Nat.add_comm 1]
theorem normal (hu : Audit) (prior : Earlier l) :
    Normal [headQ l u,pathQ] 1 10 15 40 9 46 89 1 := by
  intro hfail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl⟩ :=
    FastJ16Sound.exists_nf_noJS 1 10 15 40 9 (by simp) (by simp) hfail
  have two := List.Forall₂.length_eq h.1
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  have last : tail = [] := by simpa using two.symm
  subst tail
  let a : Piece7 := (k,List.range' 1 7 :: R)::S
  have t : Suitable (headQ l u) pathQ 1 89 10 15 40 46 a x :=
    ⟨h,n,no x (by simp),m⟩
  obtain ⟨z,hz,g⟩ := minimal t
  refine ⟨[a,z],hz.1,hz.2.2.2,hz.2.1,?_,k,R,S,[z],rfl,beginAt prior hu hz g⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl
  · exact no a List.mem_cons_self
  exact hz.2.2.1

end SuperpermLowerBounds.Seven.ShortA
