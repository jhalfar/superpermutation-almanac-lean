import DualTrace

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 S Seeds7
set_option maxHeartbeats 3200000
abbrev spec := Grade.lowQ 8 8
abbrev Main (a x y : Piece7) := Grade.Selected 8 8 a x y
abbrev A := SeedMask.small

theorem header (h : Seeds7.Audit) : IsPieceCV 7 (Grade.headQ 8 8) A := by
  have t := h.1
  have z : ∀ x ∈ A, x.1 = 0 := fun x hx => (t.2.2.2.1 x hx).1
  have n : A.length = 16 := t.2.1
  have d : holesT 7 A = 8 := t.2.2.1
  refine ⟨⟨⟨sequence_ok t,z,t.1,close_ok t,d.ge,d.le⟩,?_⟩,fun _ => cyc_ok t⟩
  intro _
  change 7 ≤ valK 7 A ∧ valK 7 A ≤ 1000
  rw [ring_val z,n,d]
  decide

theorem price {a x y : Piece7} : Sh 2 [a,x,y] ↔
    (blocksR a ++ blocksR x).length + (blocksR y).length ≤
    2 + (labels (blocksR a ++ blocksR x) ∪ labels (blocksR y)).card := by
  unfold Sh
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,blocksR_append,
    ← List.append_assoc,List.length_append,clsCount,labels,List.map_append,List.toFinset_append]

theorem replaceMask {a x y b : Piece7}
    (sh : Sh 2 [a,x,y])
    (sub : labels (blocksR A ++ blocksR b) ⊆ labels (blocksR a ++ blocksR x))
    (fresh : (labels (blocksR A ++ blocksR b)).card = (blocksR A ++ blocksR b).length) :
    Sh 2 [A,b,y] ∧ (blocksR A ++ blocksR b).length ≤ (blocksR a ++ blocksR x).length := by
  let s := blocksR a ++ blocksR x
  let t := blocksR A ++ blocksR b
  let z := labels (blocksR y)
  have old : (labels s).card ≤ s.length := by
    simpa [labels] using List.toFinset_card_le (s.map cls)
  have n : t.length ≤ s.length := fresh ▸ (Finset.card_le_card sub).trans old
  refine ⟨price.mpr ?_,n⟩
  have paid := price.mp sh
  have top := Finset.card_union_add_card_inter (labels s) z
  have bot := Finset.card_union_add_card_inter (labels t) z
  have small : (labels t ∩ z).card ≤ (labels s ∩ z).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp hw).1,(Finset.mem_inter.mp hw).2⟩
  unfold t s z at *
  omega

theorem help {a x y : Piece7} (p : Main a x y)
    (hT : KS.TableT) (hK : K16.TheoremK16) (full : J16.RX) :
    a.length ≤ 16 := by
  have ha := (List.forall₂_cons.mp p.bad.1).1
  have eq : holesT 7 a ≤ 8 := ha.1.1.2.2.2.2.2
  have m := Paid.whole hT hK full (W:=8) (by decide) (Grade.headQ 8 8) rfl a ha.1 eq
  have n : 8 ≤ holesT 7 a := ha.1.1.2.2.2.2.1
  rw [Nat.le_antisymm eq n] at m
  exact m

theorem replace {a x y : Piece7} {M : ByteArray} {m : ℕ × Word7}
    (p : Main a x y) (ha : a.length ≤ 16)
    (h : Seeds7.Audit) (v : Valid m) (g : Good (selected m))
    (I : inv M (blocksR a ++ blocksR x))
    (test : reject M x.length (holesT 7 x) (make m) = true) :
    Main A (selected m).piece (relabSeq m.2 y) := by
  let f := selected m
  have main := header h
  obtain ⟨h0,l0⟩ := List.forall₂_cons.mp p.bad.1
  obtain ⟨h1,l1⟩ := List.forall₂_cons.mp l0
  have h2 := (List.forall₂_cons.mp l1).1
  have pe := valid_letter v.2.1
  have old : CEV 7 spec 52 82 2 [relabSeq m.2 a,relabSeq m.2 x,relabSeq m.2 y] :=
    (p.bad.relabel pe).1
  have ne := (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp old.1).2).2).1
  obtain ⟨t,c⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨short,light,good⟩ := of_decide_eq_true t
  change f.rows ≤ x.length at short
  change f.holes ≤ holesT 7 x at light
  change x.length + f.holes ≤ f.rows + holesT 7 x at good
  have words : ∀ w ∈ blocksR a ++ blocksR x, PermW 7 w := by
    intro w hw
    rcases List.mem_append.mp hw with hx|hx
    · exact in_rows h0.1.1.isSeq w hx
    exact in_rows h1.1.1.isSeq w hx
  have sub : labels (blocksR A ++ blocksR f.piece) ⊆
      labels (blocksR (relabSeq m.2 a) ++ blocksR (relabSeq m.2 x)) := by
    rw [blocksR_relab,blocksR_relab,← List.map_append]
    have w := v.shows words I c
    change labels (blocksR (A ++ f.piece)) ⊆ _ at w
    rw [blocksR_append] at w
    exact w
  have fresh := g.injective
  change (labels (blocksR (A ++ f.piece))).card = (blocksR (A ++ f.piece)).length at fresh
  rw [blocksR_append] at fresh
  obtain ⟨paid,areaLe⟩ := replaceMask old.2.1 sub fresh
  obtain ⟨dest,n,d⟩ := g.piece
  change f.piece.length = f.rows at n
  change holesT 7 f.piece = f.holes at d
  have da : holesT 7 a = 8 := Nat.le_antisymm h0.1.1.2.2.2.2.2 h0.1.1.2.2.2.2.1
  have na : A.length = 16 := h.1.2.1
  have dA : holesT 7 A = 8 := h.1.2.2.1
  have za : ∀ q ∈ a, q.1 = 0 := h0.1.1.2.1
  have zx : ∀ q ∈ x, q.1 = 0 := h1.1.1.2.1
  have zA : ∀ q ∈ A, q.1 = 0 := main.1.1.2.1
  have zb : ∀ q ∈ f.piece, q.1 = 0 := dest.1.1.2.1
  have len : A.length + f.piece.length ≤ a.length + x.length := by
    simp only [List.length_append,blocksR_relab,List.length_map] at areaLe
    have u := area main.1.1.isSeq
    have w := area dest.1.1.isSeq
    have q := area h0.1.1.isSeq
    have z := area h1.1.1.isSeq
    change (blocksR A).length + holesT 7 A = 6 * A.length at u
    change (blocksR f.piece).length + holesT 7 f.piece = 6 * f.piece.length at w
    omega
  have shifted : CEV 7 spec 52 82 2 [A,f.piece,relabSeq m.2 y] := by
    refine ⟨.cons main (.cons dest (.cons ne .nil)),paid,?_,?_⟩
    · have low := p.bad.2.2.1
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wtK_relab] at low ⊢
      rw [ring_wt za,ring_wt zx] at low
      rw [ring_wt zA,ring_wt zb]
      omega
    have high := p.bad.2.2.2
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,valK_relab] at high ⊢
    rw [ring_val za,ring_val zx] at high
    rw [ring_val zA,ring_val zb]
    omega
  refine ⟨shifted,?_,⟨?_,?_⟩,clean_ok g.2.2.2.2.2.1,no_move pe h2.1.1.isSeq p.ny⟩
  · intro Ls hLs
    have q := p.least Ls hLs
    change [A,f.piece,relabSeq m.2 y].flatten.length ≤ Ls.flatten.length
    simp only [List.flatten_cons,List.length_append,length_relab] at q ⊢
    omega
  · intro u e
    exact good_relab m.2 (L:=y) (p.nf.good u e)
  intro x
  simp [Grade.lowQ] at x

end SuperpermLowerBounds.Seven.Dual
