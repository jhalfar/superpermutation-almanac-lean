import LowerBounds.J16Bridge
import Fast7.Wheel
import Seven.ThinMask

namespace SuperpermLowerBounds.Seven.Thin
open J15 J16 PS Ports

set_option maxHeartbeats 2400000
variable {qs : List Q} {V : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)}
  {q : Q} {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

theorem edge (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) (hq : q.1.1 ≠ 0)
    {U Z : List TRow} {x : TRow} (hs : S = U ++ x :: Z) (hu : U ≠ [])
    (he : x.1 = 0) : x.2.length ≠ 5 := by
  intro hl
  subst S
  cases Z
  · have hlt := M.rec_lt hq rfl hu
    rw [valK_append U x [] hu] at hlt
    simp [valK,vOf,holesT,linksT,lk,he,hl] at hlt
  rename_i y Z
  have hp := M.hS.1.1
  unfold IsPieceW at hp
  rw [ite_eq_right hq] at hp
  obtain ⟨hseq,_,htags,hlinks⟩ := hp
  have hseq' := skip hseq hl (Or.inl he)
  have hc := skip_count (x:=x) (y:=y) (V:=Z) hu (Or.inl he)
  have hj : join x y = y := by simp [join,he]
  rw [hj] at hseq' hc
  have h1 : IsPieceW 7 q.1 (U ++ y :: Z) := by
    unfold IsPieceW
    rw [ite_eq_right hq]
    refine ⟨hseq', by simp, ?_, by omega⟩
    intro t ht
    apply htags
    simp only [List.mem_append,List.mem_cons] at ht ⊢
    tauto
  have h2 : (blocksR (U ++ y :: Z)).Sublist (blocksR (U ++ x :: y :: Z)) := by
    rw [blocksR_append,blocksR_append]
    apply (List.Sublist.refl _).append
    rw [show blocksR (x :: y :: Z) = x.2 ++ blocksR (y :: Z) by simp [blocksR]]
    exact List.sublist_append_right _ _
  have h3 : holesT 7 (U ++ y :: Z) + 1 = holesT 7 (U ++ x :: y :: Z) := by
    simp only [holesT_append,holesT_cons,hl]
    omega
  have hbad := M.rep hq _ h1 h2 (by unfold wtK; omega)
    (by simp only [valK,vOf,List.length_append,List.length_cons]; omega)
  simp at hbad

def Clean (qs : List Q) : ℕ → List TRow → Prop
  | _, [] => True
  | i, x :: xs => (kdF (qs.map Prod.fst) i ≠ 0 → x.1 = 0 → x.2.length ≠ 5) ∧
      Clean qs (if x.1 < 2 then i else i+1) xs

theorem cleanTail (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    {U Z tail : List TRow} (hs : S = U ++ Z) (hu : U ≠ [])
    (ht : Clean qs qpre.length tail) : Clean qs qpre.length (Z ++ tail) := by
  induction Z generalizing U
  · exact ht
  rename_i x Z ih
  have he := M.hS.1.1.le_one x (by rw [hs]; simp)
  have hc : kdF (qs.map Prod.fst) qpre.length = q.1.1 := by
    unfold kdF
    rw [(specs_at M.hspec).1]
  rw [List.cons_append,Clean,ite_eq_left (show x.1 < 2 by omega)]
  refine ⟨?_,ih (U:=U++[x]) (by simp [hs]) (by simp)⟩
  intro hk
  exact edge M (by rwa [← hc]) hs hu

theorem nextPieces (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) :
    Clean qs qpre.length (flatJ Post) := by
  induction Post generalizing qpre Pre q S qpost
  · exact True.intro
  rename_i L Post ih
  have hpost := M.hPost
  cases qpost
  · cases hpost
  rename_i q' qpost
  obtain ⟨hp,_⟩ := List.forall₂_cons.mp hpost
  obtain ⟨⟨t,R⟩,Z,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1.ne_nil
  change Clean qs qpre.length ((2,R) :: (Z ++ flatJ Post))
  rw [Clean]
  refine ⟨fun _ h => by contradiction, ?_⟩
  have h := cleanTail M.next (U:=[(t,R)]) (Z:=Z) rfl (by simp) (ih M.next)
  simpa using h

theorem allPieces {x : TRow} {Z : List TRow}
    (M : MinAtV 7 qs V W B qpre Pre q (x :: Z) qpost Post) :
    Clean qs qpre.length (Z ++ flatJ Post) := by
  exact cleanTail M (U:=[x]) rfl (by simp) (nextPieces M)

theorem keep {kind j : ℕ} {bits : UInt32} (hj : j < 6)
    (he : kind ≠ 0 → j ≠ 4)
    (b : (bits.toNat >>> j) % 2 = 1) :
    ((filter (UInt32.ofNat kind) bits).toNat >>> j) % 2 = 1 := by
  unfold filter
  split
  · exact b
  rename_i h
  have hn : kind ≠ 0 := by
    intro hz
    subst kind
    exact h rfl
  have ne := he hn
  have hb : bits.toNat.testBit j = true := by
    simpa [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow] using b
  have hc : Nat.testBit 47 j = true := by
    interval_cases j <;> first | decide | omega
  have ok : (bits.toNat &&& 47).testBit j = true := by rw [Nat.testBit_and,hb,hc]; rfl
  rw [UInt32.toNat_and]
  change ((bits.toNat &&& 47) >>> j) % 2 = 1
  simpa [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow] using ok

end SuperpermLowerBounds.Seven.Thin
