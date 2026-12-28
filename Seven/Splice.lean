import Seven.JointSweep

namespace SuperpermLowerBounds.Seven.Splice
open S (PermW WLink)
open PS (TRow IsSeq holesT linksT)
open J15 (blocksR blocksR_append IsPieceW valK wtK)
open J16 (MinAtV Q dq)
open K16 (tau2)
open JointSlide (marks shorter)
open Ports (seam)

abbrev Row := List (List ℕ)
def glue (x y : TRow) : TRow := (x.1, x.2 ++ y.2)

variable {U G V : List TRow} {x y : TRow}

theorem column {R : Row} (words : ∀ w ∈ R, PermW 7 w)
    (doors : R.IsChain (WLink 7 2))
    (distinct : R.Pairwise (fun a b => ¬ a ~r b)) :
    R.length ≤ 6 := by
  by_contra bad
  let X := R.take 6
  let Y := R.drop 6
  have hx : X.length = 6 := by simp [X]; omega
  have hy : Y.length > 0 := by simp [Y]; omega
  have nx := List.ne_nil_of_length_pos (show X.length > 0 by omega)
  have ny := List.ne_nil_of_length_pos hy
  have align : R = X ++ Y := (List.take_append_drop 6 R).symm
  rw [align] at words doors distinct
  obtain ⟨dx,dy,de⟩ := List.isChain_append.mp doors
  obtain ⟨qx,qy,qe⟩ := List.pairwise_append.mp distinct
  have wx : ∀ w ∈ X, PermW 7 w := fun w hw => words w (List.mem_append_left _ hw)
  have wa := wx _ (List.getLast_mem nx)
  have wb := words _ (List.mem_append_right _ (List.head_mem ny))
  have link := de (X.getLast nx) (by rw [List.getLast?_eq_some_getLast nx]; rfl) (Y.head ny) (by rw [List.head?_eq_some_head ny]; rfl)
  have nonrot := qe _ (List.getLast_mem nx) _ (List.head_mem ny)
  have turn : Y.head ny = tau2 7 (X.getLast nx) := S.door_of_link (by decide) wa wb link nonrot
  rw [K16.tau2_getLast_row (by decide) nx wx dx qx hx] at turn
  have wrong := qe _ (List.head_mem nx) _ (List.head_mem ny)
  rw [turn] at wrong
  exact wrong (List.IsRotated.refl _)

theorem subset :
    (blocksR (U ++ glue x y :: V)).Sublist (blocksR (U ++ x :: (G ++ y :: V))) := by
  simp only [blocksR,glue,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,List.append_assoc]
  apply (List.Sublist.refl _).append
  apply (List.Sublist.refl _).append
  exact List.sublist_append_right _ _

theorem seams (h : IsSeq 7 (U ++ x :: (G ++ y :: V))) :
    List.IsChain seam (U ++ glue x y :: V) := by
  have nx := h.pieces_ne x (by simp)
  have ny := h.pieces_ne y (by simp)
  have hc : List.IsChain seam (U ++ x :: (G ++ y :: V)) := h.links
  have hV : List.IsChain seam (y :: V) := (h.infix ⟨U++x::G, [], by simp⟩ : IsSeq 7 (y::V)).links
  rw [List.isChain_append] at hc ⊢
  refine ⟨hc.1, ?_, ?_⟩
  · obtain ⟨seamV,chainV⟩ := List.isChain_cons.mp hV
    refine List.isChain_cons.mpr ⟨?_,chainV⟩
    intro z hz hxy hz0
    simpa only [glue,List.getLast_append_of_ne_nil _ ny] using seamV z hz ny hz0
  intro z hz t ht
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
  subst t
  intro hz0 hxy
  simpa only [glue,List.head_append_of_ne_nil nx] using hc.2.2 z hz x rfl hz0 nx

theorem legal (h : IsSeq 7 (U ++ x :: (G ++ y :: V)))
    (hx : x.2 ≠ []) (hy : y.2 ≠ [])
    (matchDoor : y.2.head hy = tau2 7 (x.2.getLast hx)) :
    IsSeq 7 (U ++ glue x y :: V) := by
  have mx : x ∈ U ++ x :: (G ++ y :: V) := by simp
  have my : y ∈ U ++ x :: (G ++ y :: V) := by simp
  have distinct := h.classes.sublist (subset (U:=U) (x:=x) (G:=G) (y:=y) (V:=V))
  have dq : (x.2 ++ y.2).Pairwise (fun a b => ¬ a ~r b) := by
    simp only [blocksR,glue,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons] at distinct
    exact (List.pairwise_append.mp (List.pairwise_append.mp distinct).2.1).1
  have words : ∀ w ∈ x.2 ++ y.2, PermW 7 w := by
    intro w hw
    rcases List.mem_append.mp hw with a | b
    · exact h.words _ mx _ a
    exact h.words _ my _ b
  have doors : (x.2 ++ y.2).IsChain (WLink 7 2) := by
    apply List.isChain_append.mpr
    refine ⟨h.doors _ mx,h.doors _ my,?_⟩
    intro a ha b hb
    simp only [List.getLast?_eq_some_getLast hx, List.head?_eq_some_head hy, Option.mem_def, Option.some.injEq] at ha hb
    subst a
    subst b
    rw [matchDoor]
    exact K16.wlink2_tau2 (by decide) (h.words _ mx _ (List.getLast_mem hx)).2.1
  have sub : ∀ z ∈ U ++ glue x y :: V, z = glue x y ∨ z ∈ U ++ x :: (G ++ y :: V) := by
    intro z hz
    simp only [List.mem_append,List.mem_cons] at hz ⊢
    tauto
  refine ⟨?_,?_,?_,?_,seams h,distinct⟩
  · intro z hz
    rcases sub z hz with rfl | m
    · exact words
    exact h.words _ m
  · intro z hz
    rcases sub z hz with rfl | m
    · simp [glue,hx]
    exact h.pieces_ne _ m
  · intro z hz
    rcases sub z hz with rfl | m
    · exact column words doors dq
    exact h.size_le _ m
  intro z hz
  rcases sub z hz with rfl | m
  · exact doors
  exact h.doors _ m

theorem drops_links :
    linksT (U ++ glue x y :: V) ≤ linksT (U ++ x :: (G ++ y :: V)) := by
  cases U
  · simp [linksT,List.countP_cons]
    omega
  simp only [linksT,List.cons_append,List.tail_cons,List.countP_append,List.countP_cons,glue]
  omega

theorem drops_holes (len : x.2.length + y.2.length ≤ 6) :
    holesT 7 (U ++ glue x y :: V) + 6 ≤ holesT 7 (U ++ x :: (G ++ y :: V)) := by
  simp only [PS.holesT_append,PS.holesT_cons,glue,List.length_append]
  omega

variable {qs : List Q} {Z : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)} {q : Q}
  {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

theorem forbid (M : MinAtV 7 qs Z W B qpre Pre q S qpost Post)
    (openPiece : q.1.1 ≠ 0) (e : S = U ++ x :: (G ++ y :: V)) (few : G.length ≤ 5)
    (hx : x.2 ≠ []) (hy : y.2 ≠ []) :
    y.2.head hy ≠ tau2 7 (x.2.getLast hx) := by
  intro same
  subst S
  have p := M.hS.1.1
  rw [IsPieceW,ite_eq_right openPiece] at p
  obtain ⟨h,_,tag,capacity⟩ := p
  have fused := legal h hx hy same
  have total : x.2.length + y.2.length ≤ 6 := by
    have l := fused.size_le (glue x y) (by simp)
    simpa only [glue,List.length_append] using l
  have links := drops_links (U:=U) (V:=V) (x:=x) (y:=y) (G:=G)
  have holes := drops_holes (U:=U) (V:=V) (G:=G) total
  have piece : IsPieceW 7 q.1 (U ++ glue x y :: V) := by
    rw [IsPieceW,ite_eq_right openPiece]
    refine ⟨fused,by simp,?_,by omega⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact tag z (List.mem_append_left _ hz)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact tag x (by simp)
    exact tag z (by simp [hz])
  have mass : wtK 7 (U ++ glue x y :: V) ≤ wtK 7 (U ++ x :: (G ++ y :: V)) := by
    unfold wtK
    omega
  have value : valK 7 (U ++ x :: (G ++ y :: V)) ≤ valK 7 (U ++ glue x y :: V) := by
    simp only [valK,J15.vOf,List.length_append,List.length_cons]
    omega
  have impossible := shorter M openPiece _ piece (List.Sublist.map _ subset) mass value
  simp only [List.length_append,List.length_cons] at impossible
  omega

end SuperpermLowerBounds.Seven.Splice
