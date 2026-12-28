import Seven.Rim
import Fast7.Slide

/- Adapts the deletion and slide arguments from Fast7.Wheel, Fast7.Slide
   and J16Rules. The class list follows each transferred block modulo rotation. A
   replacement must respect the other pieces' share budget as well. -/
namespace SuperpermLowerBounds.Seven.JointSlide
open J15 J16 PS KS
open Ports (Tight skip skip_count specific rho_eq back back_rho)

def marks (L : List TRow) := (blocksR L).map cls

def Stiff (L : List TRow) : Prop :=
  ∀ N : List TRow, IsSeq 7 N → (∀ t ∈ N, t.1 ≤ 1) → N.length + 1 = L.length →
    holesT 7 N + 1 = holesT 7 L → linksT N ≤ linksT L → linksT L ≤ linksT N + 1 →
    (marks N).Sublist (marks L) → False

theorem drops {u v : List (List ℕ)} (h : (u.map cls).Sublist (v.map cls)) :
    u.length + clsCount v ≤ v.length + clsCount u := by
  obtain ⟨w, hw, eq⟩ := List.sublist_map_iff.mp h
  have hl := congrArg List.length eq
  simp only [List.length_map] at hl
  have he : clsCount u = clsCount w := by rw [clsCount, clsCount, eq]
  rw [hl,he]
  exact clsCount_sublist hw

variable {qs : List Q} {V : ℤ} {W B : ℕ} {qpre : List Q} {Pre : List (List TRow)} {q : Q}
  {S : List TRow} {qpost : List Q} {Post : List (List TRow)}

theorem shorter (M : MinAtV 7 qs V W B qpre Pre q S qpost Post) (h0 : q.1.1 ≠ 0)
    (T : List TRow) (h1 : IsPieceW 7 q.1 T) (h2 : (marks T).Sublist (marks S))
    (h3 : wtK 7 T ≤ wtK 7 S) (h4 : valK 7 S ≤ valK 7 T) : S.length ≤ T.length := by
  have hce : CEV 7 qs V W B (Pre ++ T :: Post) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [M.hspec]
      exact forall₂_app M.hPre (List.Forall₂.cons
        ⟨⟨h1, fun h' => absurd h' h0⟩, fun h' => absurd h' h0⟩ M.hPost)
    · have hs := M.hSh
      unfold Sh at hs ⊢
      simp only [List.flatten_append, List.flatten_cons, blocksR_append] at hs ⊢
      have hsub : ((blocksR Pre.flatten ++ (blocksR T ++ blocksR Post.flatten)).map cls).Sublist
          ((blocksR Pre.flatten ++ (blocksR S ++ blocksR Post.flatten)).map cls) := by
        simp only [List.map_append]
        exact (List.Sublist.refl _).append (h2.append (List.Sublist.refl _))
      have := drops hsub
      omega
    · have := M.sumW
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    · have := M.sumV
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
  have := M.hmin _ hce
  simp only [List.flatten_append, List.flatten_cons, List.length_append] at this
  omega

theorem stiff (M : MinAtV 7 qs V W B qpre Pre q S qpost Post)
    (h0 : q.1.1 ≠ 0) (hl : 2 ≤ S.length) : Stiff S := by
  intro T ht hk hn hd hlinks _ hs
  have hp := M.hS.1.1
  unfold IsPieceW at hp
  rw [ite_eq_right h0] at hp
  have hT : IsPieceW 7 q.1 T := by
    rw [IsPieceW, ite_eq_right h0]
    exact ⟨ht,List.ne_nil_of_length_pos (by omega),hk,by omega⟩
  have hw : wtK 7 T ≤ wtK 7 S := by unfold wtK; omega
  have hv : valK 7 S ≤ valK 7 T := by
    simp only [valK,vOf]
    omega
  have := shorter M h0 T hT hs hw hv
  omega

abbrev Neck := Quotient (List.IsRotated.setoid ℕ)

def mirror : Neck → Neck :=
  Quotient.map List.reverse (fun _ _ h => List.isRotated_reverse_iff.mpr h)

theorem mirror_twice (x : Neck) : mirror (mirror x) = x := by
  induction x using Quotient.inductionOn
  rename_i w
  change cls w.reverse.reverse = cls w
  rw [List.reverse_reverse]

theorem rev_marks (L : List TRow) :
    marks (revA 7 0 L) = (marks L).reverse.map mirror := by
  simp only [marks, blocksR_revA, List.map_reverse, List.map_map]
  have e : cls ∘ rho 7 = mirror ∘ cls := by
    funext w
    change cls (rho 7 w) = cls w.reverse
    exact cls_eq.mpr (List.isRotated_reverse_iff.mpr (List.IsRotated.symm ⟨7-1,rfl⟩))
  rw [e]

theorem stiff_reverse {L : List TRow} (r : Stiff L) : Stiff (revA 7 0 L) := by
  intro N h t a b c d s
  apply r (revA 7 0 N) (isSeq_revA (by decide) 0 h) (kinds_revA (Nat.zero_le 1) t)
  · simpa only [length_revA] using a
  · simpa only [holesT_revA] using b
  · simpa only [linksT_revA] using c
  · simpa only [linksT_revA] using d
  have e : mirror ∘ mirror = id := funext mirror_twice
  rw [rev_marks] at s ⊢
  simpa only [List.map_reverse, List.reverse_reverse, List.map_map, e, List.map_id] using s.reverse.map mirror

theorem first_ne {x : TRow} {V : List TRow} (h : IsSeq 7 (x :: V))
    (tag : ∀ t ∈ x :: V, t.1 ≤ 1) (r : Stiff (x :: V)) (len : x.2.length = 5) : False := by
  apply r V (h.infix ⟨[x],[],by simp⟩) (fun t ht => tag t (by simp [ht])) rfl
  · simp [PS.holesT_cons,len,Nat.add_comm]
  · cases V
    · simp [linksT]
    simp only [linksT,List.tail_cons,List.countP_cons]
    omega
  cases V
  · simp [linksT]
  simp only [linksT,List.tail_cons,List.countP_cons]
  split <;> omega
  · exact (List.sublist_append_right x.2 (blocksR V)).map cls

theorem last_ne {x : TRow} {U : List TRow} (h : IsSeq 7 (U ++ [x]))
    (tag : ∀ t ∈ U ++ [x], t.1 ≤ 1) (r : Stiff (U ++ [x])) (len : x.2.length = 5) : False := by
  apply r U (h.infix ⟨[],[x],by simp⟩) (fun t ht => tag t (by simp [ht]))
  · simp
  · simp [len,PS.holesT]
  · cases U
    · simp [linksT]
    simp [linksT,List.countP_cons]
  cases U
  · simp [linksT]
  simp only [linksT,List.cons_append,List.tail_cons,List.countP_append,List.countP_cons,List.countP_nil]
  split <;> omega
  · unfold marks
    rw [blocksR_append]
    exact (List.sublist_append_left _ _).map cls

theorem tight_of_stiff {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Stiff L) :
    Tight L := by
  intro U x V e len
  subst L
  have ne : U ≠ [] := by
    intro en
    subst U
    exact first_ne h tag r len
  cases V
  · exact (last_ne h tag r len).elim
  rename_i y W
  have tx := tag x (by simp)
  have ty := tag y (by simp)
  have both : x.1 = 1 ∧ y.1 = 1 := by
    by_contra hb
    have light : x.1 = 0 ∨ y.1 = 0 := by omega
    have links := skip_count (V:=W) ne light
    apply r _ (skip h len light)
    · intro t ht
      rcases List.mem_append.mp ht with a | b
      · exact tag t (by simp [a])
      rcases List.mem_cons.mp b with rfl | b
      · change x.1 + y.1 ≤ 1
        omega
      exact tag t (by simp [b])
    · simp [Nat.add_assoc]
    · simp only [PS.holesT_append,PS.holesT_cons,Ports.join,len]
      omega
    · exact links.le
    omega
    · unfold marks
      rw [blocksR_append,blocksR_append]
      apply List.Sublist.map
      apply (List.Sublist.refl _).append
      exact List.sublist_append_right x.2 _
  exact ⟨ne,both.1,y,W,rfl,both.2⟩

theorem stable {L N : List TRow} (r : Stiff L) (n : N.length = L.length)
    (t : linksT N = linksT L) (d : holesT 7 N = holesT 7 L) (eq : marks N = marks L) :
    Stiff N := by
  intro M hm a b c e f hs
  rw [eq] at hs
  exact r M hm a (b.trans n) (c.trans d) (e.trans_eq t) (by omega) hs

open K16

theorem cannot {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Stiff L)
    {U V : List TRow} {e : ℕ} {A B : List (List ℕ)} {v : List ℕ}
    (p : L = U ++ (e,A)::(0,v::B)::V) (ne : A ≠ []) (b : B ≠ [])
    (bad : A.length = 4 ∨ B.length = 5) : ¬ v ~r tau2 7 (A.getLast ne) := by
  intro hc
  obtain ⟨f,F,rfl⟩ := List.exists_cons_of_ne_nil b
  obtain ⟨N,hn,tn,a,t,d,un⟩ := specific (by decide) h tag p ne hc
  have eq : marks N = marks L := by
    simp [un,p,marks,blocksR,cls_eq.mpr hc]
  have tight := tight_of_stiff hn tn (stable r a t d eq)
  rcases bad with l|l
  · have m := tight U _ _ un (by simp [l])
    obtain ⟨_,_,y,W,hy,ty⟩ := m
    cases hy
    contradiction
  have m := tight (U++[(e,A++[tau2 7 (A.getLast ne)])]) (0,f::F) V (by simpa using un) l
  exact Nat.zero_ne_one m.2.1

theorem mirror_bad {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Stiff L)
    {U V : List TRow} {x y : TRow}
    (p : L = U ++ x :: y :: V) (hx : x.2 ≠ []) (hy : y.2 ≠ []) (light : y.1 = 0)
    (many : 2 ≤ x.2.length) (bad : x.2.length = 6 ∨ y.2.length = 4) :
    ¬ rho 7 (x.2.getLast hx) ~r tau2 7 (rho 7 (y.2.head hy)) := by
  let M := revA 7 0 L
  have hm : IsSeq 7 M := KS.isSeq_revA (by decide) 0 h
  have tm : ∀ t ∈ M, t.1 ≤ 1 := KS.kinds_revA (Nat.zero_le 1) tag
  have rm : Stiff M := stiff_reverse r
  obtain ⟨T,e,he⟩ := KS.revA_last (k:=7) 0 y V
  have a : rhoRow 7 y.2 ≠ [] := by simp [rhoRow,hy]
  have b : rhoRow 7 x.2 ≠ [] := by simp [rhoRow,hx]
  have l := KS.length_rhoRow (k:=7) x.2
  obtain ⟨B,hB⟩ : ∃ B, rhoRow 7 x.2 = rho 7 (x.2.getLast hx) :: B := by
    refine ⟨(rhoRow 7 x.2).tail,?_⟩
    rw [← List.cons_head_tail b] at *
    simp [rhoRow,List.head_reverse,List.getLast_map]
  have expr : M = T ++ (e,rhoRow 7 y.2)::(0,rho 7 (x.2.getLast hx)::B)::revA 7 x.1 U := by
    unfold M
    rw [p, KS.revA_append, KS.revA_cons_cons, he, light, hB]
    simp
  rw [hB,List.length_cons] at l
  have t := cannot hm tm rm expr a (List.ne_nil_of_length_pos (by omega))
    (by rw [KS.length_rhoRow]; omega)
  simpa only [rhoRow,List.getLast_reverse,List.head_map] using t

theorem right_banned {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Stiff L)
    {U V : List TRow} {x y : TRow}
    (p : L = U ++ x :: y :: V) (hx : x.2 ≠ []) (hy : y.2 ≠ []) (light : y.1 = 0)
    (many : 2 ≤ x.2.length) (bad : x.2.length = 6 ∨ y.2.length = 4) :
    ¬ x.2.getLast hx ~r back (y.2.head hy) := by
  intro b
  have hv := h.words y (by simp [p]) _ (List.head_mem hy)
  apply mirror_bad h tag r p hx hy light many bad
  rw [← back_rho hv.2.1]
  exact rho_eq b

end SuperpermLowerBounds.Seven.JointSlide
