import Seven.Rim
import LowerBounds.FastJ16Sound


namespace SuperpermLowerBounds.Seven.Seeds7
open PS J15 J16 S
open scoped Classical
set_option maxHeartbeats 2600000
abbrev Word7 := List ℕ
abbrev Batch7 := List Word7
abbrev Piece7 := List TRow
noncomputable def labels (a : Batch7) := (a.map cls).toFinset
theorem inject (a : Piece7) (h : IsSeq 7 a) :
    (labels (blocksR a)).card = (blocksR a).length := clsCount_of_pairwise h.classes
theorem costs (a x : Piece7) (h : IsSeq 7 a) (g : IsSeq 7 x) (B : ℕ) :
    Sh B [a,x] ↔ (labels (blocksR a) ∩ labels (blocksR x)).card ≤ B := by
  have t := Finset.card_union_add_card_inter (labels (blocksR a)) (labels (blocksR x))
  rw [inject a h,inject x g] at t
  unfold Sh
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,blocksR_append,List.length_append]
  rw [show clsCount (blocksR a ++ blocksR x) = (labels (blocksR a) ∪ labels (blocksR x)).card from by
    simp only [clsCount,labels,List.map_append,List.toFinset_append]]
  omega


theorem replace_first {a b x : Piece7} {B : ℕ} (h : IsSeq 7 a) (f : IsSeq 7 b) (g : IsSeq 7 x)
    (le : labels (blocksR b) ⊆ labels (blocksR a)) (s : Sh B [a,x]) : Sh B [b,x] := by
  refine (costs b x f g B).mpr ?_
  have sub : labels (blocksR b) ∩ labels (blocksR x) ⊆ labels (blocksR a) ∩ labels (blocksR x) := by
    intro w hw
    exact Finset.mem_inter.mpr ⟨le (Finset.mem_inter.mp hw).1,(Finset.mem_inter.mp hw).2⟩
  exact le_trans (Finset.card_le_card sub) ((costs a x h g B).mp s)

theorem dominate {a b x : Piece7} {B W : ℕ} {V : ℤ} {q p : Q}
    (h : CEV 7 [q,p] V W B [a,x])
    (m : ∀ Ls, CEV 7 [q,p] V W B Ls → [a,x].flatten.length ≤ Ls.flatten.length)
    (f : IsPieceCV 7 q b) (l : b.length < a.length)
    (d : wtK 7 b ≤ wtK 7 a) (v : valK 7 a ≤ valK 7 b)
    (sub : labels (blocksR b) ⊆ labels (blocksR a)) : False := by
  obtain ⟨hx,ys,low,hi⟩ := h
  obtain ⟨ha,hx⟩ := List.forall₂_cons.mp hx
  have g := (List.forall₂_cons.mp hx).1
  have sh := replace_first ha.1.1.isSeq f.1.1.isSeq g.1.1.isSeq sub ys
  have bad : CEV 7 [q,p] V W B [b,x] := by
    refine ⟨.cons f hx,sh,?_,?_⟩
    · simp at low ⊢
      omega
    · simp at hi ⊢
      omega
  have := m [b,x] bad
  simp at this
  omega

theorem move_right {q p : Q} {B W : ℕ} {V : ℤ} {a x : Piece7} {e : Word7}
    (h : CEV 7 [q,p] V W B [a,x]) (he : PermW 7 e)
    (sub : labels (blocksR a) ⊆ labels (blocksR (relabSeq e a))) :
    CEV 7 [q,p] V W B [a,relabSeq e x] := by
  have g : CEV 7 [q,p] V W B [relabSeq e a,relabSeq e x] := (h.relabel he).1
  obtain ⟨ha,hx⟩ := List.forall₂_cons.mp h.1
  obtain ⟨hga,hgx⟩ := List.forall₂_cons.mp g.1
  have gr := (List.forall₂_cons.mp hgx).1
  have sh := replace_first hga.1.1.isSeq ha.1.1.isSeq gr.1.1.isSeq sub g.2.1
  refine ⟨.cons ha hgx,sh,?_,?_⟩
  · simpa only [List.map_cons,List.map_nil,wtK_relab] using h.2.2.1
  · simpa only [List.map_cons,List.map_nil,valK_relab] using h.2.2.2

theorem no_move {x : Piece7} {e : Word7} (he : PermW 7 e)
    (hx : IsSeq 7 x) (no : K16.NoJS 7 x) : K16.NoJS 7 (relabSeq e x) := by
  intro U r s W eq h
  unfold relabSeq at eq
  obtain ⟨A,B,rfl,rfl,E⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨a,L,rfl,rfl,EL⟩ := List.map_eq_cons_iff.mp E
  obtain ⟨b,C,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp EL
  apply no A a b C rfl
  change K16.JSBad 7 (a.1,a.2.map (List.map (relab e))) (b.1,b.2.map (List.map (relab e))) at h
  obtain ⟨ne,v,f,F,hb,hr⟩ := h
  obtain ⟨w,T,hw,rfl,ht⟩ := List.map_eq_cons_iff.mp hb
  obtain ⟨g,Z,hg,rfl,rfl⟩ := List.map_eq_cons_iff.mp ht
  have ha : a.2 ≠ [] := by simpa using ne
  have hp := hx.words a (by simp) _ (List.getLast_mem ha)
  have hv := hx.words b (by simp) w (by rw [hw]; simp)
  refine ⟨ha,w,g,Z,by rw [hw,hg],?_⟩
  by_contra hn
  apply not_isRotated_map_relab he hv (K16.permW_tau2 (by decide) hp) hn
  change w.map (relab e) ~r K16.tau2 7 ((a.2.map (List.map (relab e))).getLast _) at hr
  rw [List.getLast_map, K16.tau2_map (by decide) _ hp.2.1] at hr
  exact hr

def Suitable (q p : Q) (B W pa pb ph : ℕ) (V : ℤ) (a x : Piece7) : Prop :=
  CEV 7 [q,p] V W B [a,x] ∧
  NF 7 [q,p] 1 pa pb ph 9 [a,x] ∧ K16.NoJS 7 x ∧
  (∀ Ls, CEV 7 [q,p] V W B Ls → [a,x].flatten.length ≤ Ls.flatten.length)

theorem Suitable.rename {q p : Q} {B W pa pb ph : ℕ} {V : ℤ} {a x : Piece7} {e : Word7}
    (h : Suitable q p B W pa pb ph V a x) (he : PermW 7 e)
    (sub : labels (blocksR a) ⊆ labels (blocksR (relabSeq e a))) :
    Suitable q p B W pa pb ph V a (relabSeq e x) := by
  obtain ⟨ce,nf,no,m⟩ := h
  have hx := (List.forall₂_cons.mp (List.forall₂_cons.mp ce.1).2).1
  refine ⟨move_right ce he sub,⟨?_,?_⟩,no_move he hx.1.1.isSeq no,?_⟩
  · intro l ring
    exact good_relab e (L:=x) (nf.good l ring)
  · intro f
    simp at f
  intro L hL
  simpa only [List.flatten_cons,List.length_append,length_relab] using m L hL

def firstCode (x : Piece7) := code ((blocksR x).headD [])

theorem minimal {q p : Q} {B W pa pb ph : ℕ} {V : ℤ} {a x : Piece7}
    (h : Suitable q p B W pa pb ph V a x) :
    ∃ z, Suitable q p B W pa pb ph V a z ∧
      ∀ e, PermW 7 e → labels (blocksR a) ⊆ labels (blocksR (relabSeq e a)) →
       firstCode z ≤ firstCode (relabSeq e z) := by
  let P (n : ℕ) := ∃ y, Suitable q p B W pa pb ph V a y ∧ firstCode y = n
  have ok : ∃ n, P n := ⟨_,x,h,rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec ok
  refine ⟨z,hz,?_⟩
  intro e he sub
  rw [eq]
  exact Nat.find_min' ok ⟨_,hz.rename he sub,rfl⟩

end SuperpermLowerBounds.Seven.Seeds7
