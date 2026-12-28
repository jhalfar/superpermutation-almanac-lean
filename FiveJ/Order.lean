import LowerBounds.J16Norm

/- Balanced order for a pair or triple of sequence pieces.
   The reversal and relabelling argument follows J16Norm (Jakub Halfar). -/
namespace SuperpermLowerBounds.Seven.Balance

open J16
open S (PermW)
open PS (TRow relabSeq)
open J15 (valK wtK valK_relab wtK_relab)
open KS (revA Good)

variable {k : ℕ} {qs : List Q} {V : ℤ} {W B : ℕ} {Ls : List (List TRow)}

def price (k p q : ℕ) (X : List TRow) : ℤ := q * valK k X - (p : ℤ) * wtK k X

def atP (k p q : ℕ) (Xs : List (List TRow)) (i : ℕ) := price k p q (Xs.getD i [])

def Ranked (k p q n : ℕ) (Xs : List (List TRow)) : Prop :=
  ∀ i, i+1 < n → atP k p q Xs (i+1) ≤ atP k p q Xs i

theorem compare_at (p q i : ℕ) (heq : ∀ j, j+1 < qs.length → qs.getD j dq = qs.getD (j+1) dq)
    (hlt : i+1 < qs.length) (h : CEV k qs V W B Ls) :
    ∃ ys, CEV k qs V W B ys ∧ ys.flatten.length = Ls.flatten.length ∧
        atP k p q ys (i+1) ≤ atP k p q ys i ∧ atP k p q Ls i ≤ atP k p q ys i ∧
        atP k p q ys (i+1) ≤ atP k p q Ls (i+1) ∧
        (∀ j, j ≠ i → j ≠ i+1 → atP k p q ys j = atP k p q Ls j) ∧
        atP k p q ys (i+1) ≤ atP k p q Ls i ∧
        (atP k p q ys (i+1) = atP k p q Ls i ∨ atP k p q ys (i+1) = atP k p q Ls (i+1)) := by
  by_cases ha : atP k p q Ls (i+1) ≤ atP k p q Ls i
  · exact ⟨Ls,h,rfl,ha,by omega,by omega,fun _ _ _ => rfl,ha,Or.inr rfl⟩
  obtain ⟨ys,hy,hlen,e,f,g⟩ := CEV.swap i hlt (heq i hlt) h
  have eb : atP k p q ys i = atP k p q Ls (i+1) := by unfold atP; rw [e]
  have fb : atP k p q ys (i+1) = atP k p q Ls i := by unfold atP; rw [f]
  refine ⟨ys,hy,hlen,by omega,by omega,by omega,?_,by omega,Or.inl fb⟩
  intro j hj hj'
  unfold atP
  rw [g j hj hj']

theorem sorted (p q : ℕ) (heq : ∀ j, j+1 < qs.length → qs.getD j dq = qs.getD (j+1) dq)
    (hlen : qs.length = 2 ∨ qs.length = 3) (h : CEV k qs V W B Ls) :
    ∃ ys, CEV k qs V W B ys ∧ ys.flatten.length = Ls.flatten.length ∧ Ranked k p q qs.length ys := by
  obtain ⟨A,hA,eA,ha,_⟩ := compare_at p q 0 heq (by omega) h
  by_cases hn : qs.length = 2
  · refine ⟨A,hA,eA,?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
    exact ha
  obtain ⟨B',hB,eB,hb,_,_,bout,leB,_⟩ := compare_at p q 1 heq (by omega) hA
  obtain ⟨C,hC,eC,hc,_,_,cout,_,choices⟩ := compare_at p q 0 heq (by omega) hB
  refine ⟨C,hC,by rw [eC,eB,eA],?_⟩
  intro i hi
  by_cases hi0 : i = 0
  · rw [hi0]
    exact hc
  have hi1 : i = 1 := by omega
  rw [hi1, cout 2 (by decide) (by decide)]
  have he := bout 0 (by decide) (by decide)
  change atP k p q A 1 ≤ atP k p q A 0 at ha
  change atP k p q B' 2 ≤ atP k p q B' 1 at hb
  change atP k p q B' 2 ≤ atP k p q A 1 at leB
  change atP k p q C 1 = atP k p q B' 0 ∨ atP k p q C 1 = atP k p q B' 1 at choices
  omega

theorem orient (p q pa pb ph : ℕ) (hk : 4 ≤ k)
    (hlen : qs.length = 2 ∨ qs.length = 3)
    (hseq : ∀ i, i < qs.length → (qs.getD i dq).1.1 ≠ 0)
    (h : CEV k qs V W B Ls) (ho : Ranked k p q qs.length Ls) :
    ∃ ys, CEV k qs V W B ys ∧ ys.flatten.length = Ls.flatten.length ∧
        NF k qs 0 pa pb ph 9 ys ∧ Ranked k p q qs.length ys := by
  by_cases hg : Good k pa pb ph (Ls.getD 0 [])
  · exact ⟨Ls,h,rfl,⟨fun _ _ => hg,fun hbad => by omega⟩,ho⟩
  have hp := forall₂_getD (da := dq) (db := []) h.1 0 (by omega)
  have hw := hp.1.1
  unfold J15.IsPieceW at hw
  rw [ite_eq_right (hseq 0 (by omega))] at hw
  have hgr := KS.good_or_rev (k := k) pa pb ph hw.2.1 hw.2.2.1
  have hgood : Good k pa pb ph (revA k 0 (Ls.getD 0 [])) := hgr.resolve_left hg
  have hrev := forall₂_revA hk (h.1.imp fun _ _ h' => h'.1)
  obtain ⟨ys,hy,f2,f3,f4,f5,f6,_⟩ := normV qs _ hrev
  have hsh := sh_revA h.words h.2.1
  refine ⟨ys,⟨hy,?_,?_,?_⟩,?_,⟨?_,fun hbad => by omega⟩,?_⟩
  · unfold J15.Sh at hsh ⊢
    rw [f2.length_eq,J15.clsCount_perm f2]
    exact hsh
  · rw [f3,List.map_map]
    have e : wtK k ∘ revA k 0 = wtK k := funext fun L => wtK_revA L
    rw [e]
    exact h.2.2.1
  · rw [f4,List.map_map]
    have e : valK k ∘ revA k 0 = valK k := funext fun L => valK_revA L
    rw [e]
    exact h.2.2.2
  · rw [f5,rows_revA]
  · intro hn hn'
    rw [f6 0 hn',getD_revA]
    exact hgood
  · intro i hi
    unfold atP price
    rw [f6 (i+1) (hseq _ hi),f6 i (hseq _ (by omega)),getD_revA,getD_revA,
        valK_revA,wtK_revA,valK_revA,wtK_revA]
    exact ho i hi

theorem ranked_witness (p q pa pb ph : ℕ) (hk : 4 ≤ k)
    (hlen : qs.length = 2 ∨ qs.length = 3)
    (heq : ∀ j, j+1 < qs.length → qs.getD j dq = qs.getD (j+1) dq)
    (hseq : ∀ i, i < qs.length → (qs.getD i dq).1.1 ≠ 0)
    (hfail : ¬ JV k qs V W B) :
    ∃ ys, CEV k qs V W B ys ∧
        (∀ zs, CEV k qs V W B zs → ys.flatten.length ≤ zs.flatten.length) ∧
        NF k qs 0 pa pb ph 9 ys ∧ Ranked k p q qs.length ys ∧
        ∃ kd0 R1 S1 Post1, ys = ((kd0, List.range' 1 k :: R1) :: S1) :: Post1 := by
  have hne : qs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨Ls,h,hmin,_⟩ := exists_nf hk 0 pa pb ph 9 hne (heq 9) hfail
  obtain ⟨As,ha,ea,hoa⟩ := sorted p q heq hlen h
  obtain ⟨ys,hy,ey,hnf,ho⟩ := orient p q pa pb ph hk hlen hseq ha hoa
  have hmy : ∀ zs, CEV k qs V W B zs → ys.flatten.length ≤ zs.flatten.length := by
    intro zs hz
    rw [ey,ea]
    exact hmin zs hz
  obtain ⟨sp0, spost, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨S0, Post, rfl⟩ : ∃ S0 Post, ys = S0 :: Post := by
    have := hy.1
    cases this
    exact ⟨_, _, rfl⟩
  have hS0 := (List.forall₂_cons.mp hy.1).1
  obtain ⟨x0, S0', rfl⟩ := List.exists_cons_of_ne_nil hS0.1.1.ne_nil
  obtain ⟨kd0, Q0⟩ := x0
  have hQ0 := hS0.1.1.isSeq.pieces_ne (kd0, Q0) List.mem_cons_self
  obtain ⟨v0, R0, rfl⟩ := List.exists_cons_of_ne_nil hQ0
  have hv0 : PermW k v0 := hS0.1.1.isSeq.words _ List.mem_cons_self v0 List.mem_cons_self
  obtain ⟨hz, ez⟩ := hy.relabel hv0
  refine ⟨_,hz,fun zs h' => by rw [ez]; exact hmy zs h',⟨?_,fun hbad => by omega⟩,?_,
    kd0, R0.map (List.map (S.relab v0)), relabSeq v0 S0', Post.map (relabSeq v0), ?_⟩
  · intro hn hn'
    rw [getD_relab]
    exact good_relab v0 (hnf.good hn hn')
  · intro i hi
    unfold atP price
    rw [getD_relab,getD_relab,valK_relab,wtK_relab,valK_relab,wtK_relab]
    exact ho i hi
  · simp [relabSeq, S.map_relab_self hv0.1, hv0.2.1]

end SuperpermLowerBounds.Seven.Balance
