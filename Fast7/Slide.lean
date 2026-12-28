import Fast7.Wheel

/-! The inverse move transfers one class to the right.
The local shift construction in specific follows Jakub Halfar's
LowerBounds.K16Word, Apache 2.0. -/

namespace SuperpermLowerBounds.Seven.Ports
open PS (TRow IsSeq holesT linksT LinkK)
open S (PermW WLink DoorEq doorW)
open K16
open KS (rho rhoRow revA)

theorem specific {k : ℕ} (hk : 5 ≤ k) {U W : List TRow} {kdR kd' : ℕ} {Rb F : List (List ℕ)}
    {v f : List ℕ} {L : List TRow} (hL : IsSeq k L) (htag : ∀ x ∈ L, x.1 ≤ 1)
    (e : L = U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W)
    (hR : Rb ≠ []) (hc : v ~r tau2 k (Rb.getLast hR)) :
    ∃ N : List TRow, IsSeq k N ∧ (∀ x ∈ N, x.1 ≤ 1) ∧ N.length = L.length ∧
      linksT N = linksT L ∧ holesT k N = holesT k L ∧
      N = U ++ (kdR, Rb ++ [tau2 k (Rb.getLast hR)]) :: (kd', f :: F) :: W := by
  subst L
  set q := Rb.getLast hR with hq
  have hRmem : ((kdR, Rb) : TRow) ∈ U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W := by simp
  have hR'mem : ((kd', v :: f :: F) : TRow) ∈ U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W := by simp
  have hwR := hL.words _ hRmem
  have hwR' := hL.words _ hR'mem
  have hqp : PermW k q := hwR q (List.getLast_mem hR)
  have hvp : PermW k v := hwR' v (by simp)
  have hkd' : kd' ≤ 1 := htag _ hR'mem
  have hcl := hL.classes
  have hflat : ((U ++ (kdR, Rb) :: (kd', v :: f :: F) :: W).map Prod.snd).flatten
      = ((U.map Prod.snd).flatten ++ Rb) ++ v :: (f :: F ++ (W.map Prod.snd).flatten) := by
    simp
  rw [hflat] at hcl
  have hRpw : List.Pairwise (fun a b => ¬ a ~r b) Rb :=
    (List.pairwise_append.mp (List.pairwise_append.mp hcl).1).2.1
  have hvf : ¬ v ~r f := by
    have := (List.pairwise_cons.mp (List.pairwise_append.mp hcl).2.1).1
    exact this f (by simp)
  have hvRb : ∀ w ∈ Rb, ¬ w ~r v := by
    intro w hw
    exact (List.pairwise_append.mp hcl).2.2 w (List.mem_append_right _ hw) v List.mem_cons_self
  have hlinkRR : LinkK k kd' q v := by
    have hc2 := (hL.infix ⟨U, W, by simp⟩ : IsSeq k [(kdR, Rb), (kd', v :: f :: F)]).links
    exact (List.isChain_pair.mp hc2) hR (List.cons_ne_nil _ _)
  have hdR' := hL.doors _ hR'mem
  have hdvf := List.isChain_cons_cons.mp hdR'
  have hfe : f = tau2 k v := S.door_of_link (by omega) hvp (hwR' f (by simp)) hdvf.1 hvf
  have hsz := hL.size_le _ hRmem
  have hsz' := hL.size_le _ hR'mem
  simp only at hsz hsz'
  have hRlen : Rb.length + 1 ≤ k - 1 := by
    by_contra hcon
    have hlen : Rb.length = k - 1 := by omega
    have ht := tau2_getLast_row (by omega) hR hwR (hL.doors _ hRmem) hRpw hlen
    rw [← hq] at ht
    rw [ht] at hc
    exact hvRb _ (List.head_mem hR) hc.symm
  refine ⟨U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx w hw
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.words x (List.mem_append_left _ hx) w hw
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_append.mp hw with hw | hw
        · exact hwR w hw
        · rw [List.mem_singleton.mp hw]
          exact permW_tau2 (by omega) hqp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwR' w (List.mem_cons_of_mem _ hw)
      · exact hL.words x (by simp [hx]) w hw
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.pieces_ne x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hL.pieces_ne x (by simp [hx])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.size_le x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_append, List.length_singleton]
        exact hRlen
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.length_cons] at hsz' ⊢
        omega
      · exact hL.size_le x (by simp [hx])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL.doors x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · refine List.IsChain.append (hL.doors _ hRmem) (List.isChain_singleton _) ?_
        intro z hz w hw
        rw [List.getLast?_eq_some_getLast hR, Option.mem_def, Option.some.injEq] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        rw [← hz, ← hw]
        exact wlink2_tau2 (by omega) hqp.2.1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hdvf.2
      · exact hL.doors x (by simp [hx])
    · refine chain_replace hL.links ?_ ?_ ?_
      · intro z hz hzx hy
        have e : ((kdR, Rb ++ [tau2 k q]) : TRow).2.head hy = Rb.head hR := by
          simp [List.head_append_of_ne_nil hR]
        rw [e]
        exact hz hzx hR
      · intro hx hy
        have e1 : ((kdR, Rb ++ [tau2 k q]) : TRow).2.getLast hx = tau2 k q := by simp
        have e2 : ((kd', f :: F) : TRow).2.head hy = tau2 k v := by simp [hfe]
        rw [e1, e2]
        exact link_tau2 hk hkd' hqp hlinkRR hc
      · intro z hz hy hzz
        have e : ((kd', f :: F) : TRow).2.getLast hy
            = ((kd', v :: f :: F) : TRow).2.getLast (List.cons_ne_nil _ _) := by
          simp [List.getLast_cons]
        rw [e]
        exact hz (List.cons_ne_nil _ _) hzz
    · have hflat' : ((U ++ (kdR, Rb ++ [tau2 k q]) :: (kd', f :: F) :: W).map Prod.snd).flatten
          = ((U.map Prod.snd).flatten ++ Rb) ++ tau2 k q :: (f :: F ++ (W.map Prod.snd).flatten) := by
        simp
      rw [hflat']
      exact pairwise_replace hcl hc.symm
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact htag x (List.mem_append_left _ hx)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact htag (kdR, Rb) hRmem
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hkd'
    · exact htag x (by simp [hx])
  · simp
  · exact linksT_congr (by simp)
  · simp only [PS.holesT_append, PS.holesT_cons]
    simp only [List.length_append, List.length_cons, List.length_nil] at hsz' ⊢
    omega

theorem stable {L N : List TRow} (r : Rigid L) (n : N.length = L.length)
    (t : linksT N = linksT L) (d : holesT 7 N = holesT 7 L) : Rigid N := by
  intro M hm a b c e f
  apply r M hm a (b.trans n) (c.trans d)
  · omega
  omega

theorem cannot {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    {U V : List TRow} {e : ℕ} {A B : List (List ℕ)} {v : List ℕ}
    (p : L = U ++ (e,A)::(0,v::B)::V) (ne : A ≠ []) (b : B ≠ [])
    (bad : A.length = 4 ∨ B.length = 5) : ¬ v ~r tau2 7 (A.getLast ne) := by
  intro hc
  obtain ⟨f,F,rfl⟩ := List.exists_cons_of_ne_nil b
  obtain ⟨N,hn,tn,a,t,d,un⟩ := specific (by decide) h tag p ne hc
  have tight := tight_of_rigid hn tn (stable r a t d)
  rcases bad with l|l
  · have m := tight U _ _ un (by simp [l])
    obtain ⟨_,_,y,W,hy,ty⟩ := m
    cases hy
    contradiction
  have m := tight (U++[(e,A++[tau2 7 (A.getLast ne)])]) (0,f::F) V (by simpa using un) l
  exact Nat.zero_ne_one m.2.1

theorem mirror_bad {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    {U V : List TRow} {x y : TRow}
    (p : L = U ++ x :: y :: V) (hx : x.2 ≠ []) (hy : y.2 ≠ []) (light : y.1 = 0)
    (many : 2 ≤ x.2.length) (bad : x.2.length = 6 ∨ y.2.length = 4) :
    ¬ rho 7 (x.2.getLast hx) ~r tau2 7 (rho 7 (y.2.head hy)) := by
  let M := revA 7 0 L
  have hm : IsSeq 7 M := KS.isSeq_revA (by decide) 0 h
  have tm : ∀ t ∈ M, t.1 ≤ 1 := KS.kinds_revA (Nat.zero_le 1) tag
  have rm : Rigid M :=
    stable r (KS.length_revA _ _) (KS.linksT_revA _ _) (KS.holesT_revA _ _)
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


abbrev back (v : List ℕ) := tau2 7 (tau2 7 (tau2 7 (tau2 7 (tau2 7 v))))

theorem turn7 (a b c d e f g : ℕ) :
    tau2 7 [a,b,c,d,e,f,g] = [b,c,d,e,f,a,g] := by
  rfl

theorem flip7 (a b c d e f g : ℕ) :
    rho 7 [a,b,c,d,e,f,g] = [f,e,d,c,b,a,g] := by
  rfl

theorem back_rho {v : List ℕ} (h : v.length = 7) :
    rho 7 (back v) = tau2 7 (rho 7 v) := by
  obtain ⟨a,b,c,d,m,Z,q,l⟩ := decomp5 (k:=7) (by decide) h
  obtain ⟨e,f,rfl⟩ := S.list_len2 l
  subst v
  change rho 7 (back [a,b,c,d,e,f,m]) = tau2 7 (rho 7 [a,b,c,d,e,f,m])
  simp only [back,turn7,flip7]

theorem rho_eq {x y : List ℕ} (h : x ~r y) : rho 7 x ~r rho 7 y := by
  have a : x ~r x.rotate 6 := ⟨6,rfl⟩
  have b : y ~r y.rotate 6 := ⟨6,rfl⟩
  exact List.isRotated_reverse_iff.mpr ((a.symm.trans h).trans b)

theorem right_banned {L : List TRow} (h : IsSeq 7 L) (tag : ∀ t ∈ L, t.1 ≤ 1) (r : Rigid L)
    {U V : List TRow} {x y : TRow}
    (p : L = U ++ x :: y :: V) (hx : x.2 ≠ []) (hy : y.2 ≠ []) (light : y.1 = 0)
    (many : 2 ≤ x.2.length) (bad : x.2.length = 6 ∨ y.2.length = 4) :
    ¬ x.2.getLast hx ~r back (y.2.head hy) := by
  intro b
  have hv := h.words y (by simp [p]) _ (List.head_mem hy)
  apply mirror_bad h tag r p hx hy light many bad
  rw [← back_rho hv.2.1]
  exact rho_eq b

def Clear : ℕ → List ℕ → List TRow → Prop
  | _,_,[] => True
  | _,_,(_,[])::_ => True
  | prev,last,(e,v::R)::W =>
      (e = 0 → prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v) ∧
        Clear (6-(v::R).length) ((v::R).getLast (List.cons_ne_nil _ _)) W


theorem clear_tail {U : List TRow} {x : TRow} {V : List TRow} (h : IsSeq 7 (U ++ x :: V))
    (tag : ∀ t ∈ U ++ x :: V, t.1 ≤ 1) (r : Rigid (U ++ x :: V)) (ne : x.2 ≠ []) :
    Clear (6-x.2.length) (x.2.getLast ne) V := by
  induction V generalizing U x
  · trivial
  rename_i y W ih
  rcases y with ⟨e,A⟩
  cases A
  · trivial
  rename_i v R
  constructor
  · intro l m bad
    have le := h.size_le x (by simp)
    exact right_banned h tag r (U:=U) (x:=x) (y:=(e,v::R)) (V:=W) rfl ne
      (List.cons_ne_nil _ _) l (by omega) (by simp only [List.length_cons]; omega)
  apply ih (U:=U++[x]) (x:=(e,v::R)) (ne:=List.cons_ne_nil _ _)
  · simpa using h
  · simpa using tag
  simpa using r

theorem relabel_rigid {L : List TRow} (r : Rigid L) (v : List ℕ) :
    Rigid (PS.relabSeq v L) := by
  apply stable r
  · simp [PS.relabSeq]
  · apply linksT_congr
    simp [PS.relabSeq,Function.comp_def]
  simp [holesT,PS.relabSeq,Function.comp_def]

theorem relabel_tags {L : List TRow} (t : ∀ x ∈ L, x.1 ≤ 1) (v : List ℕ) :
    ∀ x ∈ PS.relabSeq v L, x.1 ≤ 1 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact t y hy

theorem enc_back {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ}
    {st : ℕ} (E : PS.Enc 7 enc ci nxt s3 s4 jl st) {v : List ℕ} (hv : PermW 7 v) :
    PermW 7 (back v) ∧ nxt (nxt (nxt (nxt (nxt (enc v))))) = enc (back v) := by
  have one := permW_tau2 (by decide) hv
  have two := permW_tau2 (by decide) one
  have three := permW_tau2 (by decide) two
  have four := permW_tau2 (by decide) three
  refine ⟨permW_tau2 (by decide) four,?_⟩
  rw [E.nxt_eq _ (tau2 7 _) hv rfl,E.nxt_eq _ (tau2 7 _) one rfl,
    E.nxt_eq _ (tau2 7 _) two rfl,E.nxt_eq _ (tau2 7 _) three rfl,
    E.nxt_eq _ (tau2 7 _) four rfl]
end SuperpermLowerBounds.Seven.Ports
