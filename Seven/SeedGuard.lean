import Seven.SeedCover
import Seven.SeedAtom

namespace SuperpermLowerBounds.Seven.Seeds7
open S PS J15 J16
set_option maxHeartbeats 2600000

theorem move_ok {e : Word7} {a : Piece7} {n h : ℕ} (u : checked a n h)
    (lo : 8 ≤ h) (hi : h ≤ 15) (sz : n ≤ 32) (he : PermW 7 e) :
    IsPieceCV 7 ringQ (SeedMask.moved e a) ∧ (SeedMask.moved e a).length = n ∧
    holesT 7 (SeedMask.moved e a) = h := by
  obtain ⟨good,l,d⟩ := ring_ok u lo hi sz
  change IsPieceCV 7 ringQ (relabSeq e a) ∧ (relabSeq e a).length = n ∧ holesT 7 (relabSeq e a) = h
  exact ⟨pieceV_relab he good,by rw [length_relab,l],by rw [holesT_relab,d]⟩

abbrev Choice (a x : Piece7) :=
  ∀ e, PermW 7 e → labels (blocksR a) ⊆ labels (blocksR (relabSeq e a)) →
       firstCode x ≤ firstCode (relabSeq e x)

theorem enough {a x b : Piece7} {B W pa pb ph : ℕ} {V : ℤ} {p : Q} {M : ByteArray}
    (h : Suitable ringQ p B W pa pb ph V a x)
    (I : inv M (blocksR a)) (s : SeedMask.covers M (SeedMask.mask b) = true)
    (f : IsPieceCV 7 ringQ b) (l : b.length < a.length)
    (d : holesT 7 b ≤ holesT 7 a) (v : a.length + holesT 7 b ≤ b.length + holesT 7 a) :
    False := by
  have ha := (List.forall₂_cons.mp h.1.1).1
  have za : ∀ t ∈ a, t.1 = 0 := ha.1.1.2.1
  have zb : ∀ t ∈ b, t.1 = 0 := f.1.1.2.1
  have sub := marked ha.1.1.isSeq f.1.1.isSeq I s
  apply dominate h.1 h.2.2.2 f l _ _ sub
  · rw [ring_wt za,ring_wt zb]
    exact d
  rw [ring_val za,ring_val zb]
  omega

theorem one_per_orbit {a : Piece7} {M : ByteArray} {k : ℕ} {v : Word7} {vs : Batch7} {post : Piece7}
    (hu : Audit) (ha : IsSeq 7 a) (hv : PermW 7 v)
    (u : a.length = 16) (d : holesT 7 a = 8)
    (I : inv M (blocksR a)) (s : SeedMask.covers M SeedMask.smallMask = true)
    (g : Choice a ((k,v::vs)::post)) : SeedMask.representative (encB 7 v) = true := by
  have sm := hu.1
  have hs := sequence_ok sm
  have sub := marked ha hs I s
  have eq := same ha hs (u.trans sm.2.1.symm) (d.trans sm.2.2.1.symm) sub
  unfold SeedMask.representative
  rw [at_label hv]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨perm,fix⟩ := hu.2.2.2 e he
  apply decide_eq_true
  exact g e (valid_letter perm) (stable e eq (fixes_ok fix))

theorem rejected {b : Bool} (k : b = true → False) : (!b) = true := by
  cases b <;> simp_all

theorem take_ok {a : Piece7} {v : Word7} {vs : Batch7} {post : Piece7} {k : ℕ}
    {B W pa pb ph : ℕ} {V : ℤ} {p : Q} {M : ByteArray}
    (hu : Audit) (h : Suitable ringQ p B W pa pb ph V a ((k,v::vs)::post))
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

def Allowed (i r d : ℕ) (u : Batch7) (rest : Piece7) : Prop :=
  i = 0 → ∀ (A : Piece7) (k : ℕ) (v : Word7) (vs : Batch7) (post : Piece7),
    rest = A ++ (k+2,v::vs)::post → (∀ x ∈ A, x.1 < 2) →
    ∀ M, inv M (u ++ blocksR A) →
    SeedMask.take M 0 (r+A.length) (d+holesT 7 A) (encB 7 v) = true

theorem Allowed.step {i r d k : ℕ} {u : Batch7} {v : Word7} {vs : Batch7} {rest : Piece7}
    (h : Allowed i r d u ((k,v::vs)::rest)) (lt : k < 2) :
    Allowed i (r+1) (d+(5-vs.length)) (u ++ v::vs) rest := by
  intro hi A s w ws post rel small M I
  have t : ∀ x ∈ ((k,v::vs)::A : Piece7), x.1 < 2 := by
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact e.symm ▸ lt
    exact small _ e
  have ok := h hi ((k,v::vs)::A) s w ws post (by rw [rel];rfl) t M
  simp only [blocksR,List.map_cons,List.flatten_cons,List.append_assoc] at I ok
  have good := ok I
  rw [List.length_cons,show holesT 7 ((k,v::vs)::A) = (5-vs.length) + holesT 7 A from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at good
  rw [show r+(A.length+1) = r+1+A.length by omega,← Nat.add_assoc] at good
  exact good

theorem Allowed.jump {i r d k : ℕ} {u : Batch7} {v : Word7} {vs : Batch7} {rest : Piece7}
    (h : Allowed i r d u ((k+2,v::vs)::rest)) (M : ByteArray) (I : inv M u) :
    SeedMask.take M i r d (encB 7 v) = true := by
  by_cases z : i = 0
  · subst i
    have q := h rfl [] k v vs rest rfl (by simp) M
    simpa [blocksR,holesT] using q (by simpa [blocksR] using I)
  simp only [SeedMask.take,ite_eq_left z]

theorem Allowed.later {i r d : ℕ} {u : Batch7} {rest : Piece7} : Allowed (i+1) r d u rest := by
  intro h
  omega

theorem boundary {A B : Piece7} {x y : TRow} {P Q : Piece7}
    (sa : ∀ t ∈ A, t.1 < 2) (sb : ∀ t ∈ B, t.1 < 2)
    (hx : 2 ≤ x.1) (hy : 2 ≤ y.1) (eq : A ++ x::P = B ++ y::Q) :
    A = B ∧ x = y := by
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,h⟩|⟨l,rfl,h⟩
  · cases l
    · simp [(List.cons.inj h).1]
    rename_i c cs
    have low := sb c (by simp)
    have u : x = c := (List.cons.inj h).1
    rw [u] at hx
    omega
  cases l
  · simp [(List.cons.inj h).1]
  rename_i c cs
  have low := sa c (by simp)
  have u : y = c := (List.cons.inj h).1
  rw [u] at hy
  omega

theorem start {B W pa pb ph : ℕ} {V : ℤ} {p : Q} {kd : ℕ} {R : Batch7} {S x : Piece7}
    (hu : Audit)
    (h : Suitable ringQ p B W pa pb ph V ((kd,List.range' 1 7 :: R)::S) x)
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
  have r := take_ok hu h J g
  rw [List.length_cons,show holesT 7 ((kd,List.range' 1 7 :: R)::S) = (5-R.length)+holesT 7 S from by
    simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
    omega] at r
  rwa [Nat.add_comm 1]

def Normal (qs : List Q) (rp pa pb ph oi : ℕ) (V : ℤ) (W B : ℕ) : Prop :=
  ¬ JV 7 qs V W B →
    ∃ Ls, CEV 7 qs V W B Ls ∧
      (∀ Ls', CEV 7 qs V W B Ls' → Ls.flatten.length ≤ Ls'.flatten.length) ∧
      NF 7 qs rp pa pb ph oi Ls ∧ (∀ L ∈ Ls, K16.NoJS 7 L) ∧
      ∃ kd0 R1 S1 Post1, Ls = ((kd0,List.range' 1 7 :: R1)::S1)::Post1 ∧
        Allowed 0 1 (5-R1.length) (List.range' 1 7 :: R1) (S1 ++ flatJ Post1)

theorem normalized (hu : Audit) (pa pb ph : ℕ) (V : ℤ) (W B : ℕ) :
    Normal [ringQ,pathQ] 1 pa pb ph 9 V W B := by
  intro hfail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl⟩ :=
    FastJ16Sound.exists_nf_noJS 1 pa pb ph 9 (by simp) (by simp) hfail
  have two := List.Forall₂.length_eq h.1
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  have last : tail = [] := by simpa using two.symm
  subst tail
  let a : Piece7 := (k,List.range' 1 7 :: R)::S
  have t : Suitable ringQ pathQ B W pa pb ph V a x :=
    ⟨h,n,no x (by simp),m⟩
  obtain ⟨z,hz,g⟩ := minimal t
  refine ⟨[a,z],hz.1,hz.2.2.2,hz.2.1,?_,k,R,S,[z],rfl,start hu hz g⟩
  intro L hL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
  rcases hL with rfl|rfl
  · exact no a List.mem_cons_self
  exact hz.2.2.1

theorem jump32 {i r d k : ℕ} {u : Batch7} {v : Word7} {vs : Batch7} {rest : Piece7}
    (h : Allowed i r d u ((k+2,v::vs)::rest)) (M : ByteArray) (I : inv M u)
    (hi : i < 16) (hr : r < 256) (hd : d < 256) (hv : encB 7 v < 5040) :
    SeedMask.take M (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat
      (UInt32.ofNat (encB 7 v)).toNat = true := by
  simp only [UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),Nat.mod_eq_of_lt (by omega : encB 7 v < 2 ^ 32)]
  exact h.jump M I

end SuperpermLowerBounds.Seven.Seeds7
