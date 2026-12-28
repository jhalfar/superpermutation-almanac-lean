import Seven.RingSlope
import Seven.SeedGuard

namespace SuperpermLowerBounds.Seven.RingSlope
open PS J15 J16 S Seeds7
set_option maxHeartbeats 2600000

def Bound (p : Ratio) (r d : ℕ) (A : Piece7) : Prop :=
  p.1 * (r + A.length) ≤ p.2 * (d + holesT 7 A) ∧
  ∀ U V, A = U ++ V →
    (d + holesT 7 U) * (r + A.length) ≤ (r + U.length) * (d + holesT 7 A)

def Allowed (p : Ratio) (i r d : ℕ) (rest : Piece7) : Prop :=
  i = 0 → ∀ (A : Piece7) (k : ℕ) (v : Word7) (vs : Batch7) (post : Piece7),
    rest = A ++ (k+2,v::vs)::post → (∀ x ∈ A, x.1 < 2) → Bound p r d A


theorem cons_holes (k : ℕ) (v : Word7) (vs : Batch7) (L : Piece7) :
    holesT 7 ((k,v::vs)::L) = (5-vs.length) + holesT 7 L := by
  simp only [holesT,List.map_cons,List.length_cons,List.sum_cons]
  omega

theorem Allowed.step {p : Ratio} {i r d k : ℕ} {v : Word7} {vs : Batch7} {rest : Piece7}
    (h : Allowed p i r d ((k,v::vs)::rest)) (lt : k < 2)
    (hr : r < 256) (hd : d < 256) :
    Allowed (advance p (UInt32.ofNat i) (UInt32.ofNat r) (UInt32.ofNat d))
      i (r+1) (d+(5-vs.length)) rest := by
  intro hi A s w ws post rel small
  have t : ∀ x ∈ ((k,v::vs)::A : Piece7), x.1 < 2 := by
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact e.symm ▸ lt
    exact small _ e
  obtain ⟨prior,path⟩ := h hi ((k,v::vs)::A) s w ws post (by rw [rel];rfl) t
  have len : ∀ L : Piece7, r+((k,v::vs)::L).length = r+1+L.length := by
    intro L
    simp only [List.length_cons]
    omega
  have inc : ∀ L : Piece7, d+holesT 7 ((k,v::vs)::L) = d+(5-vs.length)+holesT 7 L := by
    intro L
    rw [cons_holes, Nat.add_assoc]
  simp only [len, inc] at prior path
  refine ⟨?_,?_⟩
  · have chosen := path [] _ rfl
    simp only [List.length_nil,show holesT 7 [] = 0 from rfl,Nat.add_zero] at chosen
    unfold advance
    split
    · simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : r < 2^32),
        Nat.mod_eq_of_lt (by omega : d < 2^32)]
      exact chosen
    exact prior
  intro U V eq
  have x := path ((k,v::vs)::U) V (by rw [eq];rfl)
  rw [inc,len] at x
  exact x

theorem Allowed.later {i r d : ℕ} {p : Ratio} {rest : Piece7} : Allowed p (i+1) r d rest := by
  intro hi
  omega

theorem jump32 {p : Ratio} {i r d k : ℕ} {v : Word7} {vs : Batch7} {rest : Piece7}
    (h : Allowed p i r d ((k+2,v::vs)::rest))
    (hi : i < 16) (hr : r < 256) (hd : d < 256) :
    accept p (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat = true := by
  simp only [UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)]
  unfold accept
  split
  · rfl
  · rename_i h0
    have e : i = 0 := by omega
    have q := (h e [] k v vs rest rfl (by simp)).1
    have y : p.1*r ≤ p.2*d := by
      simpa only [List.length_nil,show holesT 7 [] = 0 from rfl,Nat.add_zero] using q
    exact decide_eq_true y

theorem start {kd : ℕ} {R : Batch7} {S x : Piece7}
    (cyc : Cyc 7 ((kd,List.range' 1 7 :: R)::S))
    (small : ∀ t ∈ S, t.1 < 2)
    (xn : x ≠ []) (xt : IsSeq 7 x) :
    Allowed initial 0 1 (5-R.length) (S ++ flatJ [x]) := by
  obtain ⟨⟨j,L⟩,post,rfl⟩ := List.exists_cons_of_ne_nil xn
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil (xt.pieces_ne _ List.mem_cons_self)
  intro _ A k v vs tail eq s
  simp only [flatJ,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,retag] at eq
  obtain ⟨rfl,_⟩ := boundary small s (le_refl 2) (by simp) eq
  refine ⟨?_,?_⟩
  · simp [initial]
  intro U V rel
  have E := cyc ((kd,List.range' 1 7 :: R)::U) V (by rw [rel];rfl)
  rw [cons_holes,cons_holes,List.length_cons,List.length_cons] at E
  simpa only [Nat.add_comm 1] using E

def Normal (qs : List Q) (rp pa pb ph oi : ℕ) (V : ℤ) (W B : ℕ) : Prop :=
  ¬ JV 7 qs V W B →
    ∃ Ls, CEV 7 qs V W B Ls ∧
      (∀ Ls', CEV 7 qs V W B Ls' → Ls.flatten.length ≤ Ls'.flatten.length) ∧
      NF 7 qs rp pa pb ph oi Ls ∧ (∀ L ∈ Ls, K16.NoJS 7 L) ∧
      ∃ kd0 R1 S1 Post1, Ls = ((kd0,List.range' 1 7 :: R1)::S1)::Post1 ∧
        Allowed initial 0 1 (5-R1.length) (S1 ++ flatJ Post1)


theorem normalized {q p : Q} (h0 : q.1.1 = 0) (rp pa pb ph : ℕ) (V : ℤ) (W B : ℕ) :
    Normal [q,p] rp pa pb ph 9 V W B := by
  intro hfail
  obtain ⟨Ls,h,m,n,no,k,R,S,post,rfl⟩ :=
    FastJ16Sound.exists_nf_noJS rp pa pb ph 9 (by simp) (by simp) hfail
  have two := List.Forall₂.length_eq h.1
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil (show post ≠ [] from by
    intro z
    simp [z] at two)
  have last : tail = [] := by simpa using two.symm
  subst tail
  obtain ⟨ha,ht⟩ := List.forall₂_cons.mp h.1
  have hx := (List.forall₂_cons.mp ht).1.1.1
  refine ⟨_,h,m,n,no,k,R,S,[x],rfl,start (ha.2 h0) ?_ hx.ne_nil hx.isSeq⟩
  intro t ht
  have ring := ha.1.1
  rw [IsPieceW, ite_eq_left h0] at ring
  have z : ∀ y ∈ ((k,List.range' 1 7 :: R)::S : Piece7), y.1 = 0 := ring.2.1
  rw [z t (List.mem_cons_of_mem _ ht)]
  decide

end SuperpermLowerBounds.Seven.RingSlope
