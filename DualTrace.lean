import DualData

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 S Seeds7
set_option maxHeartbeats 3200000

def Trace (i r d : ℕ) (z : Word7) (u : Batch7) : Piece7 → Prop
  | [] => True
  | (k,vs)::t =>
      if k < 2 then Trace i (r+1) (d+(6-vs.length)) z (u++vs) t
      else (∀ M, inv M u → accept M i r d (encB 7 z) = true) ∧
        Trace (i+1) 1 (6-vs.length) (vs.headD []) (u++vs) t

structure Allowed (i r d : ℕ) (z : Word7) (u : Batch7) (rest : Piece7) : Prop where
  seed : Seeds7.Allowed i r d u rest
  path : Trace i r d z u rest

variable {i r d k : ℕ} {u : Batch7} {v z : Word7} {vs : Batch7} {rest : Piece7}

theorem Allowed.step (h : Allowed i r d z u ((k,v::vs)::rest)) (lt : k < 2) :
    Allowed i (r+1) (d+(5-vs.length)) z (u ++ v::vs) rest := by
  refine ⟨h.seed.step lt,?_⟩
  have n : 6-(v::vs).length = 5-vs.length := by simp
  simpa only [Trace,ite_eq_left lt,n] using h.path

theorem Allowed.later (h : Allowed i r d z u ((k+2,v::vs)::rest)) :
    Allowed (i+1) 1 (5-vs.length) v (u ++ v::vs) rest := by
  refine ⟨Seeds7.Allowed.later,?_⟩
  have t := h.path
  have ge : ¬ k+2 < 2 := by omega
  rw [Trace,ite_eq_right ge] at t
  have n : 6-(v::vs).length = 5-vs.length := by simp
  rw [n] at t
  exact t.2

theorem jump32 (h : Allowed i r d z u ((k+2,v::vs)::rest)) (M : ByteArray) (I : inv M u)
    (hi : i < 16) (hr : r < 256) (hd : d < 256) (hv : encB 7 v < 5040)
    (hz : encB 7 z < 8192) :
    (accept M (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat
      (UInt32.ofNat (encB 7 z)).toNat &&
      SeedMask.take M (UInt32.ofNat i).toNat (UInt32.ofNat r).toNat (UInt32.ofNat d).toNat
        (UInt32.ofNat (encB 7 v)).toNat) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,Seeds7.jump32 h.seed M I hi hr hd hv⟩
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),Nat.mod_eq_of_lt (by omega : encB 7 z < 2 ^ 32)]
  have t := h.path
  rw [Trace,ite_eq_right (by omega : ¬ k+2 < 2)] at t
  exact t.1 M I

theorem Trace.tail (hi : 2 ≤ i) : Trace i r d z u rest := by
  induction rest generalizing i r d z u
  · trivial
  rename_i a t ih
  rcases a with ⟨s,w⟩
  rw [Trace]
  split
  · exact ih hi
  refine ⟨fun M _ => ?_,ih (by omega)⟩
  rw [accept,ite_eq_right (by omega)]

theorem Trace.prepend {L : Piece7} (small : ∀ t ∈ L, t.1 < 2)
    (h : Trace i (r+L.length) (d+holesT 7 L) z (u++blocksR L) rest) :
    Trace i r d z u (L++rest) := by
  induction L generalizing r d u
  · simpa [holesT,blocksR] using h
  rename_i a t ih
  rcases a with ⟨kd,w⟩
  rw [List.cons_append,Trace,ite_eq_left (small _ List.mem_cons_self)]
  apply ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
  simp only [blocksR,holesT,List.length_cons,List.map_cons,List.sum_cons,
    List.flatten_cons,List.append_assoc] at h ⊢
  rw [show r+(t.length+1) = r+1+t.length by omega,← Nat.add_assoc] at h
  exact h

def Last (a x : Piece7) : Prop :=
  ∀ M, inv M (blocksR a ++ blocksR x) →
    accept M 1 x.length (holesT 7 x) (codeOf x) = true

theorem path {kd : ℕ} {R : Batch7} {S x y : Piece7}
    (a : IsPieceCV 7 (Grade.headQ 8 8) ((kd,List.range' 1 7 :: R)::S))
    (b : IsPieceCV 7 Grade.rear x) (c : IsPieceCV 7 Grade.line y)
    (endOK : Last ((kd,List.range' 1 7 :: R)::S) x) :
    Trace 0 1 (5-R.length) (List.range' 1 7) (List.range' 1 7 :: R) (S ++ flatJ [x,y]) := by
  have sa : ∀ t ∈ S, t.1 < 2 := by
    intro t ht
    have d := a.1.1.le_one t (List.mem_cons_of_mem _ ht)
    omega
  apply Trace.prepend sa
  obtain ⟨⟨j,L⟩,post,rfl⟩ := List.exists_cons_of_ne_nil b.1.1.ne_nil
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil (b.1.1.isSeq.pieces_ne _ List.mem_cons_self)
  obtain ⟨⟨k,U⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil c.1.1.ne_nil
  simp only [flatJ,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    retag,List.cons_append]
  rw [Trace,ite_eq_right (by decide : ¬ (2:ℕ) < 2)]
  refine ⟨fun _ _ => rfl,?_⟩
  have sb : ∀ t ∈ post, t.1 < 2 := by
    intro t ht
    have d := b.1.1.le_one t (List.mem_cons_of_mem _ ht)
    omega
  apply Trace.prepend sb
  rw [Trace,ite_eq_right (by decide : ¬ (2:ℕ) < 2)]
  refine ⟨?_,Trace.tail le_rfl⟩
  intro M I
  specialize endOK M
  simp only [blocksR,List.map_cons,List.flatten_cons,List.append_assoc,List.cons_append] at I endOK
  have t := endOK I
  simp only [List.length_cons,holesT,List.map_cons,List.sum_cons] at t
  rwa [Nat.add_comm 1]

def Normal (qs : List Q) (rp pa pb ph oi : ℕ) (V : ℤ) (W B : ℕ) : Prop :=
  ¬ JV 7 qs V W B →
    ∃ Ls, CEV 7 qs V W B Ls ∧
      (∀ Ls', CEV 7 qs V W B Ls' → Ls.flatten.length ≤ Ls'.flatten.length) ∧
      NF 7 qs rp pa pb ph oi Ls ∧ (∀ L ∈ Ls, K16.NoJS 7 L) ∧
      ∃ kd0 R1 S1 Post1, Ls = ((kd0,List.range' 1 7 :: R1)::S1)::Post1 ∧
        Allowed 0 1 (5-R1.length) (List.range' 1 7) (List.range' 1 7 :: R1) (S1 ++ flatJ Post1)

end SuperpermLowerBounds.Seven.Dual
