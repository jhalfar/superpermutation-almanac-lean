import Fast7.Braid
import HingeSweep
import DivideCheck
import DropFour

namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram Packed Hinge
open S (PermW WLink)
open PS (TRow Enc)

def Charge (prev : ℕ) (last : List ℕ) (rest : List TRow) : Prop :=
  Toll.Safe prev last rest ∧ Toll.Divide.Safe prev last rest ∧ Toll.DropFour.Safe prev last rest

def Admits (p : Posts) (groups : List Group) (r : Row)
    (js : Bool) (prev e m n : ℕ) : Prop :=
  ∃ g ∈ groups, ∃ a : Arc,
    Holds p a g ∧ a.row = r ∧ mask a js prev e m / 2^n % 2 = 1

variable {enc : List ℕ → ℕ} {ci nxt key : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {jl : List ℕ} {st prev m n : ℕ} {js : Bool}

theorem narrow {r : Row} {last single : Bool}
    (len : n ≤ 5) (bit : m / 2^n % 2 = 1)
    (a : last = true → n ≠ 3 ∧ n ≠ 5)
    (b : single = true → n = 0)
    (c : last = true ∨ single = true) :
    mask ⟨r,single,false⟩ js prev 1 (m &&& 23) / 2^n % 2 = 1 := by
  have hn : n ≠ 3 ∧ n ≠ 5 := by
    rcases c with h|h
    · exact a h
    have := b h
    omega
  have hn' : Nat.testBit 23 n = true := by
    have u : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by omega
    rcases u with rfl|rfl|rfl|rfl <;> decide
  have hb : m.testBit n = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using bit
  have ok : (m &&& 23).testBit n = true := by rw [Nat.testBit_and,hb,hn']; rfl
  have val : (m &&& 23) / 2^n % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using ok
  cases single
  · simpa [mask] using val
  have := b rfl
  subst n
  cases js <;> simpa [mask] using val

theorem inserted {p : Posts} {xs : List ℕ} {v : ℕ} {last single : Bool}
    (found : label v last single ∈ xs)
    (len : n ≤ 5) (bit : m / 2^n % 2 = 1)
    (a : last = true → n ≠ 3 ∧ n ≠ 5)
    (b : single = true → n = 0) :
    Admits p (order ci nxt p xs).any (row ci nxt v) js prev 1 m n ∨
    Admits p (order ci nxt p xs).short (row ci nxt v) js prev 1 (m &&& 23) n := by
  let d := label v last single
  have eq : d / 4 = v := by
    cases last <;> cases single <;> simp only [d,label,ite_true,Bool.false_eq_true,ite_false] <;> omega
  by_cases h : last = true ∨ single = true
  · right
    let x : Arc := ⟨row ci nxt (d/4),d%2 == 1,false⟩
    have u : (d%4 != 0) = true := by
      apply bne_iff_ne.mpr
      cases last <;> cases single <;> simp [d,label] at h ⊢ <;> omega
    have w : (d%2 == 1) = single := by
      cases last <;> cases single <;> simp [d,label] <;> omega
    have listed : Group.one x ∈ (order ci nxt p xs).short :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨found,u⟩)
    refine ⟨.one x,listed,x,rfl,?_,?_⟩
    · simp [x,eq]
    simp only [x,w]
    exact narrow len bit a b h
  left
  let x : Arc := ⟨row ci nxt (d/4),false,false⟩
  have u : (d%4 == 0) = true := by
    apply beq_iff_eq.mpr
    cases last <;> cases single <;> simp [d,label] at h ⊢
  have listed : x ∈ (xs.filter (fun t => t%4 == 0)).map
      (fun z => (⟨row ci nxt (z/4),false,false⟩ : Arc)) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨found,u⟩)
  obtain ⟨g,mem,ok⟩ := Hinge.member p listed
  refine ⟨g,mem,x,ok,?_,?_⟩
  · simp [x,eq]
  simpa [mask,x] using bit

theorem paid_admit (E : Enc 7 enc ci nxt s3 s4 jl st)
    (keys : Toll.Codes enc key) {u v : List ℕ}
    (hu : PermW 7 u) (hv : PermW 7 v)
    (link : WLink 7 4 u v) (len : n ≤ 5) (bit : m / 2^n % 2 = 1)
    (A : prev = 0 ∨ prev = 2 → ¬ WLink 7 3 (K16.tau2 7 u) v)
    (B : prev ≤ 4 → ¬ WLink 7 3 (u.rotate 1) v)
    (C : n = 5 ∨ n = 3 → ¬ WLink 7 3 u (back v))
    (D : 0 < n → ¬ WLink 7 3 u (v.rotate 6)) :
    let p := fullEnds ci nxt s3 (starts key nxt s4 0)
    let w := actions ci nxt key s3 s4 (enc u) (mode prev)
    Admits p w.any (row ci nxt (enc v)) js prev 1 m n ∨
    Admits p w.short (row ci nxt (enc v)) js prev 1 (m &&& 23) n := by
  have incl : token key nxt (enc u) (enc v) ∈ starts key nxt s4 (mode prev) (enc u) := by
    apply List.mem_map_of_mem
    refine List.mem_filter.mpr ⟨E.s4_mem u v hu hv link,?_⟩
    have avoid : ∀ b : Bool, (b = true → False) → (!b) = true := by
      intro b; cases b <;> simp
    simp only [takeStart,Bool.and_eq_true]
    refine ⟨avoid _ ?_,avoid _ ?_⟩
    · intro issue
      simp only [Bool.and_eq_true,beq_iff_eq] at issue
      obtain ⟨h,hit⟩ := issue
      have u₀ : prev = 0 ∨ prev = 2 := by
        simp only [mode,Bool.or_eq_true,beq_iff_eq] at h
        split_ifs at h <;> first | assumption | contradiction
      rw [E.nxt_eq u (K16.tau2 7 u) hu rfl] at hit
      exact A u₀ (Toll.meets keys (K16.permW_tau2 (by decide) hu) hv hit)
    intro issue
    simp only [Bool.and_eq_true,decide_eq_true_eq] at issue
    obtain ⟨h,hit⟩ := issue
    have u4 : prev ≤ 4 := by
      simp only [mode,Bool.or_eq_true,beq_iff_eq] at h
      split_ifs at h <;> omega
    exact Toll.Divide.admission (source:=true) (target:=false) keys hu hv
      (fun _ => B u4) (by simp) (by
        change Toll.Divide.joins (S.rotl 7 (key (enc u)) 1) (key (enc v)) = true at hit
        simp [Toll.Divide.skip,hit])
  apply inserted incl len bit
  · intro test
    obtain ⟨hb,q⟩ := enc_back E hv
    have e : (shape id nxt (enc v)).c5 = enc (back v) := q
    rw [e] at test
    have a := Toll.meets keys hu hb test
    exact ⟨fun h => C (.inr h) a,fun h => C (.inl h) a⟩
  intro test
  by_contra r
  exact Toll.Divide.admission (source:=false) (target:=true) keys hu hv
    (by simp) (fun _ => D (by omega)) (by
      change Toll.Divide.joins (key (enc u)) (S.rotl 7 (key (enc v)) 6) = true at test
      simp [Toll.Divide.skip,test])

end SuperpermLowerBounds.Seven.Ports.Braid
