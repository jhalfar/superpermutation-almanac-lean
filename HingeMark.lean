import Fast7.Hinge
import Fast7.TurnSound

/- A pending choice need not be resolved before trying another row.
   For a particular witness choose the side it used. At a fresh class
   a tag can only be on the unused side, so its peer can be activated.
   Unknown tags at or above the top are treated as ordinary marks. -/
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram
open S (PermW)
open PS (Enc MInv)
abbrev Words := List (List ℕ)

def Returns (Z B : ByteArray) : Prop :=
  ∀ c, Z.get! c ≠ 0 → Z.get! c = B.get! c

theorem Returns.refl (B) : Returns B B := fun _ _ => rfl
theorem Returns.trans {A B C} (a : Returns A B) (b : Returns B C) : Returns A C := by
  intro c h
  have t := a c h
  exact t.trans (b c (by rwa [← t]))
theorem Returns.sub {Z B} (h : Returns Z B) : S.Sub Z B := by
  intro j hj
  rwa [← h j hj]
theorem Returns.back {B Z : ByteArray} {c : ℕ} (h : Returns Z (B.set! c 1)) :
    Returns (Z.set! c (B.get! c)) B := by
  intro i hi
  rw [S.get!_set!] at hi ⊢
  by_cases e : c = i
  · subst i
    simp only [ite_true] at hi ⊢
    split at hi
    · rename_i ok
      exact ite_eq_left ok
    contradiction
  rw [ite_eq_right e] at hi ⊢
  rw [h i hi,S.get!_set!,ite_eq_right e]

theorem peer_small {n : ℕ} (lim : n < 62) :
    n ^^^ 1 = if n%2 = 0 then n+1 else n-1 := by
  have ck : checkAll (fun i => decide (i ^^^ 1 = if i%2 = 0 then i+1 else i-1)) 62 = true := by
    decide +kernel
  exact of_decide_eq_true (checkAll_get ck lim)

structure Assignment (S : ℕ → Prop) (top occ : ℕ) : Prop where
  start : 2 ≤ top
  limit : top ≤ 62
  even : top % 2 = 0
  zero : ¬ S 0
  one : S 1
  other : ∀ i, i < top → ¬ S i → S (i ^^^ 1)
  active : ∀ i, occ.testBit i = true → i < top ∧ S i

def Explains (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (B : ByteArray)
    (top : ℕ) (S : ℕ → Prop) (used : Words) : Prop :=
  ∀ c, top ≤ (B.get! c).toNat ∨ S (B.get! c).toNat → ∃ w ∈ used, c = ci (enc w)

def Visible (enc : List ℕ → ℕ) (ci : ℕ → ℕ) (B : ByteArray)
    (top occ : ℕ) (used : Words) : Prop :=
  ∃ S, Assignment S top occ ∧ Explains enc ci B top S used

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}
    {S : ℕ → Prop} {B Z : ByteArray} {top occ : ℕ} {used : Words}

theorem Assignment.peer (h : Assignment S top occ) {i : ℕ} (lt : i < top) :
    i ^^^ 1 < top := by
  have := h.limit
  rw [peer_small (by omega)]
  have := h.even
  split <;> omega

theorem Assignment.update (h : Assignment S top occ) (v : UInt8)
    (lt : v.toNat < top) (no : ¬ S v.toNat) :
    Assignment S top (activate occ v) := by
  refine ⟨h.start,h.limit,h.even,h.zero,h.one,h.other,?_⟩
  intro i hi
  unfold activate at hi
  split at hi
  · exact h.active i hi
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq] at hi
  rcases hi with a|a
  · exact h.active i a
  subst i
  exact ⟨h.peer lt,h.other _ lt no⟩

theorem Visible.initial (h : MInv enc ci B used) : Visible enc ci B 2 0 used := by
  refine ⟨fun i => i = 1,⟨by decide,by decide,by decide,by decide,rfl,?_,?_⟩,?_⟩
  · intro i lt ne
    have e : i = 0 := by omega
    subst i
    rfl
  · intro i hi
    simp at hi
  intro c test
  apply h
  intro z
  simp [z] at test

theorem Visible.sub (h : Visible enc ci B top occ used) (r : Returns Z B) :
    Visible enc ci Z top occ used := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s,a,?_⟩
  intro c hc
  by_cases z : Z.get! c = 0
  · have := a.start
    simp only [z,UInt8.toNat_zero] at hc
    exact (hc.elim (fun h => by omega) a.zero).elim
  rw [r c z] at hc
  exact b c hc

theorem Visible.extend (E : Enc 7 enc ci nxt s3 s4 jl st)
    (h : Visible enc ci B top occ used)
    (perms : ∀ w ∈ used, PermW 7 w)
    {v : List ℕ} (pv : PermW 7 v) (fresh : ∀ w ∈ used, ¬ w ~r v) :
    let c := ci (enc v)
    busy occ (B.get! c) = false ∧
    Visible enc ci (B.set! c 1) top (activate occ (B.get! c)) (used ++ [v]) := by
  obtain ⟨s,a,b⟩ := h
  let c := ci (enc v)
  have no : ¬ (top ≤ (B.get! c).toNat ∨ s (B.get! c).toNat) := by
    intro bad
    obtain ⟨w,hw,eq⟩ := b c bad
    exact fresh w hw (E.ci_inj _ _ (perms w hw) pv eq.symm)
  obtain ⟨n,k⟩ := not_or.mp no
  have free : busy occ (B.get! c) = false := by
    have ne : B.get! c ≠ 1 := fun e => k (by rw [e]; exact a.one)
    have off : occ.testBit (B.get! c).toNat = false := by
      cases e : occ.testBit (B.get! c).toNat
      · rfl
      exact (k (a.active _ e).2).elim
    simp [busy,ne,off]
  refine ⟨free,s,a.update _ (lt_of_not_ge n) k,?_⟩
  intro i hi
  by_cases same : c = i
  · exact ⟨v,by simp,same.symm⟩
  rw [S.get!_set!,ite_eq_right same] at hi
  obtain ⟨w,hw,e⟩ := b i hi
  exact ⟨w,List.mem_append_left _ hw,e⟩
end SuperpermLowerBounds.Seven.Ports.Hinge
