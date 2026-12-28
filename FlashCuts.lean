import Fast7.Flash
import BraidGrant

namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram Packed
open Hinge (Own Words)
open S (PermW DoorEq WLink)
open PS (Enc)

def Recent (enc : List ℕ → ℕ) (ci nxt : ℕ → ℕ) (prev : ℕ) (last : List ℕ)
    (used : Words) : Prop :=
  Own enc ci nxt prev last used ∧ last ∈ used ∧ (prev ≤ 4 → back last ∈ used)

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ}
    {jl : List ℕ} {st prev m n : ℕ}
    {v last : List ℕ} {R used : Words}

theorem prior_mem (perm : ∀ w ∈ v::R, PermW 7 w)
    (door : List.IsChain (DoorEq 7) (v::R)) (long : 1 ≤ R.length) :
    back ((v::R).getLast (List.cons_ne_nil _ _)) ∈ v::R := by
  let ne := List.ne_nil_of_length_pos long
  let endPt := R.getLast ne
  let A := v :: R.dropLast
  let nz := List.cons_ne_nil v R.dropLast
  have shape : v :: R = A ++ [endPt] := by
    simp only [A,endPt,List.cons_append,List.dropLast_append_getLast ne]
  have trueEnd : (v::R).getLast (List.cons_ne_nil _ _) = endPt :=
    List.getLast_cons ne
  have c := (List.isChain_append.mp (shape ▸ door)).2.2
  have e : endPt = K16.tau2 7 (A.getLast nz) :=
    c (A.getLast nz) (by rw [List.getLast?_eq_some_getLast nz]; rfl) endPt rfl
  have h : A.getLast nz ∈ v :: R := by
    rw [shape]
    exact List.mem_append_left _ (List.getLast_mem nz)
  rw [trueEnd,e,Toll.back_next (perm _ h).2.1]
  exact h

theorem recent (E : Enc 7 enc ci nxt s3 s4 jl st)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : List.IsChain (DoorEq 7) (v::R))
    (pw : List.Pairwise (fun a b => ¬ a ~r b) (v::R))
    (len : R.length ≤ 5) (incl : ∀ w ∈ v::R, w ∈ used) :
    Recent enc ci nxt (7-2-R.length) ((v::R).getLast (List.cons_ne_nil _ _)) used :=
  ⟨Hinge.row_owns E perm door pw len incl,incl _ (List.getLast_mem _),
    fun h => incl _ (prior_mem perm door (by omega))⟩

theorem long_target (len : n ≤ 5) (bit : m / 2^n % 2 = 1)
    (strict : (m == 32 || (prev ≤ 4 && (m &&& 23) == 0)) = true) :
    n = 5 ∨ n = 3 ∧ prev ≤ 4 := by
  rcases Bool.or_eq_true_iff.mp strict with h|h
  · exact .inl (Toll.must_six len bit h)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have z : Nat.testBit 23 n = false := by
    have e := congrArg (fun x : ℕ => x.testBit n) h.2
    have b : m.testBit n = true := by simpa [Nat.testBit_eq_decide_div_mod_eq] using bit
    simpa [Nat.testBit_and,b] using e
  have k : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact absurd z (by decide)

theorem avoid_shift (E : Enc 7 enc ci nxt s3 s4 jl st)
    (hlast : PermW 7 last) (hv : PermW 7 v)
    (shift : R ≠ [] → ¬ v ~r K16.tau2 7 last)
    (len : 0 < R.length) : ci (enc v) ≠ ci (nxt (enc last)) := by
  intro e
  rw [E.nxt_eq last (K16.tau2 7 last) hlast rfl] at e
  exact shift (List.ne_nil_of_length_pos len) (E.ci_inj _ _ hv (K16.permW_tau2 (by decide) hlast) e)

theorem remains (E : Enc 7 enc ci nxt s3 s4 jl st)
    (hlast : PermW 7 last) (hu : ∀ w ∈ used, PermW 7 w)
    (own : Recent enc ci nxt prev last used)
    (fresh : ∀ w ∈ used, ∀ x ∈ v::R, ¬ w ~r x)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (clear : prev ≤ 4 → prev = 0 ∨ R.length = 3 → ¬ last ~r back v)
    (shift : R ≠ [] → ¬ v ~r K16.tau2 7 last)
    (len : R.length = 5 ∨ R.length = 3 ∧ prev ≤ 4) :
    keep (ci (enc last)) (shape ci nxt (enc last)).c5
      ⟨row ci nxt (enc v),ci (enc v) == ci (nxt (enc last)),
        ci (enc last) == (shape ci nxt (enc v)).c5⟩ = true := by
  have av : ∀ x ∈ used, ∀ c ∈ Hinge.spells ci nxt (R.length+1) (enc v), ci (enc x) ≠ c := by
    intro x hx c hc eq
    rw [Hinge.spelling E perm door] at hc
    obtain ⟨w,hw,q⟩ := List.mem_map.mp hc
    exact fresh x hx w hw (E.ci_inj _ _ (hu _ hx) (perm _ hw) (eq.trans q.symm))
  have no0 : ci (enc last) ≠ ci (enc v) := fun h =>
    fresh _ own.2.1 _ List.mem_cons_self (E.ci_inj _ _ hlast (perm _ List.mem_cons_self) h)
  have noS := avoid_shift E hlast (perm v List.mem_cons_self) shift (by omega)
  have noR : ci (enc last) ≠ (shape ci nxt (enc v)).c5 := by
    rcases len with full|⟨four,ok⟩
    · exact av _ own.2.1 _ (by rw [full]; simp [Hinge.spells,shape])
    obtain ⟨h,q⟩ := enc_back E (perm _ List.mem_cons_self)
    exact fun k => clear ok (.inr four) (E.ci_inj _ _ hlast h (k.trans (congrArg ci q)))
  have noB : ¬ ((shape ci nxt (enc last)).c5 = (shape ci nxt (enc v)).c3 ∧
      ci (enc last) = (shape ci nxt (enc v)).c4) := by
    intro g
    rcases len with full|⟨four,ok⟩
    · exact av _ own.2.1 _ (by rw [full]; simp [Hinge.spells,shape]) g.2
    have t : (shape ci nxt (enc last)).c5 = ci (enc (back last)) :=
      congrArg ci (enc_back E hlast).2
    exact av _ (own.2.2 ok) _ (by rw [four]; simp [Hinge.spells,shape])
      (t.symm.trans g.1)
  have avoid : ∀ b : Bool, (b = true → False) → (!b) = true := by
    intro b; cases b <;> simp
  simp only [keep,Bool.and_eq_true]
  refine ⟨⟨⟨avoid _ ?_,avoid _ ?_⟩,bne_iff_ne.mpr no0⟩,avoid _ ?_⟩
  · exact fun h => noS (beq_iff_eq.mp h)
  · exact fun h => noR (beq_iff_eq.mp h)
  intro h
  have z := Bool.and_eq_true_iff.mp h
  exact noB ⟨beq_iff_eq.mp z.1,beq_iff_eq.mp z.2⟩

end SuperpermLowerBounds.Seven.Ports.Flash
