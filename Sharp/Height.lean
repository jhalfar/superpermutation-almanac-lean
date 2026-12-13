import Sharp.Sign

open CoefficientTwoPrecision CoefficientTwoPrecision.FiniteRoles
open PositiveParking Equiv.Perm

open Finset
namespace TwoErasures

variable {k M n m : ℕ} {A B : Place k}

theorem exec_append (W Y : List (Fin k)) (A : Place k) :
    execute (W++Y) A=execute Y (execute W A) := by
  induction W generalizing A
  · rfl
  rename_i i W ih
  exact ih (update i A)

theorem unchanged (i : Fin k) (A : Place k) (W : List (Fin k)) (noneHit : i∉W) :
    execute W A (some i)=A (some i) := by
  induction W generalizing A
  · rfl
  rename_i j W ih
  rw [List.mem_cons,not_or] at noneHit
  rw [FiniteRoles.execute,ih _ noneHit.2,update_other j i A noneHit.1]

theorem equal_count (i : Fin k) (A : Place k) {U W : List (Fin k)} (s : U <+: W)
    (h : U.count i=W.count i) : execute U A (some i)=execute W A (some i) := by
  obtain ⟨Y,rfl⟩ := s
  rw [List.count_append] at h
  rw [exec_append,unchanged i (execute U A) Y (List.count_eq_zero.mp (by omega))]

theorem comes_back (A : Place k) (div : k+1 ∣ M) :
    execute (repeatWord M (List.finRange k)) A=A := by
  have e := execute_lift_agrees (repeatWord M (List.finRange k)) A
  rw [NormalContour.normal_word_labels M k div] at e
  ext1 i
  cases i
  · exact e.1.symm
  rename_i i
  exact (e.2 i).symm.trans (lift_stationary A i)

theorem mod_count (i : Fin k) (A : Place k) {U V W : List (Fin k)} (e : execute W A=A)
    (a : U <+: V) (b : V <+: W) (w : W.count i=M)
    (r : (U.count i : ZMod M)=↑(V.count i)) : execute U A (some i)=execute V A (some i) := by
  have uv : U.count i ≤ V.count i := by
    obtain ⟨_,rfl⟩ := a
    rw [List.count_append]
    omega
  have vw : V.count i ≤ M := by
    obtain ⟨_,rfl⟩ := b
    rw [List.count_append] at w
    omega
  by_cases same : U.count i=V.count i
  · exact equal_count i A a same
  have wrap : V.count i=U.count i+M := by
    by_contra v
    have q : ((↑(V.count i)-↑(U.count i) : ℤ) : ZMod M)=0 := by push_cast; rw [r,sub_self]
    have := exact_zero q (by omega) (by omega)
    omega
  have g : ([] : List (Fin k)) <+: U := List.nil_prefix
  have x := equal_count i A g (by simp only [List.count_nil]; omega)
  have y := equal_count i A b (by omega)
  rw [←x,y,e]
  rfl

def visits (M n : ℕ) (i : Fin k) : ZMod M :=
  ↑(((repeatWord M (List.finRange k)).take n).count i.rev)

theorem stationary (i : Fin k) (B : Place k) (div : k+1 ∣ M)
    (h : visits M n i=visits M m i) :
    atTime M n B (some i)=atTime M m B (some i) := by
  let W := repeatWord M (List.finRange k)
  have count : W.count i.rev=M := by
    rw [show W=repeatWord M (List.finRange k) from rfl,count_repeatWord,
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange i.rev),mul_one]
  rcases le_total n m with a|a
  · exact mod_count i.rev B (comes_back B div) (List.take_prefix_take_left a) (List.take_prefix m W) count h
  exact (mod_count i.rev B (comes_back B div) (List.take_prefix_take_left a)
    (List.take_prefix n W) count h.symm).symm

theorem progress_front (hk : 0 < k) (i : Fin k) (n : ℕ) :
    progress (front hk n) i=if i.rev.val < n%k then 1 else 0 := by
  have p := Nat.mod_lt n hk
  simp only [progress,front,Fin.lt_def,Fin.val_rev]
  split_ifs <;> omega

theorem visits_val (hk : 0 < k) (a : n < M*k) (i : Fin k) :
    visits M n i=↑(n/k : ℕ)+↑(progress (front hk n) i) := by
  rw [visits,NormalPrefixes.normal_count_at_index hk M n a i.rev,progress_front,Nat.cast_add]
  split <;> simp

theorem identify (hk : 0 < k) (div : k+1 ∣ M) (h : sign A=sign B)
    (a : n < M*k)
    (diag : ∀ i j, Matches (atTime M n A) (atTime M m B) i j → i=j)
    (same : ∀ i, Matches (atTime M n A) (atTime M m B) i i → visits M n i=visits M m i) : A=B := by
  apply at_inj M n
  apply from_matches hk (signs h a a rfl) diag
  intro i eq
  rw [stationary i B div (same i eq)]
  exact eq
#print axioms TwoErasures.identify
end TwoErasures
