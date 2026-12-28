import Fast7.Trim
import Fast7.Wheel

/- An apparent link of weight four that is also a link of weight three can be charged to the preceding row of the table. -/
namespace SuperpermLowerBounds.Seven.Ports
open PS (TRow IsSeq linksT holesT)
open S (PermW WLink code)
open KS (RuleK codeF)
open PS (ovlF excF)

theorem wlink_of_ovlF {k d : ℕ} (hk : 1 ≤ k) (hk15 : k ≤ 15) (hd : d ≤ k) {u v : List ℕ}
    (hu : PermW k u) (hv : PermW k v) (h :
    ovlF (16 ^ (k - 1) - 1) (16 ^ (k - d)) (16 ^ d) (code u) (code v) = true) : WLink k d u v := by
  have hx : PermW k (u.rotate (k - 1)) := hu.rotate _
  have e1 : excF (16 ^ (k - 1) - 1) (code u) = code (u.rotate (k - 1)) := by
    show S.excF (16 ^ (k - 1) - 1) (code u) = _
    rw [S.excF_eq, S.exc_code k u hu.2.1 (hu.lt16 hk15) hk]
  have e2 : code (u.rotate (k - 1)) % 16 ^ (k - d) = code ((u.rotate (k - 1)).drop d) := by
    have hl : ((u.rotate (k - 1)).drop d).length = k - d := by rw [List.length_drop, hx.2.1]
    have hlt := S.code_lt ((u.rotate (k - 1)).drop d)
      (fun a ha => hx.lt16 hk15 a (List.mem_of_mem_drop ha))
    rw [hl] at hlt
    have e : code (u.rotate (k - 1)) =
        code ((u.rotate (k - 1)).take d) * 16 ^ (k - d) + code ((u.rotate (k - 1)).drop d) := by
      conv_lhs => rw [← List.take_append_drop d (u.rotate (k - 1))]
      rw [S.code_append, hl]
    rw [e]
    exact S.mul_add_mod' hlt
  have e3 : code v / 16 ^ d = code (v.take (k - d)) := by
    have hl : (v.drop (k - d)).length = d := by
      rw [List.length_drop, hv.2.1]
      omega
    have hlt := S.code_lt (v.drop (k - d)) (fun a ha => hv.lt16 hk15 a (List.mem_of_mem_drop ha))
    rw [hl] at hlt
    have e : code v = code (v.take (k - d)) * 16 ^ d + code (v.drop (k - d)) := by
      conv_lhs => rw [← List.take_append_drop (k - d) v]
      rw [S.code_append, hl]
    rw [e]
    exact S.mul_add_div' hlt
  unfold ovlF at h
  rw [e1,e2,e3] at h
  refine S.code_inj _ _ ?_ ?_ ?_ (beq_iff_eq.mp h)
  · rw [List.length_drop, List.length_take, hx.2.1,hv.2.1]
    omega
  · exact fun a ha => hx.lt16 hk15 a (List.mem_of_mem_drop ha)
  · exact fun a ha => hv.lt16 hk15 a (List.mem_of_mem_take ha)

theorem terminal {code : ℕ → ℕ → ℕ → ℕ} {fN fS : ℕ → ℕ → ℕ → ℤ}
    {cut : ℕ → ℕ → ℕ → ℤ → ℤ → Bool} (L : List TRow) {t r d : ℕ} {m M : ℤ}
    (rule : RuleK 7 code fN fS cut t r d m M L) :
    code (t+L.countP (fun z => z.1 != 0)) (r+L.length) (d+holesT 7 L) = 1 := by
  induction L generalizing t r d m M
  · simpa [holesT,RuleK] using rule
  rename_i x xs ih
  obtain ⟨kd,Q⟩ := x
  simp only [RuleK] at rule
  have k := rule.1
  have last := ih rule.2.2.2
  simp only [List.countP_cons, List.length_cons,PS.holesT_cons]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp k with rfl | rfl
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using last
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using last

end SuperpermLowerBounds.Seven.Ports
