import Mosaic.Graph

/- Amplify a polynomial fraction of disjoint copies by independent trials. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

theorem growth (k n : ℕ) :
    k^n*k + n*k^n ≤ (k+1)^n*k := by
  induction n
  · simp
  rename_i n ih
  calc
    _ = (k^n*k+n*k^n)*k + k^n*k := by simp only [pow_succ]; ring
    _ ≤ (k+1)^n*k*k + (k+1)^n*k :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by rw [pow_succ]; ring

theorem twice (k : ℕ) (g : 0 < k) : k^k*2 ≤ (k+1)^k := by
  apply Nat.le_of_mul_le_mul_right _ g
  rw [show k^k*2*k=k^k*k+k*k^k by ring]
  exact growth k k

theorem decay {x u y k : ℕ} (g : 0 < k) (p : x+u=y) (w : y ≤ k*u) :
    x^k*2 ≤ y^k := by
  have b : x*(k+1) ≤ y*k := by
    rw [← p,mul_add,add_mul,mul_one,mul_comm u]
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos g k)
  calc
    _ = x^k*(k^k*2) := by ring
    _ ≤ x^k*(k+1)^k := Nat.mul_le_mul_left _ (twice k g)
    _ = (x*(k+1))^k := (mul_pow _ _ _).symm
    _ ≤ (y*k)^k := Nat.pow_le_pow_left b k
    _ = _ := mul_pow _ _ _

variable [Fintype I] [Fintype B] (P : Pack s a I B C)

theorem trials (k q : ℕ) [NeZero (k*q)] (g : 0 < k)
    (w : 3^(Fintype.card I) ≤ k*(Fintype.card B*Fintype.card (Arc s a))) :
    (P.series (k*q)).dense q := by
  have v := Nat.pow_le_pow_left (decay g P.total w) q
  rw [mul_pow,← pow_mul,← pow_mul] at v
  unfold Pack.dense
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm (k*q),pow_mul]
  exact (Nat.mul_le_mul_right _ (P.repeated _)).trans v

omit [Fintype I] [Fintype B] in
theorem cost {m z k : ℕ} (a : 128*(s*s*(3*3))*m≤k) (p : 3^(s*s) ≤ 128*(s*s*(3*3))*m^2*z) :
    3^(s*s) ≤ k*(z*m) := by
  apply p.trans
  rw [show 128*(s*s*(3*3))*m^2*z=128*(s*s*(3*3))*m*(z*m) by ring]
  exact Nat.mul_le_mul_right _ a

abbrev Vault (s a : ℕ) :=
  ∃ (I B C : Type) (_ : Fintype I) (_ : Fintype B) (_ : Fintype C)
      (_ : AddCommGroup C) (P : Pack s a I B C),
    Fintype.card I=2^772 ∧ Fintype.card C=3^2 ∧ P.dense 512 ∧ P.Short (2^108)

abbrev Ink := Fin 0 → Color

theorem ink_size : Fintype.card Ink = 3^0 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

set_option exponentiation.threshold 3000 in
theorem vault (F : Faithful s a I) (l : Fintype.card I=s)
    (big : s=2^108) (pos : 0 < Fintype.card (Arc s a)) (small : 128*Fintype.card (Arc s a) ≤ 2^327) :
    Vault s a := by
  have g : 16 ∣ s := by rw [big]; exact ⟨2^104,by decide⟩
  have q : 0 < s := by rw [big]; decide
  obtain ⟨t,h,v⟩ := contact_cells F l g q pos
  have size : Fintype.card (I × Fin s) = s*s := by rw [Fintype.card_prod,l,Fintype.card_fin]
  have scale : 128*(s*s*(3*3))*Fintype.card (Arc s a) ≤ 2^547 := by
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul_right _ small).trans ?_
    rw [big]
    decide
  obtain ⟨Q,short⟩ := contact_pack (C:=Ink) F (by omega) q h
  let r := 2^547*512
  have z : NeZero r := ⟨by unfold r; decide⟩
  refine ⟨Fin r × (I × Fin s),Q.Batch r, Ink × Color × Color,
    inferInstance,inferInstance,inferInstance,inferInstance,Q.series r,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,size,big]
    unfold r
    decide
  · rw [Fintype.card_prod,ink_size,Fintype.card_prod,Fintype.card_fin]
    decide
  · apply trials Q (2^547) 512
    · decide
    rw [size,Fintype.card_coe]
    exact cost scale v
  have p := Pack.short_series short r
  rw [l.trans big] at p
  exact p

end
end Triad.Interlace.Mosaic
