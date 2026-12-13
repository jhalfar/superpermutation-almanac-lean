import Sharp.Select

open Finset

namespace TwoErasures

namespace Census
open Deletion

variable {M N H B E R k h w t : ℕ}

structure Margin (M k R h w : ℕ) : Prop where
  cuts : 4 ≤ k
  scale : 1024 ≤ h
  spread : h^4 ≤ k
  rare : 8*k^2*(20*(w+1)) ≤ M
  mark : 64 ≤ R
  narrow : 8*R ≤ M
  square : 5*M ≤ R^2
  small : k*R ≤ M*h
  tail : k*h^8*(M-2*R)^(k-1) ≤ M^(k-1)
  many : M^(k-1) ≤ 2*k*h^8*(M-2*R)^(k-1)

theorem bin_loss (m : Margin M k R h w) (n : N=M-2*R) (j : H=R-10)
    (b : B=N-2*H) : B*M ≤ N^2 := by
  have := m.narrow
  have := m.mark
  have e : B+4*R=M+20 := by omega
  have f : N+2*R=M := by omega
  nlinarith only [m.square,congrArg (fun x => x*M) e,congrArg (fun x => x^2) f,
    congrArg (fun x => x*R) f]

theorem quarter (w : 4*H ≤ N) (e : E=N-H) (b : B=N-2*H) :
    E^4 ≤ N^3*B := by
  have a : E+H=N := by omega
  have c : B+2*H=N := by omega
  have f : 2*E^2 ≤ N*(2*B+H) := by
    nlinarith [congrArg (fun x => x*N) c]
  have g : (2*B+H)^2 ≤ 4*N*B := by
    nlinarith [congrArg (fun x => x*B) c]
  nlinarith only [Nat.pow_le_pow_left f 2,Nat.mul_le_mul_left (N^2) g]

theorem thin_center (m : Margin M k R h w) (n : N=M-2*R) (j : H=R-10)
    (b : B=N-2*H) : k*h^8*B^(k-1) ≤ N^(k-1) := by
  have := m.narrow
  have := m.mark
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^(k-1) by positivity)
  rw [mul_assoc,←mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bin_loss m n j b) (k-1))).trans
  rw [sq,mul_pow,←mul_assoc]
  have z := m.tail
  rw [←n] at z
  exact (Nat.mul_le_mul_right _ z).trans_eq (mul_comm _ _)

theorem thin_edges (m : Margin M k R h w) (n : N=M-2*R) (j : H=R-10)
    (e : E=N-H) : h^3*E^(k-1) ≤ N^(k-1) := by
  have := m.narrow
  have := m.mark
  have q := quarter (by omega : 4*H ≤ N) e (b:=rfl)
  have u := thin_center m n j (b:=rfl)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [mul_pow,←pow_mul,show 3*4=4+8 from rfl,pow_add,←pow_mul,mul_comm (k-1) 4,pow_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ m.spread) (Nat.pow_le_pow_left q (k-1))).trans
  rw [mul_pow,←pow_mul,mul_comm 3 (k-1),pow_mul]
  nlinarith only [Nat.mul_le_mul_left ((N^(k-1))^3) u]
#print axioms TwoErasures.Census.thin_edges

def box (M R : ℕ) := Ico R (M-R)

@[simp] theorem box_size (M R : ℕ) : (box M R).card=M-2*R := by
  rw [box,Nat.card_Ico]
  omega

theorem slice_size (m : Margin M k R h w) (n : N=M-2*R) {r : ℕ}
    (l : t ≤ k) (s : r ≤ 2*R) : t*r ≤ 4*h*(N-r) := by
  have := m.narrow
  have e : M ≤ 2*(N-r) := by omega
  nlinarith only [Nat.mul_le_mul l s,m.small,Nat.mul_le_mul_left h e]

theorem edges_few (m : Margin M k R h w) (n : N=M-2*R) (j : H=R-10) {a : ℕ}
    (inside : interval a H ⊆ box M R) :
    16*(few (k-1) (box M R) (interval a H)).card ≤ N^(k-1) := by
  have := m.scale
  have := m.cuts
  have estimate := slice_size m n (show k-1 ≤ k by omega) (show H ≤ 2*R by omega)
  have e := card_few inside (by omega : 1 ≤ 4*h) (by omega : 2 ≤ k-1)
    (by rw [interval_card,box_size,←n]; exact estimate)
  rw [interval_card,box_size,←n] at e
  have d := thin_edges m n j (e:=rfl)
  apply (Nat.mul_le_mul_left 16 e).trans
  nlinarith only [d,Nat.mul_le_mul_right (h^2*(N-H)^(k-1)) (show 768 ≤ h by omega)]

theorem interior_few (m : Margin M k R h w) (n : N=M-2*R) (j : H=R-10)
    (z : t+1=k-1) :
    8*(miss t (M-R) H (box M R)).card ≤ N^(k-1) := by
  have := m.scale
  have := m.cuts
  have := m.narrow
  have e : M-R-R=N := by omega
  have estimate := slice_size m n (show t ≤ k by omega) (show 2*H ≤ 2*R by omega)
  have b := miss_size (a:=R) (b:=M-R) (H:=H) (by omega : 1 ≤ 4*h) (by omega : 2 ≤ t)
    (by rw [e]; exact estimate)
  rw [e] at b
  have d := thin_center m n j (b:=rfl)
  apply (Nat.mul_le_mul_left 8 b).trans
  apply le_trans _ d
  rw [←z,pow_succ (N-2*H)]
  have c : t+1 ≤ k := by omega
  have f : N ≤ 2*(N-2*H) := by omega
  have g : 768*h^2 ≤ h^8 := by
    have q : 768 ≤ h^6 := le_trans (by omega : 768 ≤ h) (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_right _ q).trans_eq (by rw [←pow_add])
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul c f) (Nat.mul_le_mul_right ((N-2*H)^t) g)]

theorem rare_pairs (m : Margin M k R h w) (n : N=M-2*R) (z : t+1+1=k-1) :
    4*(danger t w (box M R)).card ≤ N^(k-1) := by
  have := m.narrow
  apply (Nat.mul_le_mul_left 4 (card_danger _ _ _)).trans
  rw [box_size,←n,←z,pow_succ,pow_succ]
  have h : 4*k^2*(20*(w+1)) ≤ N := by
    have a : M ≤ 2*N := by omega
    nlinarith [m.rare]
  have l := Nat.mul_le_mul (by omega : t+1+1 ≤ k) (by omega : t+1 ≤ k)
  have u := (Nat.mul_le_mul (le_refl 4) (Nat.mul_le_mul_right (20*(w+1)) l))
  nlinarith only [Nat.mul_le_mul_right (N*N^t) u,Nat.mul_le_mul_right (N*N^t) h]
#print axioms TwoErasures.Census.rare_pairs
end Census
end TwoErasures
