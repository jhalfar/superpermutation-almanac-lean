import Sharp.Explicit

/-! A narrower sampling margin. The larger lower bound on the number of cuts pays for the fourth power used in the two edge estimates. -/

open Finset
namespace TwoErasures
namespace Census
open Deletion
variable {M N H B E R k h w t a b j : ℕ}
variable {S I : Finset ℕ}

/-- For at most two hits, keep the factor two from the binomial coefficient. -/
theorem sharp_few (inc : I ⊆ S) (tp : 2 ≤ t)
    (bound : t*I.card ≤ 1025*(S.card-I.card)) :
    (few t S I).card ≤ 526339*(S.card-I.card)^t := by
  let W := (S.card-I.card)^t
  have b (j : ℕ) (_u : j ≤ 2) :
      (exact_hits t S I j).card ≤ t.choose j*(I.card^j*(S.card-I.card)^(t-j)) := by
    apply (card_biUnion_le_card_mul _ _ (I.card^j*(S.card-I.card)^(t-j))
      (fun U h => by rw [prescribed_card inc,(mem_powersetCard.mp h).2])).trans
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  have z : (exact_hits t S I 0).card ≤ W := by
    simpa [W] using b 0 (by decide)
  have o : (exact_hits t S I 1).card ≤ 1025*W := by
    apply (b 1 (by decide)).trans
    rw [Nat.choose_one_right,pow_one,←mul_assoc]
    refine (Nat.mul_le_mul_right _ bound).trans_eq ?_
    unfold W
    rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤t)]
  have p : 2*(exact_hits t S I 2).card ≤ 1025^2*W := by
    apply (Nat.mul_le_mul_left 2 (b 2 (by decide))).trans
    rw [←mul_assoc]
    have q : 2*t.choose 2 ≤ t^2 := by
      rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      rw [sq]
      omega
    refine (Nat.mul_le_mul_right _ q).trans ?_
    rw [←mul_assoc,←mul_pow]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans_eq ?_
    unfold W
    rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le tp]
  unfold few
  apply card_biUnion_le.trans
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  change _ ≤ 526339*W
  omega

theorem sharp_miss (tp : 2 ≤ t)
    (bound : t*(2*H) ≤ 1025*(b-a-2*H)) :
    (miss t b H (Ico a b)).card ≤ (t+1)*((b-a)*(526339*(b-a-2*H)^t)) := by
  rw [←Nat.card_Ico a b]
  apply card_extend
  intro y u
  split
  · rename_i h
    have inc : interval (y+1) (2*H) ⊆ Ico a b :=
      Ico_subset_Ico (by have := (mem_Ico.mp u).1; omega) h
    have v := sharp_few inc tp (by rw [interval_card,Nat.card_Ico]; exact bound)
    rwa [interval_card] at v
  simp

structure Slim (M k R h w : ℕ) : Prop where
  cuts : 4 ≤ k
  scale : 1024 ≤ h
  spread : h^9 ≤ k
  rare : 16*k^2*(20*(w+1)) ≤ M
  mark : 64 ≤ R
  narrow : 8*R ≤ M
  square : 5*M ≤ R^2
  small : k*R ≤ M*512
  tail : k*2097152*(M-2*R)^(k-1) ≤ M^(k-1)
  many : M^(k-1) ≤ 2*k*2097152*(M-2*R)^(k-1)

theorem slim_bin_loss (m : Slim M k R h w) (n : N=M-2*R) (j : H=R-10)
    (b : B=N-2*H) : B*M ≤ N^2 := by
  have := m.narrow
  have := m.mark
  have e : B+4*R=M+20 := by omega
  have f : N+2*R=M := by omega
  nlinarith only [m.square,congrArg (fun x => x*M) e,congrArg (fun x => x^2) f,
    congrArg (fun x => x*R) f]

theorem slim_thin_center (m : Slim M k R h w) (n : N=M-2*R) (j : H=R-10)
    (b : B=N-2*H) : k*2097152*B^(k-1) ≤ N^(k-1) := by
  have := m.narrow
  have := m.mark
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^(k-1) by positivity)
  rw [mul_assoc,←mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (slim_bin_loss m n j b) (k-1))).trans
  rw [sq,mul_pow,←mul_assoc]
  have z := m.tail
  rw [←n] at z
  exact (Nat.mul_le_mul_right _ z).trans_eq (mul_comm _ _)

theorem slim_thin_edges (m : Slim M k R h w) (n : N=M-2*R) (j : H=R-10)
    (e : E=N-H) : 2^27*E^(k-1) ≤ N^(k-1) := by
  have := m.narrow
  have := m.mark
  have q := quarter (by omega : 4*H ≤ N) e (b:=rfl)
  have u := slim_thin_center m n j (b:=rfl)
  have scale : (2^27)^4 ≤ k*2097152 := by
    have size : 1024^9 ≤ k := (Nat.pow_le_pow_left m.scale 9).trans m.spread
    exact le_trans (by decide : (2^27)^4 ≤ 1024^9*2097152) (Nat.mul_le_mul_right _ size)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [mul_pow,←pow_mul E,mul_comm (k-1) 4,pow_mul]
  apply (Nat.mul_le_mul scale (Nat.pow_le_pow_left q (k-1))).trans
  rw [mul_pow,←pow_mul,mul_comm 3 (k-1),pow_mul]
  nlinarith only [Nat.mul_le_mul_left ((N^(k-1))^3) u]

theorem tiny_radius (m : Slim M k R h w) : 8192*R ≤ M := by
  have huge := (Nat.pow_le_pow_left m.scale 9).trans m.spread
  have p := Nat.mul_le_mul_right R huge
  have := m.small
  omega

theorem slim_edges_few (m : Slim M k R h w) (n : N=M-2*R) (j : H=R-10) {a : ℕ}
    (inside : interval a H ⊆ box M R) :
    64*(few (k-1) (box M R) (interval a H)).card ≤ N^(k-1) := by
  have := tiny_radius m
  have := m.cuts
  have estimate : (k-1)*H ≤ 513*(N-H) := by
    have := (Nat.mul_le_mul (Nat.sub_le k 1) (show H≤R by omega)).trans m.small
    omega
  have e := card_few inside (by decide : 1 ≤ 513) (by omega : 2 ≤ k-1)
    (by rw [interval_card,box_size,←n]; exact estimate)
  rw [interval_card,box_size,←n] at e
  have d := slim_thin_edges m n j (e:=rfl)
  apply (Nat.mul_le_mul_left 64 e).trans
  omega

theorem slim_interior_few (m : Slim M k R h w) (n : N=M-2*R) (j : H=R-10)
    (z : t+1=k-1) :
    3*(miss t (M-R) H (box M R)).card ≤ N^(k-1) := by
  have := m.cuts
  have := tiny_radius m
  have e : M-R-R=N := by omega
  have estimate : t*(2*H) ≤ 1025*(N-2*H) := by
    rw [mul_left_comm]
    have := (Nat.mul_le_mul (show t≤k by omega) (show H≤R by omega)).trans m.small
    omega
  have b := sharp_miss (a:=R) (b:=M-R) (H:=H) (by omega : 2 ≤ t)
    (by rw [e]; exact estimate)
  rw [e] at b
  have d := slim_thin_center m n j (b:=rfl)
  apply (Nat.mul_le_mul_left 3 b).trans
  apply le_trans _ d
  rw [←z,pow_succ (N-2*H)]
  have c : t+1 ≤ k := by omega
  have f : 1579017*N ≤ 2097152*(N-2*H) := by
    have g : 4*N ≤ 5*(N-2*H) := by omega
    linarith only [g, Nat.zero_le (N-2*H)]
  have p := Nat.mul_le_mul_right ((N-2*H)^t) (Nat.mul_le_mul c f)
  linarith only [p]

theorem slim_rare_pairs (m : Slim M k R h w) (n : N=M-2*R) (z : t+1+1=k-1) :
    8*(danger t w (box M R)).card ≤ N^(k-1) := by
  have := m.narrow
  apply (Nat.mul_le_mul_left 8 (card_danger _ _ _)).trans
  rw [box_size,←n,←z,pow_succ,pow_succ]
  have h : 8*k^2*(20*(w+1)) ≤ N := by
    have a : M ≤ 2*N := by omega
    nlinarith [m.rare]
  have l := Nat.mul_le_mul (by omega : t+1+1 ≤ k) (by omega : t+1 ≤ k)
  have u := (Nat.mul_le_mul (le_refl 8) (Nat.mul_le_mul_right (20*(w+1)) l))
  nlinarith only [Nat.mul_le_mul_right (N*N^t) u,Nat.mul_le_mul_right (N*N^t) h]

theorem slim_survivors (m : Slim M (t+1+1+1) R h w) :
    ∃ U : Finset (Sample (t+1+1)), (∀ f ∈ U, Useful M R w f) ∧
      (M-2*R)^(t+1+1) ≤ 2*U.card := by
  let S := box M R
  let N := M-2*R
  let H := R-10
  let u := cube (t+1+1) S
  let a := few (t+1+1) S (interval R H)
  let b := few (t+1+1) S (interval (M-R-H) H)
  let g := miss (t+1) (M-R) H S
  let z := danger t w S
  let bad := (a ∪ b) ∪ (g ∪ z)
  refine ⟨u \ bad,?_,?_⟩
  · intro f member
    obtain ⟨x,y⟩ := mem_sdiff.mp member
    simp only [bad,mem_union,not_or] at y
    have c := not_few (I:=interval R H) x y.1.1
    have l := not_few (I:=interval (M-R-H) H) x y.1.2
    refine ⟨mem_cube.mp x,no_danger x y.2.2,?_⟩
    intro r lo hi
    exact dense m.mark (by have := m.narrow; omega) rfl rfl x y.2.1 c l lo hi
  have := m.narrow
  have ha : 64*a.card ≤ N^(t+1+1) :=
    slim_edges_few m rfl rfl (Ico_subset_Ico (le_refl _) (by omega))
  have hb : 64*b.card ≤ N^(t+1+1) :=
    slim_edges_few m rfl rfl (Ico_subset_Ico (by omega) (by omega))
  have hg : 3*g.card ≤ N^(t+1+1) := slim_interior_few m rfl rfl rfl
  have hz : 8*z.card ≤ N^(t+1+1) := slim_rare_pairs m rfl rfl
  have badsize : 2*bad.card ≤ N^(t+1+1) := by
    have := card_union_le (a∪b) (g∪z)
    have := card_union_le a b
    have := card_union_le g z
    unfold bad
    omega
  have card : u.card=N^(t+1+1) := by rw [show u=cube _ S from rfl,card_cube,box_size]
  have diff := le_card_sdiff bad u
  change N^(t+1+1) ≤ _
  omega

theorem Slim.abundant (m : Slim M k R h w) (bound : M ≤ 2^w) :
    Abundant M k R (4*2097152) := by
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1+1+1 := ⟨k-3,by have := m.cuts; omega⟩
  obtain ⟨H,good,big⟩ := slim_survivors m
  apply enough_shapes H good m.mark (by have := m.narrow; omega) bound
  exact m.many.trans ((Nat.mul_le_mul_left _ big).trans_eq (by ring))

variable {d : ℕ}

end Census

namespace QuotientGrid

open Census Round4.Rate

variable {d n l k M R w G V : ℕ}

theorem Window.bulk (g : Window d n l) : bits d ≤ 2^d := by
  have t := bits_large g.dim
  omega

theorem Window.ninth (g : Window d n l) : bits d^9 ≤ 2*l^d := by
  have hd : 27 ≤ d := by have := g.dim; omega
  have z := (Nat.pow_le_pow_right (by decide : 0<2) hd).trans g.left.le
  have root : 2^9 ≤ l := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    norm_num
    nlinarith
  have e := Nat.pow_le_pow_left g.bulk 9
  rw [←pow_mul,mul_comm d 9,pow_mul] at e
  exact e.trans ((Nat.pow_le_pow_left root d).trans (by omega))

end QuotientGrid
end TwoErasures

open CoefficientTwoPrecision StageState SourceUniverse
open Round4.Rate

namespace TwoErasures

variable {M k R A b n L D : ℕ}

theorem close_cost {n k D L X t : ℚ} (p : 0 < L) (d : 36 ≤ D) (small : 32*D ≤ k)
    (wide : k ≤ n) (_half : n ≤ 2*L) (left : D*(n-L) ≤ n)
    (cost : L*k*X ≤ (2*k+8)*(1-t)) (rem : n^2*t ≤ 1) (t0 : 0 ≤ t) :
    n*X+2*n*t ≤ 2+(5/2)/D := by
  have dp : 0 < D := by linarith
  have kp : 0 < k := by linarith
  have np : 0 < n := by linarith
  have pay : 4*L*D*X ≤ 8*D+1 := by
    apply le_of_mul_le_mul_left _ kp
    have c := mul_le_mul_of_nonneg_left cost dp.le
    linarith only [c,small,show 0 ≤ D*((2*k+8)*t) by positivity]
  have spread : 32*n ≤ 33*L := by
    by_cases h : n ≤ L
    · linarith
    have r := mul_le_mul_of_nonneg_right d (show 0 ≤ n-L by linarith)
    linarith
  have width : 32*n*D ≤ L*(32*D+33) := by linarith
  have u : 8*D*(n*X) ≤ 16*D+19 := by
    apply le_of_mul_le_mul_left _ (mul_pos p dp)
    have h := mul_le_mul_of_nonneg_left pay (mul_pos np dp).le
    have h' := mul_le_mul_of_nonneg_right width (show 0 ≤ 8*D+1 by positivity)
    linarith only [h,h',mul_le_mul_of_nonneg_left d p.le,p]
  have v := mul_le_mul_of_nonneg_right (small.trans wide) (show 0 ≤ n*t by positivity)
  rw [←sub_le_iff_le_add',le_div_iff₀ dp]
  linarith only [u,v,rem]

theorem close_from_stage {j : ℕ} (S : BuiltStage j) (size : j+3=n)
    (price : (n:ℚ)*(S.X+S.zmass)+2*n*S.p ≤ 2+(5/2)/D) : Upper n ((5/2)/D) := by
  subst n
  obtain ⟨w,covers,l⟩ := joined_endpoint S
  refine ⟨w,covers,l.trans ?_⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [←mul_add]
  have r := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at r ⊢
  exact r

theorem close_assemble (hk : 4 ≤ k) (hm : 2*(k+1)^2 ≤ n) (p : 0 < A)
    (dp : 36 ≤ D) (dk : 32*D ≤ k) (width : D*((k+1)*(A*b+1)+3) ≤ n) (small : n^2 ≤ 2^b)
    (s : ∀ M, n ≤ 2*M → M ≤ n → k+1 ∣ M → Supply M k A) : Upper n ((5/2)/D) := by
  let w := (k+1)*(A*b)
  let u := n-3-w
  let L := u-u%(k+1)
  have div : k+1 ∣ L := Nat.dvd_sub_mod u
  have rwid : (k+1)*(A*b+1)=w+(k+1) := Nat.mul_succ _ _
  rw [rwid] at width
  have sha := (Nat.mul_le_mul_right _ dp).trans width
  have mod := Nat.mod_lt u (show 0 < k+1 by omega)
  have close : n ≤ L+(w+(k+1)+3) := by unfold L; unfold u at *; omega
  have half : n ≤ 2*L := by omega
  have dl : D*(n-L) ≤ n := (Nat.mul_le_mul_left D (by omega)).trans width
  have bound : L+(k+1)*(A*b)+3 ≤ n := by change L+w+3 ≤ n; unfold L u; omega
  have hL : (k+1)^2 ≤ L := by omega
  obtain ⟨S,h,t⟩ := padded hk hL div p (fun M l => s M (by omega)) bound small
  have pl : 0 < L := by nlinarith
  have big : k ≤ n := by nlinarith
  have dn : L ≤ n := by omega
  apply close_from_stage S (by omega)
  apply close_cost (L:=(L:ℚ)) (k:=(k:ℚ)) _ _ _ _ _ _ t h S.p_nonneg
  all_goals first | exact_mod_cast pl | exact_mod_cast dp | exact_mod_cast dk | exact_mod_cast big |
    exact_mod_cast half | (rw [←Nat.cast_sub dn]; exact_mod_cast dl)
#print axioms TwoErasures.close_assemble
end TwoErasures

namespace TwoErasures.Census

variable {k M : ℕ}

set_option exponentiation.threshold 16000 in
theorem radius_window (kh : 1024^9 ≤ k) (size : 2*k ≤ M) (small : k ≤ 2^1250) :
    ∃ r, 8*r ≤ M ∧ k*r ≤ M*512 ∧ k*2097152*(M-2*r)^(k-1) ≤ M^(k-1) := by
  have kp : 0 < k := by omega
  let r := M*512/k
  have cut : k*r ≤ M*512 := Nat.mul_div_le _ _
  have cap : 8*r ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ kp
    linarith only [cut,Nat.mul_le_mul_left M (show 8*1024 ≤ k by omega)]
  refine ⟨r,cap,cut,?_⟩
  let b := (k-1)/4000
  have bd : b*4000 ≤ k-1 := Nat.div_mul_le_self _ _
  have low : k ≤ 4008*b := by unfold b; omega
  have large : 501*M ≤ k*r := by
    have a := Nat.lt_mul_div_succ (M*512) kp
    change M*512 < k*(r+1) at a
    rw [mul_add,mul_one] at a
    omega
  have rev : M ≤ 4*b*(2*r) := by
    linarith only [large,Nat.mul_le_mul_right r low]
  have enough : k*2097152*(2*4000)^4000 ≤ 10000^4000 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)).trans (by decide)
  apply ratio_growth (Nat.sub_le _ _) (by omega) _ bd enough
  rw [show M-(M-2*r)=2*r by omega]
  linarith only [rev,Nat.sub_le M (2*r)]

theorem fixed_margins (spread : 1024^9 ≤ k)
    (size : 16*k^2*(20*(2500+1)) ≤ M) (small : k ≤ 2^1250) :
    ∃ R, Slim M k R 1024 2500 ∧ k*R ≤ M*512 := by
  have kp : 4 ≤ k := by omega
  have ph : 1024 ≤ 1024 := le_rfl
  have wide : 160*k^2 ≤ M := by omega
  have huge : 256*k ≤ M := by nlinarith
  have pos : 0 < M := by omega
  let q := k*2097152
  have four : 4 ≤ q := kp.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨r,cap,cut,hits⟩ := radius_window spread (by omega : 2*k ≤ M) small
  have ex : ∃ x, q*(M-2*x)^(k-1) ≤ M^(k-1) := ⟨r,hits⟩
  let R := Nat.find ex
  have hr : R ≤ r := Nat.find_min' ex hits
  have u : q*(M-2*R)^(k-1) ≤ M^(k-1) := Nat.find_spec ex
  have lo : M ≤ 4*k*R :=
    (lower_radius four pos u).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)))
  have mark : 64 ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by omega)
    linarith
  have narrow : 8*R ≤ M := by omega
  have square : 5*M ≤ R^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*k^2 by positivity)
    linarith only [Nat.pow_le_pow_left lo 2,Nat.mul_le_mul_right M wide,Nat.zero_le (k^2*M)]
  have hit := (Nat.mul_le_mul_left k hr).trans cut
  refine ⟨R,⟨kp,ph,spread,size,mark,narrow,square,hit,u,?_⟩,hit⟩
  have prev := Nat.find_min ex (show R-1 < R by omega)
  have better : M^(k-1) < q*(M-2*R+2)^(k-1) := by
    rw [←show M-2*(R-1)=M-2*R+2 by omega]
    exact lt_of_not_ge prev
  have close := safe_loss (by omega : M-2*R ≤ M-2*R+2) (by omega)
    (show 2*(k-1)*((M-2*R+2)-(M-2*R)) ≤ M-2*R+2 by rw [Nat.add_sub_cancel_left]; omega)
  apply better.le.trans
  exact (Nat.mul_le_mul_left q close).trans_eq (by unfold q; ring)

end TwoErasures.Census

open Finset
namespace TwoErasures.QuotientGrid
open Census Round4.Rate

namespace Flat

set_option exponentiation.threshold 3000

variable {d n l M R : ℕ}
-- The flat construction has its own divisor and only needs enough
-- room for a side of 12d. The older cost estimate for the dyadic
-- construction imposes a much larger lower bound on n.
structure RangeFit (d n : ℕ) : Prop where
  dim : 27 ≤ d
  lo : (24*d)^(2*d) ≤ n
  hi : n<2^((d+1)^2)

theorem RangeFit.of_band (g : Band d n) : RangeFit d n := by
  refine ⟨g.dim,?_,g.hi⟩
  rw [pow_mul]
  apply g.low_power
  apply le_trans _ (bits_larger g.dim)
  unfold bits
  linarith only [Nat.zero_le d,Nat.zero_le (d^2)]

theorem RangeFit.minimum (g : RangeFit d n) : 2^504 ≤ n := by
  have p := g.dim
  refine le_trans (by decide : 2^504 ≤ (24*27)^54) (le_trans ?_ g.lo)
  exact (Nat.pow_le_pow_left (by omega : 24*27 ≤ 24*d) 54).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem RangeFit.huge (g : RangeFit d n) : 16 ≤ n :=
  le_trans (by decide : 16 ≤ 2^504) g.minimum

structure Grid (d n l : ℕ) : Prop extends RangeFit d n where
  side : 12*d ≤ l
  high : ((2*l)^d)^2 ≤ n
  low : n ≤ 2*((2*l)^d)^2

theorem Grid.right (g : Grid d n l) : (2*l)^2 ≤ 8*2^d := by
  have dim := g.dim
  apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
  rw [←pow_mul,mul_comm 2 d,pow_mul]
  refine g.high.trans (g.hi.le.trans ?_)
  rw [show 8=2^3 by decide, ←pow_add, ←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Grid.tie (_g : Grid d n l) : 2*l^d*2^d=2*(2*l)^d := by
  rw [mul_pow]
  ring

theorem Grid.lt (g : Grid d n l) : 1024 ≤ bits d :=
  Nat.pow_le_pow_left (by have := g.dim; omega : 32 ≤ 2*d+1) 2

theorem Grid.ninth (g : Grid d n l) : bits d^9 ≤ 2*l^d := by
  have hd := g.dim
  have a := g.side
  unfold bits
  rw [←pow_mul]
  refine (Nat.pow_le_pow_left (by omega : 2*d+1≤l) _).trans ?_
  exact (Nat.pow_le_pow_right (by omega : 0<l) (by omega : 2*9≤d)).trans (by omega)

theorem Grid.cuts (g : Grid d n l) : 64*bits d ≤ 2*l^d := by
  have hi := g.lt
  apply le_trans _ g.ninth
  rw [show (9:ℕ)=8+1 by decide,pow_succ]
  exact Nat.mul_le_mul_right _ ((by omega : 64≤bits d).trans (Nat.le_self_pow (by decide : 8≠0) _))

theorem Grid.room (g : Grid d n l) :
    2*(8*(2*l^d)^2*(20*(bits d+1))) ≤ n :=
  relaxed g.tie g.high (by have := g.lt; omega) (bits_large g.dim)

theorem close_window (g : RangeFit d n) :
    ∃ l, Grid d n l ∧ 5*n ≤ 6*((2*l)^d)^2 := by
  have dim := g.dim
  have f : (12*d)^(2*d) ≤ n/2^(2*d) := by
    rw [Nat.le_div_iff_mul_le (by positivity),←mul_pow,show 12*d*2=24*d by ring]
    exact g.lo
  obtain ⟨l,side,lo,hi⟩ := bracket (by omega : 0<2*d) f
  rw [Nat.le_div_iff_mul_le (by positivity),←mul_pow,mul_comm l] at lo
  rw [Nat.div_lt_iff_lt_mul (by positivity),←mul_pow,mul_comm (l+1)] at hi
  have q : 5*(2*(l+1))^(2*d) ≤ 6*(2*l)^(2*d) := by
    have p : 2*l ≤ 2*(l+1) := by omega
    have loss : 6*(2*d)*(2*(l+1)-2*l) ≤ 2*(l+1) := by
      rw [show 2*(l+1)-2*l=2 by omega]
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0<2*(l+1) by omega)
    linarith only [bin_upper p (2*d),Nat.mul_le_mul_right ((2*(l+1))^(2*d)) loss]
  have key := (Nat.mul_le_mul_left 5 hi.le).trans q
  rw [mul_comm 2 d,pow_mul] at lo key
  exact ⟨l,⟨g,by omega,lo,by omega⟩,key⟩

theorem size (g : Grid d n l) (cap : d ≤ 45) : n ≤ 2^2500 :=
  g.hi.le.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.pow_le_pow_left (show d+1 ≤ 50 by omega) 2).trans (by decide)))

theorem margins (g : Grid d n l) (cap : d ≤ 45) (top : n ≤ 2*M) :
    ∃ R, Slim M (2*l^d) R 1024 2500 ∧ (2*l^d)*R ≤ M*512 := by
  have hd := g.dim
  have c : 2*l^d ≤ (2*l)^d := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : d≠0) 2)
  have cut : (2*l^d)^2 ≤ 2^2500 :=
    (Nat.pow_le_pow_left c 2).trans (g.high.trans (size g cap))
  apply fixed_margins ((Nat.pow_le_pow_left g.lt 9).trans g.ninth)
  · have a : 8*(16*(20*(2500+1))) ≤ (2^d)^2 := by
      exact le_trans (by decide : 8*(16*(20*(2500+1))) ≤ (2^27)^2)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hd) 2)
    have f := Nat.mul_le_mul_left ((2*l^d)^2) a
    have e := congrArg (fun x : ℕ => x^2) g.tie
    linarith only [f,e,g.high,top]
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  exact cut

def quantum (d l : ℕ) := 4*l*(2*d+1)

def grain (d l : ℕ) :=
  let step := quantum d l
  (103*2^d / step+1)*step

def bucket (d l : ℕ) := 6*grain d l

theorem quantum_small (g : Grid d n l) (cap : d ≤ 45) :
    quantum d l ≤ 2^d := by
  have large := Nat.pow_le_pow_right (by decide : 0<2) g.dim
  have s : 8*(4*(2*d+1)^2) ≤ 2^d := by
    refine le_trans ?_ large
    exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (show 2*d+1≤97 by omega) 2))).trans (by decide)
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  unfold quantum
  calc
    (4*l*(2*d+1))^2 = (2*l)^2*(4*(2*d+1)^2) := by ring
    _ ≤ 8*2^d*(4*(2*d+1)^2) := Nat.mul_le_mul_right _ g.right
    _ = 2^d*(8*(4*(2*d+1)^2)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ s).trans_eq (pow_two _).symm

theorem floor (g : Grid d n l) : 103*2^d < grain d l := by
  have := g.side
  have := g.dim
  unfold grain
  dsimp only
  rw [Nat.mul_comm _ (quantum d l)]
  exact Nat.lt_mul_div_succ _ (show 0<quantum d l by unfold quantum; exact Nat.mul_pos (by omega) (by omega))

theorem ceiling (g : Grid d n l) (cap : d ≤ 45) : grain d l ≤ 104*2^d := by
  have lo := Nat.div_mul_le_self (103*2^d) (quantum d l)
  have hi := quantum_small g cap
  unfold grain
  dsimp only
  rw [Nat.succ_mul]
  omega

theorem radial (g : Grid d n l) (cap : d ≤ 45) :
    2*d*l^2 ≤ 103*2^d := by
  have h : ((2*l)^2)^d ≤ 2*(4*2^d)^d := by
    rw [←pow_mul,mul_comm 2 d,pow_mul]
    refine g.high.trans (g.hi.le.trans_eq ?_)
    rw [show (d+1)^2=1+(2+d)*d by ring,pow_add,pow_one,pow_mul,pow_add,show 2^2=(4:ℕ) by decide]
  have strong : 2*16^d ≤ 17^d := by
    obtain ⟨j,rfl⟩ : ∃ j,d=27+j := ⟨d-27,by have := g.dim;omega⟩
    rw [pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have z : 4*(2*l)^2 ≤ 17*2^d := by
    apply (Nat.pow_le_pow_iff_left (by have := g.dim;omega : d≠0)).mp
    rw [mul_pow 4]
    refine (Nat.mul_le_mul_left (4^d) h).trans ?_
    rw [mul_left_comm,←mul_pow,←mul_assoc,show 4*4=(16:ℕ) by decide]
    rw [mul_pow 16,←mul_assoc,mul_pow 17]
    exact Nat.mul_le_mul_right _ strong
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
  calc
    8*(2*d*l^2) = d*(4*(2*l)^2) := by ring
    _ ≤ 45*(17*2^d) := Nat.mul_le_mul cap z
    _ ≤ _ := by omega

theorem precision (g : Grid d n l) (cap : d ≤ 45) :
    2*(2*d+1) ∣ bucket d l ∧ 4*l ∣ bucket d l ∧
    2*d*l^2 < grain d l ∧ grain d l ∣ bucket d l := by
  have a : quantum d l ∣ grain d l := dvd_mul_left _ _
  have b : grain d l ∣ bucket d l := dvd_mul_left _ _
  refine ⟨dvd_trans ?_ (dvd_trans a b),dvd_trans (dvd_mul_right _ _) (dvd_trans a b),
    lt_of_le_of_lt (radial g cap) (floor g), b⟩
  exact ⟨2*l,by unfold quantum;ring⟩

variable {k w G V : ℕ}

theorem coverage {L : ℕ} (price : k*R ≤ M*w) (mn : M ≤ n) (up : 5*n≤6*G^2)
    (tie : k*V=2*G) (a : 6*V*w < 5*L) (p : 0 < G) : 2*R < L*G := by
  apply Nat.lt_of_mul_lt_mul_left (a:=5*G)
  calc
    (5*G)*(2*R) = V*(5*(k*R)) := by
      rw [show V*(5*(k*R)) = (k*V)*(5*R) by ring,tie]
      ring
    _ ≤ V*((6*G^2)*w) := by
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_left 5 price).trans (by
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 5 mn).trans up))
    _ = G*((6*V*w)*G) := by ring
    _ < G*((5*L)*G) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right a p) p
    _ = (5*G)*(L*G) := by ring

theorem tour_size (g : Grid d n l) (mn : M ≤ n)
    (up : 5*n ≤ 6*((2*l)^d)^2)
    (hit : (2*l^d)*R ≤ M*512) : 2*R < bucket d l*(2*l)^d := by
  have dl := g.side
  have := g.dim
  have vl : 0<l := by omega
  have margin : 6*2^d*512 < 5*bucket d l := by
    unfold bucket
    have := floor g
    omega
  exact coverage hit mn up g.tie margin (by positivity)

def baseTax (d : ℕ) := 5*2^201*2^d

def budget (_d : ℕ) := 13*2^213

theorem area (g : Grid d n l) (cap : d ≤ 45) :
    bucket d l*grain d l*2^d ≤ 6*(104*2^45)*(104*2^45)*2^45 := by
  have v := Nat.pow_le_pow_right (by decide : 0<2) cap
  have h := (ceiling g cap).trans (Nat.mul_le_mul_left 104 v)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 h) h) v

theorem invoices (g : Grid d n l) (cap : d ≤ 45) :
    16*(4*2097152)*(2500+1)*
      (bucket d l*grain d l*(2*(2*d+1))^2*(4*l)^d) ≤ baseTax d*(2*l^d) := by
  have b : (4*l)^d=2^d*(2*l)^d := by rw [←mul_pow,show 2*(2*l)=4*l by ring]
  rw [b,mul_pow 2 l]
  unfold baseTax
  have h : 16*(4*2097152)*(2500+1)*
      ((bucket d l*grain d l*2^d)*(2*(2*d+1))^2) ≤ 2*(5*2^201) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (area g cap)
      (Nat.pow_le_pow_left (show 2*(2*d+1)≤182 by omega) 2))).trans (by decide)
  calc
    _ = (16*(4*2097152)*(2500+1)*((bucket d l*grain d l*2^d)*(2*(2*d+1))^2))*(2^d*l^d) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ring)

theorem base_pos (g : Grid d n l) : 0 < baseTax d := by
  unfold baseTax
  have : 0 < bits d := by have := g.lt; omega
  positivity

theorem width_small {q : ℕ} (a : 128 ≤ k) (b : 128 ≤ q) :
    53*((k+1)*(q+1)+3) ≤ 55*(k*q) := by
  linarith only [Nat.mul_le_mul_right q a, Nat.mul_le_mul_left k b, a]

theorem width (g : Grid d n l) :
    (2*l^d+1)*(baseTax d*(2*2500)+1)+3 ≤ (2*l)^d * budget d := by
  have ct := g.cuts
  have lt := g.lt
  have p := Nat.le_mul_of_pos_left (2*2500) (base_pos g)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 53)
  apply (width_small (by omega : 128≤2*l^d)
    (by omega : 128≤baseTax d*(2*2500))).trans
  rw [mul_pow 2 l]
  unfold budget baseTax
  calc
    _ = (55*2*(5*2^201)*(2*2500))*(l^d*2^d) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (by decide :
        55*2*(5*2^201)*(2*2500) ≤ 53*(13*2^213))).trans_eq (by ring)

def newDivisor (d l : ℕ) := (2*l)^d / budget d

theorem slim_low (g : Grid d n l) : 36*budget d≤(2*l)^d := by
  have h := g.minimum
  unfold budget
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  have v := h.trans g.low
  linarith only [v,show 2*(36*(13*2^213))^2 ≤ (2:ℕ)^504 by decide]

theorem newRate_pos (_g : Grid d n l) : 0 < budget d := by
  unfold budget
  positivity

theorem newStart (g : Grid d n l) : 36 ≤ newDivisor d l :=
  (Nat.le_div_iff_mul_le (newRate_pos g)).mpr (slim_low g)

theorem newEnd_count (g : Grid d n l) (cap : d ≤ 45) : 32*newDivisor d l ≤ 2*l^d := by
  have e : newDivisor d l*budget d ≤ (2*l)^d := Nat.div_mul_le_self _ _
  have small : 32*2^d ≤ budget d := by
    unfold budget
    exact (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide : 0 < 2) cap)).trans (by decide)
  apply Nat.le_of_mul_le_mul_right _ (newRate_pos g)
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left 32 e).trans ?_
  have h : (2*l)^d ≤ 2*l^d*2^d := by have := g.tie; omega
  refine (Nat.mul_le_mul_left 32 h).trans ?_
  rw [←Nat.mul_assoc, Nat.mul_comm 32, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ small

theorem newUsable (g : Grid d n l) :
    newDivisor d l*((2*l^d+1)*(baseTax d*(2*2500)+1)+3) ≤ n := by
  refine (Nat.mul_le_mul_left _ (width g)).trans (le_trans ?_ g.high)
  rw [←mul_assoc,mul_right_comm,sq]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem newStage (g : Grid d n l) (cap : d ≤ 45)
    (s : ∀ M, n≤2*M → M ≤ n → 2*l^d+1 ∣ M → Supply M (2*l^d) (baseTax d)) :
    Upper n ((5/2)/newDivisor d l) := by
  have ct := g.cuts
  have big := g.lt
  have wide : 2*(2*l^d+1)^2 ≤ n := by
    have room := g.room
    have ord : 4≤2*l^d := by omega
    generalize 2*l^d = k at room ord ⊢
    nlinarith [Nat.zero_le (k^2*bits d)]
  refine close_assemble (by omega) wide (base_pos g) (newStart g) (newEnd_count g cap) (newUsable g) ?_ s
  rw [mul_comm 2 (2500:ℕ),pow_mul]
  exact Nat.pow_le_pow_left (size g cap) 2

theorem newScale (g : Grid d n l) : 36*(2*l)^d ≤ budget d*(37*newDivisor d l) := by
  have p := (newStart g)
  have h : (2*l)^d < budget d*(newDivisor d l+1) := Nat.lt_mul_div_succ _ (newRate_pos g)
  refine (Nat.mul_le_mul_left 36 h.le).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def reducedDyadic (d n : ℕ) : ℝ := 4*(budget d:ℝ) / Real.sqrt n

theorem newRate_upper (g : Grid d n l) : ((5:ℝ)/2)/(newDivisor d l) ≤ reducedDyadic d n := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by have := g.huge;omega)
  have pp : 0<(newDivisor d l:ℝ) := by exact_mod_cast (show 0 < newDivisor d l by have := (newStart g);omega)
  have a : (n:ℝ) ≤ 2*((↑((2*l)^d):ℝ)^2) := by exact_mod_cast g.low
  have b : Real.sqrt n ≤ 3*(↑((2*l)^d):ℝ)/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have c : 36*(↑((2*l)^d):ℝ) ≤ budget d * (37*(newDivisor d l:ℝ)) := by exact_mod_cast (newScale g)
  unfold reducedDyadic
  rw [div_le_div_iff₀ pp (Real.sqrt_pos.mpr pos)]
  linarith only [b,c,Nat.cast_nonneg (α:=ℝ) ((2*l)^d)]

theorem newSupply (g : Grid d n l) (cap : d ≤ 45)
    (up : 5*n ≤ 6*((2*l)^d)^2) (top : n≤2*M)
    (bound : M ≤ n) (div : 2*l^d+1 ∣ M) : Supply M (2*l^d) (baseTax d) := by
  obtain ⟨R,m,hit⟩ := margins g cap top
  have hi := bound.trans (size g cap)
  have big := g.dim
  have := g.side
  obtain ⟨p,q,z,u⟩ := precision g cap
  obtain ⟨C,c,f,size,good⟩ := narrow_coloring (by omega : 0 < l) (le_refl (l^d)) (tour_size g bound up hit) p q z u
  exact (m.abundant hi).choose (by have := m.cuts;omega) div hi f good
    ((Nat.mul_le_mul_left _ size).trans (invoices g cap))

theorem regionalUpper (g : RangeFit d n) (cap : d ≤ 45) : Upper n (reducedDyadic d n) := by
  obtain ⟨l,h,up⟩ := close_window g
  exact (newStage h cap (fun _ => newSupply h cap up)).increase (newRate_upper h)

theorem reducedUpper (g : Band d n) (cap : d ≤ 45) : Upper n (reducedDyadic d n) :=
  regionalUpper (RangeFit.of_band g) cap

end Flat
end TwoErasures.QuotientGrid

#print axioms TwoErasures.QuotientGrid.Flat.reducedUpper
