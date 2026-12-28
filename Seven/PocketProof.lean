import Seven.PocketTrail
import FiveJ.Path

namespace SuperpermLowerBounds.Seven.Pocket
open PS J15 J16 T5901 Balance
open KS (Good)
set_option maxHeartbeats 3200000

def Trail (R : Rules) : Nat → Nat → Nat → Nat → Int → Int → List TRow → Prop
  | _,_,_,_,_,_,[] => True
  | _,_,_,_,_,_,(_,[])::_ => True
  | i,t,r,d,pm,pM,(e,_::xs)::rest =>
      i = 0 → e ≤ 1 →
        reverseCut e t r d pm pM = true ∧
        Trail R i (t+e) (r+1) (d+(5-xs.length))
          (min pm (potF R.pa R.pb R.ph e t r d))
          (max pM (potF R.pa R.pb R.ph e t r d)) rest

abbrev openSpec : Q := ((8,0,0),(-1000,1000))
abbrev tasks : List Q := [openSpec, openSpec]
abbrev Upper : Prop := ∀ t, t ≤ 8 → SeqCapLt 7 t (cap t) (84+1-6*t)

variable {S : List TRow} {Post : List (List TRow)}

theorem orderCut {g : ℤ} {w : ℕ} (rank : 7 * 50 - 84 ≤ (2 : ℤ) * (7*g - (w:ℤ))) :
    50-g ≤ (↑(19 + (84-w)/7 : ℕ) : ℤ) := by
  omega

theorem firstLiability (upper : Upper)
    (M : MinAtV 7 tasks 50 84 1 [] [] openSpec S [openSpec] Post)
    (hr : Ranked 7 1 7 2 (S :: Post)) :
    50 - valK 7 S ≤ allowance (84 - wtK 7 S) := by
  have rank := required (p:=1) (u:=7) M hr
  have hs := M.sumV
  have hw := M.sumW
  simp only [tasks, Balance.price, List.map_nil, List.sum_nil, List.length_nil, List.length_cons,
    zero_add, sub_zero, Nat.sub_zero, Nat.cast_ofNat, Nat.cast_one, one_mul] at rank
  have post : List.Forall₂ (IsPieceV 7) [openSpec] Post := M.hPost.imp fun _ _ h => h.1
  have hb := best_boundV (PR:=zeroTable) upper [openSpec] Post post
    (by intro q h; simp at h; subst q; exact ⟨fun h => absurd h (by decide), by decide⟩)
    (84 - wtK 7 S) (by simp at hw; omega) (by omega)
  apply le_min
  · change _ ≤ bestF cap zeroTable 6 ([openSpec].map Prod.fst) (84-wtK 7 S)
    simp at hs
    linarith
  exact orderCut rank

set_option maxHeartbeats 270000 in

theorem cut (P : ℕ → ℕ → ℕ) (nx : ℕ → ℤ) {x : TRow} {u w : List TRow} {pm pM : ℤ}
    (upper : ∀ t, t ≤ 8 → SeqCapLt 7 t (P t) (84+1-6*t)) (hS : IsPieceW 7 openSpec.1 S) (hw : wtK 7 S ≤ 84)
    (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (good : Good 7 17 25 66 S) (hs : S = u ++ x :: w) (hu : u ≠ [])
    (hpi : PotI 7 17 25 66 u pm pM) :
    prevOk (segF P 6 17 25 66) nx 6 17 25 66 x.1
      (potF 17 25 66 0 (linksT u) u.length (holesT 7 u)) pm pM (7 - linksT u)
      (50 - valK 7 u) (84 - wtK 7 u) = true := by
  have hwS := wtK_append (k:=7) u x w hu
  rw [← hs] at hwS
  have hvS := valK_append (k:=7) u x w hu
  rw [← hs] at hvS
  have ht : linksT S + 1 ≤ 8 := by
    unfold IsPieceW at hS
    rw [ite_eq_right (by decide)] at hS
    exact hS.2.2.2
  refine prev_cut (k:=7) (W:=84) (sm:=8) (P:=P) (pa:=17) (pb:=25) (ph:=66)
    (c:=8) (need:=50 - valK 7 u) (om:=84 - wtK 7 u) (by decide) upper
    (by decide) (by decide) (by decide) nx hs hu (IsPieceW.isSeq hS) (IsPieceW.le_one hS) ht
    (by decide) good hpi (by omega) (by omega) ?_
  rw [show 84 - wtK 7 u - (7-1)*lk x - wtK 7 (x::w) = 84 - wtK 7 S by omega]
  push_cast at hvS ⊢
  linarith

theorem afterJump (R : Rules) (Post : List (List TRow))
    (t r d : ℕ) (pm pM : ℤ) :
    Trail R 0 t r d pm pM (flatJ Post) := by
  induction Post
  · trivial
  rename_i a rest ih
  cases a
  · exact ih
  rename_i x xs
  rcases x with ⟨e,z⟩
  cases z
  · trivial
  simp [flatJ,retag,Trail]

theorem chain (upper : Upper) (hS : IsPieceW 7 openSpec.1 S) (hw : wtK 7 S ≤ 84)
    (liability : 50 - valK 7 S ≤ allowance (84 - wtK 7 S)) (good : Good 7 17 25 66 S)
    (rest u : List TRow) (pm pM : ℤ)
    (hs : S = u ++ rest) (hu : u ≠ []) (hpi : PotI 7 17 25 66 u pm pM) :
    Trail rules 0 (linksT u) u.length (holesT 7 u) pm pM (rest ++ flatJ Post) := by
  induction rest generalizing u pm pM
  · exact afterJump _ _ _ _ _ _ _
  rename_i x w ih
  rcases x with ⟨e,Q⟩
  rw [List.cons_append]
  cases Q
  · trivial
  rename_i v row
  intro _ he
  constructor
  · exact cut cap allowance upper hS hw liability good hs hu hpi
  have next := potI_snoc hpi hu (e,v::row) he
  have eq : S = (u ++ [(e,v::row)]) ++ w := by simp [hs]
  have step := ih (u++[(e,v::row)]) _ _ eq (by simp) next
  have paid : linksT (u ++ [(e,v::row)]) = linksT u + e := by
    have h := PS.linksT_append u (e,v::row) [] hu
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;> simpa [linksT] using h
  have tot : holesT 7 (u ++ [(e,v::row)]) = holesT 7 u + (5-row.length) := by
    rw [PS.holesT_append]
    simp [holesT]
  rw [paid,tot,List.length_append,List.length_singleton] at step
  exact step

def Ready (qs : List Q) (R : Rules) (V W bm : ℕ) : Prop :=
  ∀ {q : Q} {qpost : List Q} {e : ℕ} {u : List ℕ} {row : List (List ℕ)}
    {tail : List TRow} {later : List (List TRow)},
    let L : List TRow := (e,u::row) :: tail
    MinAtV 7 qs (V:ℤ) W bm [] [] q L qpost later →
    NF 7 qs R.rp R.pa R.pb R.ph R.oi (L::later) →
    Ranked 7 (Merit.fee qs.length) (Merit.unit qs.length) qs.length (L::later) →
    Trail R 0 0 1 (5-row.length) 0 0 (tail ++ flatJ later)

theorem ready (upper : Upper) : Ready tasks rules 50 84 1 := by
  intro q qpost e v row tail later L M hnf hr
  have split : [openSpec, openSpec] = q::qpost := M.hspec
  obtain ⟨eq,es⟩ := List.cons.inj split
  subst q
  subst qpost
  have g : Good 7 17 25 66 L :=
    good_of_nf (R:=rules) (kd:=fun _ => 8) M hnf rfl (by decide)
  have w : wtK 7 L ≤ 84 := by
    have := M.sumW
    omega
  have avail := firstLiability upper M hr
  have h := chain (Post:=later) upper M.hS.1.1 w avail g tail [(e,v::row)] 0 0
    rfl (by simp) (potI_one _ _ _ _)
  have eq : holesT 7 [(e,v::row)] = 5-row.length := by simp [holesT]
  rw [eq] at h
  exact h

variable {R : Rules} {e i t r d : ℕ} {pm pM : ℤ}
  {v : List ℕ} {row : List (List ℕ)} {rest : List TRow}

theorem permit (h : Trail R i t r d pm pM ((e,v::row)::rest)) (he : e ≤ 1)
    (hi : i < 16) (ht : t < 16) (hr : r < 256) (hd : d < 256)
    (hp : -200200 ≤ pm) (hq : pm ≤ 200200) (hu : -200200 ≤ pM) (hv : pM ≤ 200200) :
    test e (UInt32.ofNat i) (UInt32.ofNat t) (UInt32.ofNat r) (UInt32.ofNat d)
      (Int64.ofInt pm) (Int64.ofInt pM) = true := by
  unfold test
  split
  · rename_i h0
    have eq := congrArg UInt32.toNat (eq_of_beq h0)
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at eq
    change i = 0 at eq
    rw [UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega), UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega),UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega),
      Int64.toInt_ofInt_of_le (by omega) (by omega),
      Int64.toInt_ofInt_of_le (by omega) (by omega)]
    exact (h eq he).1
  rfl

theorem skip (hi : i ≠ 0) : Trail R i t r d pm pM rest := by
  cases rest
  · trivial
  rename_i x _
  rcases x with ⟨e,z⟩
  cases z
  · trivial
  exact fun h => (hi h).elim

theorem advance (h : Trail R i t r d pm pM ((e,v::row)::rest)) (he : e ≤ 1) :
    Trail R i (t+e) (r+1) (d+(5-row.length))
      (min pm (potF R.pa R.pb R.ph e t r d)) (max pM (potF R.pa R.pb R.ph e t r d)) rest := by
  by_cases hi : i = 0
  · exact (h hi he).2
  exact skip hi

end SuperpermLowerBounds.Seven.Pocket
