import Seven.Clasp

namespace SuperpermLowerBounds.Seven.Clasp
open PS J15 J16 T5901 Balance
open KS (Good)
open Ridge (Upper Record)
open Pocket (tasks rules openSpec cap allowance firstLiability)
set_option maxHeartbeats 185000
variable {S : List TRow} {Post : List (List TRow)}

def Trail (R : Rules) : Nat → Nat → Nat → Nat → Int → Int → List TRow → Prop
  | _,_,_,_,_,_,[] => True
  | _,_,_,_,_,_,(_,[])::_ => True
  | i,t,r,d,pm,pM,(e,_::xs)::rest =>
      i = 0 → e ≤ 1 →
        reverseCut e t r d pm pM = true ∧
        Trail R i (t+e) (r+1) (d+(5-xs.length))
          (min pm (potF R.pa R.pb R.ph e t r d))
          (max pM (potF R.pa R.pb R.ph e t r d)) rest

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

theorem chain (upper : Upper cap) (hS : IsPieceW 7 openSpec.1 S) (hw : wtK 7 S ≤ 84)
    (liability : 50 - valK 7 S ≤ allowance (84 - wtK 7 S)) (good : Good 7 17 25 66 S) (record : Record S)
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
  · have hc := cut (P:=cap) (nx:=allowance) (x:=(e,v::row)) upper hS hw liability good record hs hu hpi
    unfold reverseCut
    exact hc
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

theorem ready (upper : Upper cap) : Ready tasks rules 50 84 1 := by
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
  have pos : Record L := fun _ _ _ e h => M.rec_lt (by decide) e h
  have h := chain (Post:=later) upper M.hS.1.1 w avail g pos tail [(e,v::row)] 0 0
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

end SuperpermLowerBounds.Seven.Clasp
