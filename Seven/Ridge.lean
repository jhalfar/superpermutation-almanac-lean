import Seven.PocketProof
import Seven.RidgeDef

/- A later maximum in the reversal test leaves a nonempty suffix.
   Its gain is strictly positive by minimality of the first open piece.
   At price (17,25,66), potential = 17 gain - 8 weight + paid seams. -/
namespace SuperpermLowerBounds.Seven.Ridge
open PS J15 J16
open KS (Good phiAt)
open Pocket (openSpec tasks zeroTable)

set_option maxHeartbeats 1400000
abbrev raw (u : List TRow) := potF 17 25 66 0 (linksT u) u.length (holesT 7 u)
abbrev total (S : List TRow) := phiAt 7 17 25 66 S []
abbrev point (u w : List TRow) := phiAt 7 17 25 66 u w

variable {S u w A B Y : List TRow} {x z : TRow}

theorem raw_eq (v : List TRow) :
    raw v = 17 * valK 7 v - 8 * (wtK 7 v : ℤ) + (linksT v : ℤ) := by
  unfold raw potF valK vOf wtK
  norm_num
  ring

theorem end_eq (hne : S ≠ []) : total S = raw S := by
  rw [total,KS.phiAt_end _ _ _ hne,KS.potN_eq]
  simp [raw,potF]

theorem point_eq (hu : u ≠ []) (hx : x.1 ≤ 1) :
    point u (x::w) = raw u - 66 * (x.1 : ℤ) := by
  rw [point,phiAt_snoc _ _ _ hu x hx]
  simp [raw,potF]

theorem tag_eq (hx : x.1 ≤ 1) : lk x = x.1 := by
  unfold lk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h|h <;> simp [h]

theorem later_potential (hs : S = A ++ z :: B) (ha : A ≠ []) (hz : z.1 ≤ 1) :
    17 * (valK 7 S - valK 7 A) - 8 * ((wtK 7 S - wtK 7 A : ℕ) : ℤ) ≤
      total S - point A (z::B) := by
  have hw := wtK_append (k:=7) A z B ha
  have ht := PS.linksT_append A z B ha
  rw [← hs] at hw ht
  rw [end_eq (by rw [hs];simp),point_eq ha hz,raw_eq,raw_eq]
  omega

variable {P : ℕ → ℕ → ℕ} {nx : ℕ → ℤ}
abbrev Upper (P : ℕ → ℕ → ℕ) := ∀ t, t ≤ 8 → SeqCapLt 7 t (P t) (84+1-6*t)

theorem covered (upper : Upper P) (hS : IsPieceW 7 openSpec.1 S)
    (hs : S = u ++ x :: w) (hu : u ≠ []) (hy : Y ≠ []) (hcut : x::w = Y ++ z::B)
    (hw : wtK 7 Y ≤ 84) :
    valK 7 Y ≤ pval P zeroTable 6 (7-linksT u-lk x+1,0,0) (wtK 7 Y) := by
  rw [hs] at hS
  have h := piece_suffix hS (by decide) hu
  have ht : linksT u + lk x + 1 ≤ 8 := h.2.1
  have hX : IsPieceW 7 (7-linksT u-lk x+1,0,0) (x::w) := by
    rw [show 7-linksT u-lk x+1 = 8-linksT u-lk x by omega]
    exact h.1
  rw [hcut] at hX
  have hp := piece_prefix hX (by simp) hy
  let q : Q := ((7-linksT u-lk x+1,0,0),(-1000,1000))
  exact piece_leV (W:=84) (sm:=8) (PR:=zeroTable) upper q Y
    ⟨hp, by simp [q]⟩ (by simp [RingOK,q]) (by simp [q];omega) hw

theorem later (upper : Upper P) (hS : IsPieceW 7 openSpec.1 S)
    (hw : wtK 7 S ≤ 84) (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (hs : S = u ++ x :: w) (hu : u ≠ []) (hy : Y ≠ []) (hcut : x::w = Y ++ z::B)
    (hA : A = u ++ Y) (hz : z.1 ≤ 1)
    (gain : valK 7 A < valK 7 S) :
    floorAfter P nx (7-linksT u-lk x) (84-wtK 7 u-6*lk x)
      (50-valK 7 u+5*(lk x : ℤ)) ≤ total S - point A (z::B) := by
  have hs' : S = A ++ z::B := by rw [hs,hcut,hA,List.append_assoc]
  have ha : A ≠ [] := by simp [hA,hu]
  have wav := wtK_append (k:=7) A z B ha
  rw [← hs'] at wav
  have aw : wtK 7 A = wtK 7 u + 6*lk x + wtK 7 Y ∧
      valK 7 A = valK 7 u + valK 7 Y - 5*(lk x : ℤ) := by
    obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil hy
    have e : y = x := by simpa using (congrArg List.head? hcut).symm
    subst y
    rw [hA, wtK_append _ _ _ hu, valK_append _ _ _ hu]
    norm_num
  obtain ⟨wa,va⟩ := aw
  let j := wtK 7 S - wtK 7 A
  let v := 84 - wtK 7 u - 6*lk x
  let t := 7 - linksT u - lk x
  have hj : j ≤ v := by unfold j v; omega
  have hyw : wtK 7 Y ≤ v-j := by unfold j v; omega
  have hcy := covered (P:=P) upper hS hs hu hy hcut (by omega)
  have hc : valK 7 Y + nx (84 - wtK 7 S) ≤ supply P nx t (v-j) := by
    have eq : 84-wtK 7 S = v-j-wtK 7 Y := by unfold v j; omega
    rw [eq]
    exact le_trans (add_le_add_left hcy _)
      (le_maxLe (fun i => pval P zeroTable 6 (t+1,0,0) i + nx (v-j-i)) _ _ hyw)
  have bound : max (1:ℤ) (50 - valK 7 u + 5*(lk x:ℤ) - supply P nx t (v-j)) ≤
      valK 7 S - valK 7 A := by omega
  apply le_trans _ (later_potential hs' ha hz)
  refine le_trans (minUp_le
    (fun q => 17 * max 1 (50-valK 7 u+5*(lk x:ℤ)-supply P nx t (v-q))-8*(q:ℤ)) hj) ?_
  unfold j at *
  omega

theorem earlier (hw : wtK 7 S ≤ 84) (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (hs : S = u ++ x :: w) (hu : u ≠ []) :
    cn1F nx 17 25 (50 - valK 7 u + 5*(lk x : ℤ)) (84 - wtK 7 u - 6*lk x) -
      132*(lk x : ℤ) ≤ total S - raw u := by
  have hwS := wtK_append (k:=7) u x w hu
  have htS := PS.linksT_append u x w hu
  rw [← hs] at hwS htS
  change linksT S = linksT u + lk x + linksT (x::w) at htS
  have enough : wtK 7 (x::w) ≤ 84-wtK 7 u-6*lk x := by omega
  unfold cn1F
  refine le_trans (sub_le_sub (minUp_le
    (fun j => cF nx 17 25 (50 - valK 7 u + 5*(lk x : ℤ)) (84 - wtK 7 u - 6*lk x) j)
    enough) (le_refl _)) ?_
  unfold cF
  rw [show 84-wtK 7 u-6*lk x-wtK 7 (x::w) = 84-wtK 7 S by omega,
      end_eq (by rw [hs];simp), raw_eq,raw_eq]
  norm_num
  omega

variable {pm pM : ℤ}

theorem extreme (good : Good 7 17 25 66 S) (hs : S = u ++ x :: w)
    (hpi : PotI 7 17 25 66 u pm pM) :
    ∃ A B, S = A ++ B ∧
      total S ≤ min pm (point u (x::w)) + point A B := by
  by_cases h : pm ≤ point u (x::w)
  · rw [min_eq_left h]
    obtain ⟨a,b,eu,hb,hp⟩ := hpi.2.1
    obtain ⟨A,B,e,hg⟩ := good a (b ++ x::w) (by rw [hs,eu,List.append_assoc])
    rw [KS.phiAt_append _ _ _ a hb,hp] at hg
    exact ⟨A,B,e,hg⟩
  rw [min_eq_right (le_of_not_ge h)]
  exact good u (x::w) hs

theorem upper_prefix (hpi : PotI 7 17 25 66 u pm pM) (ha : u = A ++ Y)
    (hb : B = Y ++ x::w) : point A B ≤ max pM (point u (x::w)) := by
  by_cases h : Y = []
  · subst Y
    simp only [List.append_nil,List.nil_append] at ha hb
    rw [hb,ha]
    exact le_max_right _ _
  rw [point,hb,KS.phiAt_append _ _ _ A h]
  exact le_trans (hpi.1 A Y ha h).2 (le_max_left _ _)

def Record (S : List TRow) : Prop :=
  ∀ (A : List TRow) z B, S = A ++ z :: B → A ≠ [] → valK 7 A < valK 7 S

theorem improve (upper : Upper P) (hS : IsPieceW 7 openSpec.1 S)
    (hw : wtK 7 S ≤ 84) (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (good : Good 7 17 25 66 S) (record : Record S)
    (hs : S = u ++ x :: w) (hu : u ≠ []) (hpi : PotI 7 17 25 66 u pm pM) :
    let low := min pm (raw u - 66*(x.1 : ℤ))
    let high := max pM (raw u - 66*(x.1 : ℤ))
    let w' := 84-wtK 7 u-6*x.1
    let need := 50-valK 7 u+5*(x.1:ℤ)
    0 ≤ low ∨ cn1F nx 17 25 need w' - 132*(x.1:ℤ) ≤ high + low - raw u ∨
      floorAfter P nx (7-linksT u-x.1) w' need ≤ low := by
  have hx := IsPieceW.le_one hS x (by rw [hs];simp)
  have he := tag_eq hx
  obtain ⟨A,B,es,hg⟩ := extreme good hs hpi
  rw [point_eq hu hx] at hg
  dsimp only
  rcases cut_cases (u:=u) (X:=x::w) (A1:=A) (B1:=B) (by rw [← hs];exact es) with
    ⟨Y,ha,hb⟩ | ⟨Y,hy,ha,hc⟩
  · right; left
    have hupp := upper_prefix hpi ha hb
    rw [point_eq hu hx] at hupp
    have hlo := earlier hw liability hs hu
    rw [he] at hlo
    omega
  cases B with
  | nil =>
    left
    rw [List.append_nil] at es
    rw [← es] at hg
    change total S ≤ _ + total S at hg
    omega
  | cons z B =>
    right;right
    have hz := IsPieceW.le_one hS z (by rw [es];simp)
    have h := later upper hS hw liability hs hu hy hc ha hz
      (record A z B es (by simp [ha,hu]))
    rw [he] at h
    omega

theorem cut (upper : Upper P) (hS : IsPieceW 7 openSpec.1 S)
    (hw : wtK 7 S ≤ 84) (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (good : Good 7 17 25 66 S) (record : Record S)
    (hs : S = u ++ x :: w) (hu : u ≠ []) (hpi : PotI 7 17 25 66 u pm pM) :
    strong P nx x.1 (linksT u) (84 - wtK 7 u) (50-valK 7 u) (raw u) pm pM = true := by
  have old := Pocket.cut P nx upper hS hw liability good hs hu hpi
  have extra := improve upper hS hw liability good record hs hu hpi
  have hx := IsPieceW.le_one hS x (by rw [hs];simp)
  change prevOk _ _ _ _ _ _ _ (raw u) _ _ _ _ _ = true at old
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with e | e <;>
    simp only [strong,prevOk,e,ite_true,one_ne_zero,ite_false,
      Bool.or_eq_true,decide_eq_true_eq,max_le_iff,Nat.cast_zero,Nat.cast_one,
      Nat.sub_zero,mul_zero,mul_one,
      sub_zero,add_zero,show ((6-1:ℕ):ℤ) = 5 by decide] at old extra ⊢ <;>
    tauto

end SuperpermLowerBounds.Seven.Ridge
