import Seven.Ridge
import Seven.ClaspDef

namespace SuperpermLowerBounds.Seven.Clasp
open PS J15 J16
open KS (Good)
open Pocket (openSpec)
open Ridge (Upper Record raw total point raw_eq end_eq point_eq tag_eq later_potential
  covered extreme upper_prefix)
set_option maxHeartbeats 1700000

variable {P : Nat → Nat → Nat} {nx : Nat → Int}

/-- Keep the same suffix weight in the two tests. The last inequality
    holds for every possible weight of a prefix before a later peak. -/
theorem quote_le (t w j : Nat) (need v : Int) (hw : j ≤ w) (hv : 1 ≤ v)
    (hneed : need ≤ v + nx (w-j)) (hcap : v ≤ boundAt P t j) :
    let pair := rates P nx (index t need) w
    pair.1 ≤ 17*v-8*(j:Int) ∧
    ∀ k : Nat, k ≤ j → pair.2 ≤
      17 * max 1 (v - boundAt P t k) + 8*(k:Int) - 8*(j:Int) := by
  let b := min 55 need.toNat
  let x := demand b (nx (w-j))
  have hb : b < 56 := by unfold b; omega
  have iv : index t need / 56 = t := by unfold index; unfold b at hb; omega
  have im : index t need % 56 = b := by unfold index; unfold b at *; omega
  have hx : 1 ≤ x ∧ x ≤ v ∧ x ≤ 55 := by
    unfold x demand b
    split <;> omega
  have hk := le_trans hx.2.1 hcap
  have dv : (56*t+x.toNat)/56 = t := by omega
  have mv : (56*t+x.toNat)%56 = x.toNat := by omega
  simp only [rates,tariff,iv,im]
  constructor
  · refine le_trans (minUp_le _ hw) ?_
    change (if x ≤ boundAt P t j then 17*x-8*(j:Int) else 1000000000) ≤ _
    rw [if_pos hk]
    omega
  · intro k hkj
    refine le_trans (minUp_le _ hw) ?_
    change (if x ≤ boundAt P t j then floorAt (boundAt P) (56*t+x.toNat) j-8*(j:Int)
      else 1000000000) ≤ _
    rw [if_pos hk]
    refine sub_le_sub ?_ (le_refl _)
    simp only [floorAt,dv,mv]
    refine le_trans (minUp_le _ hkj) ?_
    omega

variable {S u w A B Y : List TRow} {x z : TRow} {pm pM : Int}

theorem cut (upper : Upper P) (hS : IsPieceW 7 openSpec.1 S)
    (hw : wtK 7 S ≤ 84) (liability : 50 - valK 7 S ≤ nx (84 - wtK 7 S))
    (good : Good 7 17 25 66 S) (record : Record S)
    (hs : S = u ++ x :: w) (hu : u ≠ []) (hpi : PotI 7 17 25 66 u pm pM) :
    strong P nx x.1 (linksT u) (84 - wtK 7 u) (50-valK 7 u) (raw u) pm pM = true := by
  have hx := IsPieceW.le_one hS x (by rw [hs];simp)
  have he := tag_eq hx
  obtain ⟨A,B,es,hg⟩ := extreme good hs hpi
  rw [point_eq hu hx] at hg
  have hwS := wtK_append (k:=7) u x w hu
  have hvS := valK_append (k:=7) u x w hu
  have htS := PS.linksT_append u x w hu
  change linksT (u ++ x :: w) = linksT u + lk x + linksT (x::w) at htS
  rw [← hs,he] at hwS hvS htS
  norm_num at hvS
  have pos := record _ _ _ hs hu
  have capX : valK 7 (x::w) ≤ boundAt P (7-linksT u-x.1) (wtK 7 (x::w)) := by
    rw [hs] at hS
    have h := piece_suffix hS (by decide) hu
    have ht : linksT u + lk x + 1 ≤ 8 := h.2.1
    have hp : IsPieceW 7 (7-linksT u-lk x+1,0,0) (x::w) := by
      rw [show 7-linksT u-lk x+1 = 8-linksT u-lk x by omega]
      exact h.1
    let q : Q := ((7-linksT u-lk x+1,0,0),(-1000,1000))
    rw [← he]
    exact piece_leV (W:=84) (sm:=8) (PR:=Pocket.zeroTable) upper q (x::w)
      ⟨hp, by simp [q]⟩ (by simp [RingOK,q]) (by simp [q];omega) (by omega)
  have eq : 84-wtK 7 u-6*x.1-wtK 7 (x::w) = 84-wtK 7 S := by omega
  obtain ⟨early,late⟩ := quote_le (P:=P) (nx:=nx) (7-linksT u-x.1) (84-wtK 7 u-6*x.1)
    (wtK 7 (x::w)) (50-valK 7 u+5*(x.1:Int)) (valK 7 (x::w))
    (by omega) (by omega) (by rw [eq]; omega) capX
  simp only [strong,Bool.or_eq_true,decide_eq_true_eq]
  rcases cut_cases (u:=u) (X:=x::w) (A1:=A) (B1:=B) (by rw [← hs];exact es) with
    ⟨Y,ha,hb⟩ | ⟨Y,hy,ha,hc⟩
  · left; right
    have hupp := upper_prefix hpi ha hb
    rw [point_eq hu hx] at hupp
    have ht : linksT S = linksT u + x.1 + linksT (x::w) := htS
    have hdiff : 17*valK 7 (x::w)-8*(wtK 7 (x::w):Int)-132*(x.1:Int) ≤
        total S - raw u := by
      rw [end_eq (by rw [hs];simp), raw_eq,raw_eq]
      omega
    omega
  cases B with
  | nil =>
    left; left
    rw [List.append_nil] at es
    rw [← es] at hg
    change total S ≤ _ + total S at hg
    omega
  | cons z B =>
    right
    have hz := IsPieceW.le_one hS z (by rw [es];simp)
    have hne : A ≠ [] := by simp [ha,hu]
    have gain := record A z B es hne
    have diff := later_potential es hne hz
    have wav := wtK_append (k:=7) A z B hne
    rw [← es] at wav
    have aw : wtK 7 A = wtK 7 u + 6*x.1 + wtK 7 Y ∧
        valK 7 A = valK 7 u + valK 7 Y - 5*(x.1 : ℤ) := by
      obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil hy
      have e : y = x := by simpa using (congrArg List.head? hc).symm
      subst y
      rw [ha, wtK_append _ _ _ hu, valK_append _ _ _ hu, he]
      norm_num
    have capY := covered upper hS hs hu hy hc (by omega)
    rw [he] at capY
    have cy : valK 7 Y ≤ boundAt P (7-linksT u-x.1) (wtK 7 Y) := capY
    have lower := late (wtK 7 Y) (by omega)
    omega

end SuperpermLowerBounds.Seven.Clasp
