import LowerBounds.J16Bridge
import LowerBounds.FastJ16Sound

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J T5901 PS J16 J15

set_option maxHeartbeats 3200000
def limit (q : Q) : Q := (q.1, max q.2.1 (-1000), min q.2.2 1000)

theorem forget {L : List TRow} {q : Q} (h : IsPieceV 7 (limit q) L) : IsPieceV 7 q L := by
  refine ⟨h.1, fun he => ?_⟩
  have hh := h.2 he
  simp only [limit] at hh
  omega

theorem shrink (hK : K16.TheoremK16) {L : List TRow} {q : Q}
    (h : IsPieceV 7 q L) (hw : wtK 7 L ≤ 96) : IsPieceV 7 (limit q) L := by
  refine ⟨h.1, fun he => ?_⟩
  change q.1.1 = 0 at he
  have hh := h.2 he
  have hL := h.1
  unfold IsPieceW at hL
  rw [ite_eq_left he] at hL
  obtain ⟨hl, ht, _⟩ := hL
  rw [ring_wt ht] at hw
  have hc := hK 0 (by norm_num) L hl (fun x hx => by rw [ht x hx]; omega)
    (PS.linksT_zero ht) (by omega)
  have he' : ∀ H ≤ 96, capF D16tab 0 H ≤ 200 := by decide +kernel
  have hm := he' (holesT 7 L) hw
  simp only [limit, ring_val ht] at hh ⊢
  omega

theorem compressed (hK : K16.TheoremK16) {qs : List Q} {Ls : List (List TRow)}
    (h : List.Forall₂ (IsPieceV 7) qs Ls) (hw : (Ls.map (wtK 7)).sum ≤ 96) :
    List.Forall₂ (IsPieceV 7) (qs.map limit) Ls := by
  induction h
  · exact .nil
  rename_i a b l m h t ih
  simp only [List.map_cons, List.sum_cons] at hw
  exact .cons (shrink hK h (by omega)) (ih (by omega))

theorem relax (hK : K16.TheoremK16) {qs : List Q} {V : ℤ} {W B : ℕ} (hw : W ≤ 96)
    (h : JV 7 (qs.map limit) V W B) : JV 7 qs V W B := by
  intro Ls hL hS hW
  exact h Ls (compressed hK hL (by omega)) hS hW

theorem limits (hK : K16.TheoremK16) {qs : List Q} {PRl : List ℕ} {W sm : ℕ}
    (hw : W ≤ 96) (hm : sm ≤ 10)
    (hr : ∀ q ∈ qs, RingOK 7 (fun x => PRl.getD x 0) W q) :
    CapsOKV 7 (capF D16tab) (fun x => PRl.getD x 0) W sm (qs.map limit) := by
  constructor
  · intro t ht L hl hx hs hd
    exact hK t (by omega) L hl hx hs (by omega)
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  intro hz L hL hd
  exact hr p hp hz L (forget hL) hd

theorem small : ∀ row ∈ D16tab, ∀ v ∈ row, v ≤ 200 := by decide +kernel

abbrev levels (qs : List Q) : ℕ := KS.maxLeN (kdF (qs.map Prod.fst)) qs.length

abbrev Safe (PRl : List ℕ) (qs : List Q) (R : Rules)
    (V W bm fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) : Prop :=
  qs ≠ [] ∧ qs.length ≤ 10 ∧ V ≤ 500 ∧ W ≤ 96 ∧ bm < 16 ∧ fuel < 2 ^ 31 ∧
  (∀ v ∈ PRl, v ≤ 200) ∧
  (∀ q ∈ qs, q.1.1 < 16 ∧ q.1.2.1 < 256 ∧ q.1.2.2 < 256) ∧
  levels qs ≤ 10 ∧ (∀ q ∈ qs, q.1.1 ≤ levels qs + 1) ∧
  (∀ i < qs.length, vloF R i = (qs.getD i dq).2.1 ∧ vhiF R i = (qs.getD i dq).2.2) ∧
  0 < R.pa ∧ R.pa ≤ R.pb ∧ 2 * R.ph ≤ 6 * (R.pb - R.pa) + 5 * R.pa ∧
  (R.pa ≤ 100 ∧ R.pb ≤ 100 ∧ R.ph ≤ 100) ∧ R.rp < 256 ∧ R.oi < 256 ∧
  (R.oi + 1 < qs.length → (qs.getD R.oi dq).1.1 ≠ 0) ∧
  (R.oi + 1 < qs.length → qs.getD R.oi dq = qs.getD (R.oi + 1) dq) ∧
  (R.clip = true → ∀ q ∈ qs, q.1.1 = 0 → 0 ≤ q.2.1) ∧
  (∀ i < qs.length, -2 ^ 27 ≤ vloF R i ∧ vloF R i ≤ 2 ^ 27) ∧
  (∀ i < qs.length, -2 ^ 27 ≤ vhiF R i ∧ vhiF R i ≤ 2 ^ 27) ∧
  (∀ g ∈ gs, g.1 < 16 ∧ g.2.1 < 256 ∧ 0 < g.2.2 ∧ g.2.2 < 65536) ∧ gs.length < 100

abbrev staged (specs : List (ℕ × ℕ × ℕ)) (R : Rules) : List Q :=
  (specs.zip R.vcl).map limit

def FastEv (PRl : List ℕ) (specs : List (ℕ × ℕ × ℕ)) (R : Rules) (V W bm : ℕ) : Prop :=
  ∃ (opt : Rules) (fuel : ℕ) (gs : List (ℕ × ℕ × ℕ)) (js : Bool),
    Safe PRl (staged specs R) opt V W bm fuel gs ∧
    Cov (gprod gs)
      (FastJ16.jSearch D16tab PRl ((staged specs R).map Prod.fst) opt V W bm fuel gs js)

theorem run {PRl : List ℕ} {specs : List (ℕ × ℕ × ℕ)} {R : Rules} {V W bm : ℕ}
    (hK : K16.TheoremK16)
    (hr : ∀ q ∈ specs.zip R.vcl, RingOK 7 (fun x => PRl.getD x 0) W q)
    (h : FastEv PRl specs R V W bm) : JV 7 (specs.zip R.vcl) (V : ℤ) W bm := by
  obtain ⟨opt, fuel, gs, js, hguard, hcov⟩ := h
  obtain ⟨hne,hnp,hV,hW,hbm,hfuel,hpr,hspecs,hS,hsm_le,hR,hpa,hab,hXL,
    habh,hrp_lt,hoi_lt,hoi_ne,hoi_eq,hclip,hvlo,hvhi,hgs,hgs_len⟩ := hguard
  apply relax hK hW
  exact FastJ16Sound.jv_of_fastJ16 (js:=js) hne hnp hV (by omega) hbm hfuel
    small hpr hspecs (Nat.le_trans hS (by decide)) rfl hsm_le
    (limits hK hW hS hr) hR hpa hab hXL habh hrp_lt hoi_lt hoi_ne hoi_eq
    hclip hvlo hvhi hgs hgs_len hcov

end SuperpermLowerBounds.Seven.Mixed
