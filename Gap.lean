import Cert

/-! The rings, the fairness of the prices, and the stretches in the rest. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
/-- the prices of the six blocks of a ring -/
def sixP {α : Type} (PR r : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  ev (ri r) fun R => 
  ev (pr PR (Nat.land (Nat.shiftRight R 720) 1023)) fun a => ev (pr PR (Nat.land (Nat.shiftRight R 730) 1023)) fun b =>
  ev (pr PR (Nat.land (Nat.shiftRight R 740) 1023)) fun c => ev (pr PR (Nat.land (Nat.shiftRight R 750) 1023)) fun d =>
  ev (pr PR (Nat.land (Nat.shiftRight R 760) 1023)) fun e => ev (pr PR (Nat.land (Nat.shiftRight R 770) 1023)) fun g => f a b c d e g

/-- the state after a whole ring that ends with place `j` -/
def rootS (U kap t r j : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add U (rm r)) (nat_lit 281474976710656)) (Nat.add (Nat.mul (Nat.sub (Nat.add 8191 kap) t) (nat_lit 8192)) (rw' r j))

/-- One ring: the prices are fair, and no stretch that starts there is better than `G`; the places not in `ms` are left out. -/
def rootG (PR kap G U P C : Nat) (ms : Nat) (r : Nat) : Bool :=
  sixP PR r fun a b c d e f => ev (Nat.add a (Nat.add b (Nat.add c (Nat.add d (Nat.add e f))))) fun t =>
    and (and (Nat.ble t (Nat.add kap a)) (and (Nat.ble t (Nat.add kap b)) (and (Nat.ble t (Nat.add kap c))
      (and (Nat.ble t (Nat.add kap d)) (and (Nat.ble t (Nat.add kap e)) (Nat.ble t (Nat.add kap f)))))))
    (or (Nat.ble t kap) (or (Nat.beq (Nat.land U (rm r)) 0 |>.not)
      (all (fun j => or (Nat.testBit ms j).not (node (xK trF PR P 0) (xC trF PR C) (xM trF) fN 1000 (rootS U kap t r j) true)) 6)))

def gapC (PR kap G U lo n : Nat) : Bool :=
  ev (cP kap 0) fun P => ev (cC kap G) fun C => all (fun i => rootG PR kap G U P C 63 (Nat.add lo i)) n
/-- one place of one ring, one part of the search from there -/
def gapP (PR kap G U r j : Nat) (path : List Nat) (m : Nat) : Bool :=
  ev (cP kap 0) fun P => ev (cC kap G) fun C => sixP PR r fun a b c d e f =>
    nodeP (xK trF PR P 0) (xC trF PR C) (xM trF) fN path m 1000 (rootS U kap (Nat.add a (Nat.add b (Nat.add c (Nat.add d (Nat.add e f))))) r j)
/-- a ring some of whose places are done elsewhere -/
def gapR (PR kap G U r ms : Nat) : Bool :=
  ev (cP kap 0) fun P => ev (cC kap G) fun C => rootG PR kap G U P C ms r

def rP (PR r : Nat) : Nat := pr PR (rb r 0) + (pr PR (rb r 1) + (pr PR (rb r 2) + (pr PR (rb r 3) + (pr PR (rb r 4) + pr PR (rb r 5)))))
def rS (U kap t r j : Nat) : State := ⟨U + rm r, 0, t - kap, rw' r j⟩
end

theorem all_intro {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) : all f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact and_t.mpr ⟨h n (by omega), ih fun i hi => h i (by omega)⟩

theorem tW : ∀ r < 840, (all (fun j => Nat.ble (Nat.succ (rw' r j)) 5040) 6) = true := by
  have : all (fun r => all (fun j => Nat.ble (Nat.succ (rw' r j)) 5040) 6) 840 = true := by decide +kernel
  exact fun r hr => all_ok this r hr
theorem rw_lt {r j : Nat} (hr : r < 840) (hj : j < 6) : rw' r j < 5040 := ble_t.mp (all_ok (tW r hr) j hj)

theorem sixP_eq {α : Type} (PR r : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → α) :
    sixP PR r f = f (pr PR (rb r 0)) (pr PR (rb r 1)) (pr PR (rb r 2)) (pr PR (rb r 3)) (pr PR (rb r 4)) (pr PR (rb r 5)) := by
  simp only [sixP, ev_eq]; rfl

theorem rm_lt (r : Nat) : rm r < 2^720 := by
  have : rm r ≤ 2^720-1 := by unfold rm; exact Nat.and_le_right
  have p : 0 < 2^720 := by positivity
  generalize 2^720 = X at *
  omega

theorem rP_le (PR r : Nat) : rP PR r ≤ 3066 := by
  unfold rP
  have := pr_le PR (rb r 0); have := pr_le PR (rb r 1); have := pr_le PR (rb r 2)
  have := pr_le PR (rb r 3); have := pr_le PR (rb r 4); have := pr_le PR (rb r 5)
  omega

theorem rootS_eq {PR U kap r j : Nat} (h : kap < rP PR r) : rootS U kap (rP PR r) r j = (rS U kap (rP PR r) r j).code := by
  have := rP_le PR r
  change (U + rm r) * 281474976710656 + ((8191 + kap - rP PR r) * 8192 + rw' r j) = _
  unfold rS State.code
  dsimp only
  have : 8191 + kap - rP PR r = 8191 - (rP PR r - kap) := by omega
  rw [this]
  norm_num
  omega

theorem fits_mk {a b c d : Nat} (h1 : a < 2^720) (h2 : b < 2^20) (h3 : c ≤ 8191) (h4 : d < 5040) : (State.mk a b c d).Fits := ⟨h1,h2,h3,h4⟩
theorem or_720 {a b : Nat} (ha : a < 2^720) (hb : b < 2^720) (h : a &&& b = 0) : a + b < 2^720 := by
  rw [add_or _ _ h]; exact Nat.or_lt_two_pow ha hb
theorem z20 : 0 < 2^20 := by decide
theorem rS_fits {PR U kap r j : Nat} (hr : r < 840) (hj : j < 6) (hU : U < 2^720) (dis : U &&& rm r = 0) :
    (rS U kap (rP PR r) r j).Fits := by
  have := rP_le PR r
  have a := or_720 hU (rm_lt r) dis
  have c : rP PR r - kap ≤ 8191 := by omega
  have d := rw_lt hr hj
  unfold rS
  generalize rP PR r - kap = z at *
  generalize U + rm r = u at *
  generalize rw' r j = w at *
  exact fits_mk a z20 c d

/-- what is proved about a ring -/
structure RingOK (PR kap G U r : Nat) : Prop where
  fair : ∀ j < 6, rP PR r ≤ kap + pr PR (rb r j)
  good : kap < rP PR r → U &&& rm r = 0 → ∀ j < 6, Good NF (ruleN PR kap G) (rS U kap (rP PR r) r j)

theorem ring_core {t kap a b c d e f : Nat} {X : Bool}
    (h : and (and (Nat.ble t (Nat.add kap a)) (and (Nat.ble t (Nat.add kap b)) (and (Nat.ble t (Nat.add kap c))
      (and (Nat.ble t (Nat.add kap d)) (and (Nat.ble t (Nat.add kap e)) (Nat.ble t (Nat.add kap f)))))))
    (or (Nat.ble t kap) X) = true) :
    (t ≤ kap + a ∧ t ≤ kap + b ∧ t ≤ kap + c ∧ t ≤ kap + d ∧ t ≤ kap + e ∧ t ≤ kap + f) ∧ (t ≤ kap ∨ X = true) := by
  obtain ⟨f,g⟩ := and_t.mp h
  obtain ⟨f0,f⟩ := and_t.mp f
  obtain ⟨f1,f⟩ := and_t.mp f
  obtain ⟨f2,f⟩ := and_t.mp f
  obtain ⟨f3,f⟩ := and_t.mp f
  obtain ⟨f4,f5⟩ := and_t.mp f
  exact ⟨⟨ble_t.mp f0,ble_t.mp f1,ble_t.mp f2,ble_t.mp f3,ble_t.mp f4,ble_t.mp f5⟩,(or_t.mp g).imp ble_t.mp id⟩

theorem used_core {a : Nat} {X : Bool} (h : or (Nat.beq a 0).not X = true) (z : a = 0) : X = true := by
  subst z; exact h

theorem bit_core {b X : Bool} (h : or b.not X = true) (e : b = true) : X = true := by
  subst e; exact h

theorem root_good {PR kap G U r j : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (hU : U < 2^720) (hr : r < 840) (hj : j < 6)
    (big : kap < rP PR r) (dis : U &&& rm r = 0)
    (g : node (xK trF PR (cP kap 0) 0) (xC trF PR (cC kap G)) (xM trF) fN 1000 (rootS U kap (rP PR r) r j) true = true) :
    Good NF (ruleN PR kap G) (rS U kap (rP PR r) r j) := by
  rw [rootS_eq big] at g
  exact (node_good (setN (PR := PR) hk hG) (rS_fits hr hj hU dis) g).2

theorem rootG_eq (PR kap G U P C ms r : Nat) : rootG PR kap G U P C ms r = 
    and (and (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 0)))) (and (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 1))))
      (and (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 2))))
      (and (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 3)))) (and (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 4))))
        (Nat.ble (rP PR r) (Nat.add kap (pr PR (rb r 5)))))))))
    (or (Nat.ble (rP PR r) kap) (or (Nat.beq (Nat.land U (rm r)) 0 |>.not)
      (all (fun j => or (Nat.testBit ms j).not (node (xK trF PR P 0) (xC trF PR C) (xM trF) fN 1000 (rootS U kap (rP PR r) r j) true)) 6))) := by
  unfold rootG
  rw [sixP_eq, ev_eq]
  rfl

theorem rootG_ok {PR kap G U ms r : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (hU : U < 2^720) (hr : r < 840)
    (yes : rootG PR kap G U (cP kap 0) (cC kap G) ms r = true)
    (rest : ∀ j < 6, Nat.testBit ms j = false → kap < rP PR r → U &&& rm r = 0 → Good NF (ruleN PR kap G) (rS U kap (rP PR r) r j)) :
    RingOK PR kap G U r := by
  rw [rootG_eq] at yes
  obtain ⟨⟨f0,f1,f2,f3,f4,f5⟩,g⟩ := ring_core yes
  constructor
  · intro j hj
    interval_cases j
    · exact f0
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact f5
  · intro big dis j hj
    have g := used_core (g.resolve_left (by omega)) dis
    have g := all_ok g j hj
    rcases Bool.eq_false_or_eq_true (Nat.testBit ms j) with b|b
    swap
    · exact rest j hj b big dis
    ·
      exact root_good hk hG hU hr hj big dis (bit_core g b)

theorem gapC_ok {PR kap G U lo n : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (hU : U < 2^720) (hn : lo + n ≤ 840)
    (yes : gapC PR kap G U lo n = true) : ∀ r, lo ≤ r → r < lo + n → RingOK PR kap G U r := by
  intro r h1 h2
  unfold gapC at yes
  rw [ev_eq, ev_eq] at yes
  have y := all_ok yes (r-lo) (by omega)
  rw [show Nat.add lo (r-lo) = r by change lo + (r-lo) = r; omega] at y
  refine rootG_ok hk hG hU (by omega) y ?_
  intro j hj b
  exfalso
  interval_cases j <;> exact absurd b (by decide)

theorem gapR_ok {PR kap G U r ms : Nat} (hk : kap ≤ 4000) (hG : G ≤ 4000) (hU : U < 2^720) (hr : r < 840)
    (yes : gapR PR kap G U r ms = true)
    (rest : ∀ j < 6, Nat.testBit ms j = false → kap < rP PR r → U &&& rm r = 0 → Good NF (ruleN PR kap G) (rS U kap (rP PR r) r j)) :
    RingOK PR kap G U r := by
  unfold gapR at yes
  rw [ev_eq, ev_eq] at yes
  exact rootG_ok hk hG hU hr yes rest

theorem gapP_eq {PR kap G U r j : Nat} {path : List Nat} {m : Nat} (yes : gapP PR kap G U r j path m = true) (big : kap < rP PR r) :
    nodeP (xK trF PR (cP kap 0) 0) (xC trF PR (cC kap G)) (xM trF) fN path m 1000 (rS U kap (rP PR r) r j).code = true := by
  unfold gapP at yes
  rw [ev_eq, ev_eq, sixP_eq] at yes
  rw [← rootS_eq big]
  exact yes

/-! ### Rings and rows -/
theorem ring_of (v : Vtx 7) : ∃ r < 840, ∃ p < 6, mk (NF.bl (ix v)) 5 = rm r ∧ (∀ i < 6, cl (tau2V^[i] v) = rb r ((p+i)%6)) ∧
    NF.ls (ix v) 5 = rw' r ((p+5)%6) := by
  have h := tG _ (ix_lt v)
  unfold chkG at h
  simp only [ev_eq] at h
  obtain ⟨a,b⟩ := and_t.mp h
  obtain ⟨a1,a2⟩ := and_t.mp a
  obtain ⟨b1,b⟩ := and_t.mp b
  obtain ⟨b2,b3⟩ := and_t.mp b
  refine ⟨_,ble_t.mp a1,_,ble_t.mp a2,beq_t.mp b1,?_,beq_t.mp b3⟩
  intro i hi
  rw [← blF v hi]
  exact beq_t.mp (all_ok b2 i hi)

theorem ring_sum {PR r p : Nat} (hp : p < 6) : (((List.range 6).map fun i => (pr PR (rb r ((p+i)%6)) : Int)).sum) = rP PR r := by
  unfold rP
  interval_cases p <;> simp [List.range_succ] <;> ring

theorem gn_row (PR : Nat) (x : R) : x.entries.map (gn PR) = (List.range x.len).map fun i => gn PR (tau2V^[i] x.entry) := by
  simp only [NRow.entries, List.map_map, Function.comp_def]

theorem fair_five {PR kap G U : Nat} (ok : ∀ r < 840, RingOK PR kap G U r) (v : Vtx 7) :
    ((List.range 5).map fun i => gn PR (tau2V^[i] v)).sum ≤ kap := by
  obtain ⟨r,hr,p,hp,_,e,_⟩ := ring_of v
  have s := ring_sum (PR := PR) (r := r) hp
  have f := (ok r hr).fair ((p+5)%6) (Nat.mod_lt _ (by decide))
  rw [List.range_succ, List.map_append, List.sum_append] at s
  have : ((List.range 5).map fun i => gn PR (tau2V^[i] v)) = (List.range 5).map fun i => (pr PR (rb r ((p+i)%6)) : Int) := by
    apply List.map_congr_left
    intro i hi
    unfold gn
    rw [e i (by have := List.mem_range.mp hi; omega)]
  rw [this]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at s
  omega

/-- the prices are fair -/
theorem fair_all {PR kap G U : Nat} (ok : ∀ r < 840, RingOK PR kap G U r) :
    Fair Solo Pair (fun x : R => (x.entries.map (gn PR)).sum) kap := by
  have nn : ∀ v, 0 ≤ gn PR v := fun v => Int.natCast_nonneg _
  refine ⟨Int.natCast_nonneg _,?_,?_⟩
  · intro x hx
    dsimp only
    rw [gn_row]
    refine le_trans ?_ (fair_five ok x.entry)
    have hx : x.len ≤ 5 := hx
    have : List.range 5 = List.range x.len ++ (List.range (5-x.len)).map (x.len + ·) := by
      rw [← List.range_add, Nat.add_sub_cancel' hx]
    rw [this, List.map_append, List.sum_append]
    have : 0 ≤ (((List.range (5-x.len)).map (x.len + ·)).map fun j => gn PR (tau2V^[j] x.entry)).sum := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact nn _
    omega
  · intro x y hx
    obtain ⟨hl,he⟩ := hx
    dsimp only
    rw [gn_row, gn_row]
    refine le_trans ?_ (fair_five ok x.entry)
    have : List.range 5 = List.range x.len ++ ((List.range (5-x.len-y.len)).map (x.len + ·) ++
        (List.range y.len).map ((5 - y.len) + ·)) := by
      have e1 : List.range 5 = List.range (5-y.len) ++ (List.range y.len).map ((5-y.len) + ·) := by
        rw [← List.range_add]; congr 1; omega
      have e2 : List.range (5-y.len) = List.range x.len ++ (List.range (5-x.len-y.len)).map (x.len + ·) := by
        rw [← List.range_add]; congr 1; omega
      rw [← List.append_assoc, ← e2, ← e1]
    rw [this, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have n : 0 ≤ (((List.range (5-x.len-y.len)).map (x.len + ·)).map fun j => gn PR (tau2V^[j] x.entry)).sum := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact nn _
    have m : ((List.range y.len).map ((5 - y.len) + ·)).map (fun j => gn PR (tau2V^[j] x.entry)) =
        (List.range y.len).map fun j => gn PR (tau2V^[j] y.entry) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      rw [he, ← Function.iterate_add_apply, Nat.add_comm j]
    rw [m]
    omega

/-- a stretch of the rest all of whose starts are positive scores at most `G` -/
theorem stretch {PR kap G U : Nat} (hG : G ≤ 4000) (ok : ∀ r < 840, RingOK PR kap G U r) {L : List R}
    (h : Loose U (fun _ => False) L) (ch : List.IsChain (fun x y => edge x y = 3) L)
    (fo : ∀ x t, L = x :: t → Follows fwd x t)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < total' (score PR kap) a) : total' (score PR kap) L ≤ G := by
  cases L with
  | nil => simp [total']
  | cons x t =>
    have hx := h.lens x (by simp)
    have p := pos [x] t rfl (by simp)
    rw [total_one] at p
    have fa := fair_all ok
    have full : x.len = 6 := by
      by_contra no
      have := fa.2.1 x (by change x.len ≤ 5; omega)
      dsimp only at this
      unfold score at p
      omega
    obtain ⟨r,hr,p',hp,e1,e2,e3⟩ := ring_of x.entry
    have sc : (x.entries.map (gn PR)).sum = rP PR r := by
      rw [gn_row, full, ← ring_sum hp]
      congr 1
      apply List.map_congr_left
      intro i hi
      unfold gn
      rw [e2 i (List.mem_range.mp hi)]
    unfold score at p
    rw [sc] at p
    have big : kap < rP PR r := by omega
    have rbt := row_bit (d := fwd) hx.1 hx.2
    change ∀ j, (mk (NF.bl (ix x.entry)) (x.len-1)).testBit j = true ↔ _ at rbt
    rw [full, show 6-1 = 5 from rfl, e1] at rbt
    have dis : U &&& rm r = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra no
      simp only [Bool.not_eq_false, Bool.and_eq_true] at no
      obtain ⟨a,ha,e⟩ := (rbt i).mp no.2
      have := h.free x (by simp) a ha
      rw [e, no.1] at this
      contradiction
    have g := (ok r hr).good big dis ((p'+5)%6) (Nat.mod_lt _ (by decide))
    have w := walk (d := fwd) (r := ruleN PR kap G) (U := U) hG t (x := x) (s := rS U kap (rP PR r) r ((p'+5)%6)) (O := fun _ => False) hx.1 g
      (by
        change rw' r ((p'+5)%6) = _
        rw [← e3]
        have := fwd.ls_ok x hx.1 hx.2
        rw [full] at this
        exact this)
      (by
        intro v hv
        have hv : (U + rm r).testBit (cl v) = true := hv
        rw [add_or _ _ dis, Nat.testBit_or, Bool.or_eq_true] at hv
        rcases hv with q|q
        · exact Or.inl q
        · obtain ⟨a,ha,e⟩ := (rbt _).mp q
          exact Or.inr ⟨a,Or.inl ha,fun k => cl_ne k e⟩)
      h.tail (fo x t rfl)
      (by
        have : ∀ L : List R, Uok (ruleN PR kap G) 0 L := by
          intro L
          induction L with
          | nil => rfl
          | cons y t ih => exact ⟨rfl, ih⟩
        exact this t)
      (by
        intro a b hab ne
        left
        have := pos (x::a) b (by rw [hab]; rfl) (by simp)
        have c : total' (score PR kap) (x::a) = score PR kap x + total' (score PR kap) a := by simp [total']
        rw [c] at this
        have e : score PR kap x = -(kap:Int) + rP PR r := by unfold score; rw [sc]
        rw [e] at this
        change 0 < ((rP PR r - kap : Nat) : Int) + total' (score PR kap) a
        omega)
      (Or.inl fun _ => rfl)
    have c : total' (score PR kap) (x::t) = score PR kap x + total' (score PR kap) t := by simp [total']
    have e : score PR kap x = -(kap:Int) + rP PR r := by unfold score; rw [sc]
    rw [c, e]
    change ((rP PR r - kap : Nat) : Int) + total' (score PR kap) t ≤ (G:Int) at w
    omega
end N7
