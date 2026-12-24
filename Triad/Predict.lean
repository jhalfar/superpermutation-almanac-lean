-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Detector
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

-- Two possible forecasts suffice for every incoming edit.
-- Each answer has two interval masses and one digit describing the first positive grade.
namespace Barrier
noncomputable section
open Finset
open scoped Classical
variable {g h H t k r : ℕ} {x y z : Grades} {mx my mz : Mass}

/-- The parity of the number of grades at least r in the window. -/
def tone (x : Grades) (g H r : ℕ) : Bool :=
  decide ((∑ i ∈ Icc g H, if r ≤ x i then 1 else 0 : ℕ) % 2 = 1)

private theorem tone_at (gh : g ≤ h) (hh : h ≤ H)
    (off : ∀ i, g ≤ i → i ≤ H → i ≠ h → (r ≤ x i ↔ r ≤ z i)) :
    tone x g H r = tone z g H r ↔ (r ≤ x h ↔ r ≤ z h) := by
  let f (u : Grades) (i : ℕ) : ℕ := if r ≤ u i then 1 else 0
  have far : ∑ i ∈ (Icc g H).erase h, f x i = ∑ i ∈ (Icc g H).erase h, f z i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    obtain ⟨gi,iH⟩ := mem_Icc.mp mem
    simp only [f,off i gi iH ne]
  have atH : h ∈ Icc g H := mem_Icc.mpr ⟨gh,hh⟩
  change decide ((∑ i ∈ Icc g H, f x i) % 2 = 1) =
    decide ((∑ i ∈ Icc g H, f z i) % 2 = 1) ↔ _
  rw [← add_sum_erase _ (f x) atH,← add_sum_erase _ (f z) atH,far,decide_eq_decide]
  generalize ∑ i ∈ (Icc g H).erase h, f z i = d
  unfold f
  split_ifs <;> omega

/-- At the first positive grade the transition may have changed the
threshold-three test. Its parity over all the other positions identifies
the bit that skips that position. -/
def blank (x : Grades) (j : ℕ) : Grades := fun i => if i = j then 0 else x i

def quiet (x : Grades) (g H : ℕ) := x (hit x g H 1) = 1

def pick (x : Grades) (g H : ℕ) (b : Bool) :=
  if quiet x g H then barrier x g H
  else forecast x g H 1 (b ≠ tone (blank x (hit x g H 1)) g H 3)

theorem twin_fast (a : Arrival y x g h H) :
    pick x g H (tone y g H 3) = barrier y g H := by
  let j := hit x g H 1
  have gh := a.start
  have hh := a.stop
  have hj : h ≤ j := a.pre_hit (by unfold Weak; omega)
  have gj : g ≤ j := le_trans gh hj
  have jH : j ≤ H := seek_bound (le_trans gh hh) _
  have off (i) (ne : i ≠ j) : 3 ≤ y i ↔ 3 ≤ x i := by
    by_cases ih : i = h
    · subst i
      have u : x h < 1 := by
        by_contra e
        have : j ≤ h := seek_le gh (Or.inl (by omega))
        omega
      have := a.down
      omega
    rw [a.same _ ih]
  have mask : tone y g H 3 = tone (blank x j) g H 3 ↔ ¬ 3 ≤ y j := by
    rw [tone_at gj jH (fun i _ _ ne => by simp only [blank,ite_eq_right ne,off i ne])]
    simp [blank]
  unfold pick
  split
  · next q =>
      have u : x j = 1 := q
      apply seek_congr (le_trans gh hh)
      intro i _ _
      by_cases ne : i = j
      · subst i
        have := a.close j
        omega
      exact (off i ne).symm
  unfold forecast
  apply seek_congr (le_trans gh hh)
  intro i _ _
  by_cases ne : i = j
  · subst i
    rw [ite_eq_left rfl]
    exact (not_congr mask).trans not_not
  rw [ite_eq_right ne]
  exact (off i ne).symm

theorem twin_together (a : Arrival y x g h H) (b : Arrival y z g k H) :
    ∃ bit, pick x g H bit = barrier y g H ∧ pick z g H bit = barrier y g H :=
  ⟨_,twin_fast a,twin_fast b⟩

/-- Reserve zero for a first positive grade of one. In all other
cases changing a zero into a grade of at least two changes the sign. -/
def twin_score (x : Grades) (g H : ℕ) : Digit :=
  if quiet x g H then 0 else if tone x g H 2 then 1 else -1

abbrev Tests := Digit × Digit × Digit
abbrev Message := Bool → Tests
abbrev Answers := ℕ → Tests

def tests (x : Grades) (m : Mass) (g H : ℕ) : Tests :=
  ((signal x m g H 1).1,(signal x m g H 2).1,twin_score x g H)

def prediction (x : Grades) (g H : ℕ) (lookup : Answers) : Message :=
  fun i => lookup (pick x g H i)

theorem twin_score_eq : twin_score x g H = twin_score z g H ↔
    (quiet x g H ↔ quiet z g H) ∧ (¬ quiet x g H → tone x g H 2 = tone z g H 2) := by
  unfold twin_score
  cases tone x g H 2 <;> cases tone z g H 2 <;>
    by_cases q : quiet x g H <;> by_cases q' : quiet z g H <;>
    simp only [q,q'] <;> decide

private theorem quiet_small (gh : g ≤ h) (hh : h ≤ H)
    (pre : ∀ i, g ≤ i → i < h → x i = 0)
    (q : quiet x g H) : x h ≤ 1 := by
  by_contra big
  have eq : hit x g H 1 = h := by
    refine le_antisymm (seek_le gh (Or.inl (by omega))) (hit_after gh hh ?_)
    intro i gi ih
    rw [pre _ gi ih]
    decide
  unfold quiet at q
  rw [eq] at q
  omega

private theorem quiet_one (gh : g ≤ h) (hh : h ≤ H)
    (pre : ∀ i, g ≤ i → i < h → x i = 0) (u : x h = 1) :
    quiet x g H := by
  have eq : hit x g H 1 = h := by
    refine le_antisymm (seek_le gh (Or.inl (by omega))) (hit_after gh hh ?_)
    intro i gi ih
    rw [pre _ gi ih]
    decide
  unfold quiet
  rwa [eq]

private theorem quiet_eq (one : hit x g H 1 = hit z g H 1)
    (same : ∀ i, x i = 1 ↔ z i = 1) : quiet x g H ↔ quiet z g H := by
  unfold quiet
  rw [one]
  exact same _

private theorem quiet_pick (a : Arrival y x g h H) (e : Edit y z t)
    (th : t ≤ h) (qx : quiet x g H) (qz : quiet z g H) (b : Bool) :
    pick x g H b = pick z g H b := by
  have sm := quiet_small a.start a.stop a.failed qx
  have u : z h ≤ 2 := by
    rcases th.eq_or_lt with rfl|lt
    · have pre (i) (gi : g ≤ i) (ih : i < t) : z i = 0 := by
        rw [e.same _ ih.ne,← a.same _ ih.ne,a.failed i gi ih]
      exact le_trans (quiet_small a.start a.stop pre qz) (by decide)
    rw [e.same _ lt.ne']
    have := a.down
    omega
  simp only [pick,qx,qz,ite_true]
  apply seek_congr (le_trans a.start a.stop)
  intro i gi _
  rcases lt_trichotomy i h with lt|rfl|lt
  · have := a.failed i gi lt
    have := a.false_before e gi lt
    omega
  · omega
  rw [a.same _ (by omega),e.same _ (by omega)]

private theorem steady_pick (a : Arrival y x g h H)
    (off : ∀ i, g ≤ i → i ≤ H → i ≠ h → x i = z i)
    (one : 1 ≤ x h ↔ 1 ≤ z h) (two : 2 ≤ x h ↔ 2 ≤ z h) (b : Bool) :
    pick x g H b = pick z g H b := by
  have gh := a.start
  have hh := a.stop
  have high (i : ℕ) (gi : g ≤ i) (iH : i ≤ H) : 1 ≤ x i ↔ 1 ≤ z i := by
    by_cases ne : i = h
    · rwa [ne]
    rw [off i gi iH ne]
  have first := hit_congr (le_trans gh hh) high
  let j := hit x g H 1
  have hj : h ≤ j := a.pre_hit (by unfold Weak; omega)
  have jH : j ≤ H := seek_bound (le_trans gh hh) _
  have calm : quiet x g H ↔ quiet z g H := by
    unfold quiet
    rw [← first]
    change x j = 1 ↔ z j = 1
    by_cases ne : j = h
    · rw [ne]
      omega
    rw [off j (by omega) jH ne]
  by_cases qx : quiet x g H
  · have qz := calm.mp qx
    simp only [pick,qx,qz,ite_true]
    apply seek_congr (le_trans gh hh)
    intro i gi iH
    by_cases ne : i = h
    · rw [ne]
      have := quiet_small gh hh a.failed qx
      omega
    rw [off i gi iH ne]
  have qz := mt calm.mpr qx
  have same : tone (blank x j) g H 3 = tone (blank z j) g H 3 := by
    apply (tone_at gh hh ?_).mpr
    · unfold blank
      by_cases ne : h = j
      · simp [ne]
      have u : x h < 1 := by
        by_contra q
        have : j ≤ h := seek_le gh (Or.inl (by omega))
        omega
      simp only [ite_eq_right ne]
      omega
    intro i gi iH ne
    rw [blank,blank,off i gi iH ne]
  simp only [pick,ite_eq_right qx,ite_eq_right qz,← first]
  change forecast x g H 1 (b ≠ tone (blank x j) g H 3) =
    forecast z g H 1 (b ≠ tone (blank z j) g H 3)
  rw [same]
  exact a.pred_eq (by unfold Weak; omega) high
    (fun i hi iH => off i (by omega) iH hi.ne') _

theorem twin_forecast_eq (a : Arrival y x g h H) (e : Edit y z t)
    (gt : g ≤ t) (th : t ≤ h) (s : tests x mx g H = tests z mz g H) :
    ∀ b, pick x g H b = pick z g H b := by
  obtain ⟨eq,tones⟩ := twin_score_eq.mp
    (show twin_score x g H = twin_score z g H from congrArg (fun q : Tests => q.2.2) s)
  by_cases qx : quiet x g H
  · exact quiet_pick a e th qx (eq.mp qx)
  have qz := mt eq.mpr qx
  have gh := a.start
  have hh := a.stop
  have off (i) (gi : g ≤ i) (_ : i ≤ H) (ne : i ≠ h) : x i = z i := by
    by_cases it : i = t
    · subst i
      have lt : t < h := by omega
      have ub := a.false_before e gt lt
      have pre (j) (gj : g ≤ j) (jt : j < t) : z j = 0 := by
        rw [e.same _ jt.ne,← a.same _ (by omega),a.failed j gj (by omega)]
      have n : z t ≠ 1 := fun u => qz (quiet_one gt (by omega) pre u)
      rw [a.failed _ gt lt]
      omega
    rw [a.same _ ne,e.same _ it]
  have two : 2 ≤ x h ↔ 2 ≤ z h :=
    (tone_at gh hh (fun i gi iH ne => by rw [off i gi iH ne])).mp (tones qx)
  have pre (i) (gi : g ≤ i) (ih : i < h) : z i = 0 := by
    rw [← off _ gi (by omega) ih.ne,a.failed _ gi ih]
  have nx : x h ≠ 1 := fun u => qx (quiet_one gh hh a.failed u)
  have nz : z h ≠ 1 := fun u => qz (quiet_one gh hh pre u)
  exact steady_pick a off (by omega) two

theorem twin_permitted (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t)
    (sig : tests x mx g H = tests z mz g H) :
    g ≤ t ∧ t ≤ barrier y g H := by
  by_contra bad
  obtain ⟨r,hr,eq,he,eb⟩ := a.outside e (by omega)
  have total : (∑ i ∈ Icc g (hit x g H r), mx i) =
      ∑ i ∈ Icc g (hit z g H r), mz i := by
    have : r = 1 ∨ r = 2 := by unfold Weak at hr; omega
    rcases this with rfl|rfl
    · exact congrArg Prod.fst sig
    exact congrArg (fun q : Tests => q.2.1) sig
  rw [← eq] at total
  have gh := a.start
  have ex : mx h = mz h := by
    refine single_diff (mem_Icc.mpr ⟨gh,he⟩) ?_ total
    intro i hi ne
    rw [cx.same _ ne,cz.same _ (by have := mem_Icc.mp hi; omega)]
  rw [cz.same h (by omega)] at ex
  have zero : (1 : Digit) = 0 := by
    have k : mx h + 1 = mx h + 0 := by rw [← cx.add,add_zero,ex]
    exact add_left_cancel k
  exact one_ne_zero zero

theorem twin_detector (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t)
    (sig : tests x mx g H = tests z mz g H) :
    (g ≤ t ∧ t ≤ barrier y g H) ∧
    (t ≤ h → ∀ i, pick x g H i = pick z g H i) := by
  have permitted := twin_permitted a e cx cz sig
  exact ⟨permitted,fun th => twin_forecast_eq a e permitted.1 th sig⟩

theorem eq_prediction {L : Answers} (ev : ∀ i, pick x g H i = pick y g H i) :
    prediction x g H L = prediction y g H L := by
  funext i
  exact congrArg L (ev i)

theorem read_previous (a : Arrival y x g h H) (b : Arrival y z g k H)
    {L M : Answers} {R : Message}
    (same : R + prediction x g H L = R + prediction z g H M) :
    L (barrier y g H) = M (barrier y g H) := by
  have u := add_left_cancel same
  obtain ⟨bit,ex,ez⟩ := twin_together a b
  simpa only [prediction,ex,ez] using congrFun u bit

theorem exclude {g₀ h₀ k₀ : ℕ} {x₀ y₀ z₀ : Grades}
    (p : Arrival y₀ x₀ g₀ h₀ H) (p' : Arrival y₀ z₀ g₀ k₀ H)
    {L M : Answers} {R : Message}
    (same : R + prediction x₀ g₀ H L = R + prediction z₀ g₀ H M)
    (lx : L (barrier y₀ g₀ H) = tests x mx g H)
    (lz : M (barrier y₀ g₀ H) = tests z mz g H)
    (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t) :
    (g ≤ t ∧ t ≤ barrier y g H) ∧
    (t ≤ h → ∀ N : Answers, prediction x g H N = prediction z g H N) := by
  have u := read_previous p p' same
  rw [lx,lz] at u
  have d := twin_detector a e cx cz u
  exact ⟨d.1,fun th _ => eq_prediction (d.2 th)⟩

def debit (m : Mass) (k : ℕ) : Mass := fun i => if i = k then m i - 1 else m i

theorem MassEdit.undo (cx : MassEdit my mx h) : mx = debit my h := by
  funext i
  unfold debit
  split
  · next eq => rw [eq,cx.add,add_sub_cancel_right]
  · next ne => exact cx.same i ne

-- Read the post-grade after subtracting one unit at the barrier.
theorem seed (a : Arrival y x g h H) (cx : MassEdit my mx h)
    (at_barrier : h = barrier y g H) :
    (∀ L, prediction x g H L = prediction y g H L) ∧
    ∀ start, tests x mx start H = tests y (debit my (barrier y g H)) start H := by
  have ready : 3 ≤ y h := at_barrier.symm ▸ a.bounds.2.2
  have small : Weak 1 := by unfold Weak; decide
  have large : Weak 2 := by unfold Weak; decide
  have one := (a.ready_input ready small).1
  have two := (a.ready_input ready large).1
  refine ⟨fun _ => eq_prediction (steady_pick a (fun i _ _ ne => a.same i ne)
    (one h) (two h)),?_⟩
  intro start
  rw [MassEdit.undo cx,← at_barrier]
  have steady (r) (nr : Weak r) : hit x start H r = hit y start H r := by
    unfold hit
    exact congrArg (seek start H)
      (funext fun j => propext ((a.ready_input ready nr).1 j))
  have score : twin_score x start H = twin_score y start H := by
    apply twin_score_eq.mpr
    refine ⟨quiet_eq (steady 1 small) ?_,fun _ => ?_⟩
    · intro i
      have := one i
      have := two i
      omega
    unfold tone
    simp only [two]
  simp only [tests,signal,steady _ small,steady _ large,score]

end
end Barrier
