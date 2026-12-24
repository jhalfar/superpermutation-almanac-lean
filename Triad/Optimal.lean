import Triad.Suffix

/-! Any ordered matching for a fixed direction on ternary sites acts
only inside the balanced suffix used in Pantone's construction. -/
namespace OrderedTurn
open Triad
open scoped Classical
noncomputable section

abbrev State (t : ℕ) := Tape t × Color

structure Rule (t : ℕ) where
  play : Tape t → Color → Fin t → Prop
  step : State t → State t
  inj : Function.Injective step
  edge : ∀ {w c i}, play w c i →
    ∃ v, Switch w v c i ∧ step (w,c) = (v,up c)
  idle : ∀ {w c}, (¬ ∃ i, play w c i) → step (w,c) = (w,c)
  earlier : ∀ {w c i v j}, play w c i → Switch w v c j → i.val < j.val →
    ∃ u k, play u c k ∧ Switch u v c k ∧ k.val < j.val

variable {t : ℕ} {w v : Tape t} {c : Color} {i j : Fin t} {h : ℕ}
    {L : ℤ}

def free (h : ℕ) (w : Tape t) (c : Color) : Prop :=
  ∀ a, a < h → ¬ Hit w c a

def Guard (r : Rule t) (h : ℕ) : Prop :=
  ∀ {u d k}, r.play u d k → k.val < h → ∃ a, a ≤ k.val ∧ Hit u d a

variable {r : Rule t}

theorem guard_left (g : Guard r h) (p : r.play w c i) (a : free h w c) :
    h ≤ i.val := by
  by_contra! e
  obtain ⟨k,u,y⟩ := g p e
  exact a k (by omega) y

theorem swap_free (p : Switch w v c i) (l : h ≤ i.val) :
    free h w c ↔ free h v (up c) := by
  unfold free
  exact forall_congr' fun k => forall_congr' fun u => not_congr (p.hit k (by omega))

theorem guard_right (g : Guard r h) (p : r.play w c i) (e : Switch w v c i)
    (a : free h v (up c)) : h ≤ i.val := by
  by_contra! f
  obtain ⟨k,u,y⟩ := g p f
  exact a k (by omega) ((e.hit k u).mp y)

theorem switch_at (w : Tape t) (j : Fin t) (z : w j = c) :
    ∃ v, Switch w v c j := by
  refine ⟨Function.update w j (up c), z, Function.update_self _ _ _, ?_⟩
  exact fun _ d => (Function.update_of_ne d _ _).symm

theorem rises (w : Tape t) (c : Color) (j : Fin t) :
    level w c (j.val+1) ≤ level w c j + 1 := by
  rw [level_succ]
  unfold bit
  split_ifs <;> omega

/-- After a chosen letter the difference of the two prefix counts cannot
set a new strict maximum. The level is that difference plus a constant. -/
theorem noRecord (g : Guard r h) (m : ℕ) (u : m ≤ t)
    (p : r.play w c i) (a : free h w c) (d : h ≤ m)
    (f : ∀ l, h ≤ l → l ≤ i.val+1 → level w c l ≤ L) :
    level w c m ≤ L := by
  induction m using Nat.strong_induction_on generalizing w i L with
  | h m ih =>
    by_cases b : m ≤ i.val+1
    · exact f m d b
    have hi := guard_left g p a
    let j : Fin t := ⟨m-1, by omega⟩
    have hji : i.val < j.val := by change i.val < m-1; omega
    have hm : m = j.val+1 := by change m=m-1+1; omega
    have prior : ∀ l, h ≤ l → l ≤ j.val → level w c l ≤ L := by
      intro l hl le
      exact ih l (by omega) (by omega) p a hl f
    have e := prior j.val (by omega) le_rfl
    by_contra! high
    rw [hm,level_succ] at high
    have wj : w j = c := by
      by_contra ne
      simp only [bit,ite_eq_right ne] at high
      split at high <;> omega
    obtain ⟨v,x⟩ := switch_at w j wj
    obtain ⟨y,k,fk,z,kj⟩ := r.earlier p x hji
    have vv := (swap_free x (by omega : h ≤ j.val)).mp a
    have kl := guard_right g fk z vv
    have yy := (swap_free z kl).mpr vv
    have early : ∀ l, h ≤ l → l ≤ k.val → level y c l ≤ L := by
      intro l hl lk
      have s := x.level_change l
      rw [z.level_change,ite_eq_left lk,ite_eq_left (by omega : l ≤ j.val)] at s
      have t0 := prior l hl (by omega)
      omega
    have bound : ∀ l, h ≤ l → l ≤ k.val+1 → level y c l ≤ L+1 := by
      intro l hl lk
      by_cases r0 : l ≤ k.val
      · exact le_trans (early l hl r0) (by omega)
      rw [show l=k.val+1 by omega]
      exact (rises y c k).trans (by have := early k.val kl le_rfl; omega)
    have cap := ih j.val (by omega) j.isLt.le fk yy (by omega) bound
    have last := x.level_change j.val
    rw [z.level_change,ite_eq_right (by omega : ¬ j.val ≤ k.val),ite_eq_left le_rfl] at last
    rw [wj,bit_self,bit_up] at high
    omega

def counts (w : Tape t) (c : Color) (i : Fin t) (a : Color) :=
  tally w i.val a - bit c a

def front (r : Rule t) (i : Fin t) (b : Color → ℤ) (c : Color) :=
  ∃ w, r.play w c i ∧ free i.val w c ∧ counts w c i = b

variable {b : Color → ℤ}

theorem count_le (g : Guard r i.val) (p : front r i b c) : b c ≤ b (up c) := by
  obtain ⟨w,q,d,rfl⟩ := p
  have a : ∀ l, i.val ≤ l → l ≤ i.val+1 → level w c l ≤ level w c i.val+1 := by
    intro l lo hi
    by_cases e : l = i.val
    · rw [e]; omega
    rw [show l=i.val+1 by omega]
    exact rises w c i
  have l := noRecord g t le_rfl q d i.isLt.le a
  rw [level_end,level] at l
  simp only [counts,bit_self,bit_up]
  omega

theorem closed {α : Type} [Finite α] {f : α → α} (inj : Function.Injective f)
    {P : α → Prop} (keep : ∀ x, P x → P (f x)) {x : α} (a : P (f x)) : P x := by
  let u : Subtype P → Subtype P := fun y => ⟨f y,keep y y.property⟩
  have e : Function.Injective u := by
    intro y z h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨y,z⟩ := Finite.surjective_of_injective e ⟨_,a⟩
  have eq : y.val=x := inj (congrArg Subtype.val z)
  exact eq ▸ y.property

/-- In a class without an earlier balanced suffix, a move at its first
site forces another such move from the successor color. -/
theorem advance (g : Guard r i.val) (p : front r i b c) :
    front r i b (up c) := by
  obtain ⟨w,q,d,e⟩ := p
  obtain ⟨v,a,s⟩ := r.edge q
  by_contra n
  let P : State t → Prop := fun z => free i.val z.1 z.2 ∧ counts z.1 z.2 i = b ∧ z.1 i = up c
  have stepP : ∀ z, P z → P (r.step z) := by
    rintro ⟨y,f⟩ h
    by_cases act : ∃ j, r.play y f j
    · obtain ⟨j,l⟩ := act
      obtain ⟨z,m,u⟩ := r.edge l
      have ij := guard_left g l h.1
      have ne : i ≠ j := by
        intro eq
        subst j
        have fc : f = up c := m.1.symm.trans h.2.2
        exact n ⟨y,fc ▸ l,fc ▸ h.1,fc ▸ h.2.1⟩
      rw [u]
      refine ⟨(swap_free m ij).mp h.1, ?_, (m.2.2 i ne).symm.trans h.2.2⟩
      exact (funext fun x => (m.before i.val ij x).symm).trans h.2.1
    rw [r.idle act]
    exact h
  have into : P (r.step (w,c)) := by
    rw [s]
    exact ⟨(swap_free a le_rfl).mp d, (funext fun x => (a.before i.val le_rfl x).symm).trans e, a.2.1⟩
  have back := closed r.inj stepP into
  exact ne_up c (a.1.symm.trans back.2.2)

theorem three (c : Color) : up (up (up c)) = c := by decide +revert
theorem cases3 (x c : Color) : x = c ∨ x = up c ∨ x = up (up c) := by decide +revert

theorem front_flat (g : Guard r i.val) (p : front r i b c) : ∀ x, b x = b c := by
  have t := advance g p
  have h1 := count_le g p
  have h2 := count_le g t
  have h3 := count_le g (advance g t)
  rw [three] at h3
  intro x
  rcases cases3 x c with rfl|rfl|rfl <;> omega

theorem ordered (r : Rule t) (h : ℕ) : Guard r h := by
  induction h with
  | zero => intro u d k _ m; omega
  | succ h ih =>
    intro u d k q m
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with a|a
    · exact ih q a
    subst h
    by_cases v : free k.val u d
    · have p : front r k (counts u d k) d := ⟨u,q,v,rfl⟩
      have e := front_flat ih p
      exact ⟨k.val,le_rfl,fun x y => (e x).trans (e y).symm⟩
    unfold free at v
    push Not at v
    obtain ⟨l,a,b⟩ := v
    exact ⟨l,a.le,b⟩

theorem optimal (p : r.play w c i) : ∃ h, h ≤ i.val ∧ Hit w c h :=
  ordered r t p i.isLt

theorem excluded (p : w ∈ missed t c) : ¬ ∃ i, r.play w c i := by
  rintro ⟨j,l⟩
  obtain ⟨a,_,y⟩ := optimal l
  exact missed_iff.mp p (left_exists.mpr ⟨a,y⟩)

#print axioms optimal
#print axioms excluded

end
end OrderedTurn
