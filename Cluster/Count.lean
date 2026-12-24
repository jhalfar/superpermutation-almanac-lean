import Cluster.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three boundary locations encode a circular word. Coincident
or consecutive boundaries account for all failures at a given color. -/
namespace Triad.Cylinder
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} [NeZero s] {w v : Tape s} {c : Color} {i j : Fin s}

def rings (s : ℕ) [NeZero s] := univ.filter (valid (s:=s))
def misses (s : ℕ) [NeZero s] (c : Color) := (rings s).filter fun w => ¬ good w c

def boundary (w : Tape s) (c : Color) : Fin s :=
  if h : ∃ i, mark w c i then h.choose else 0

def label (w : Tape s) := (w 0, boundary w)

theorem place (a : valid w) (h : mark w c i) : boundary w c = i := by
  have t : ∃ i, mark w c i := ⟨_,h⟩
  rw [boundary,dite_eq_left t]
  exact a _ _ _ t.choose_spec h

theorem all_boundaries (a : ∃ i j, w i≠w j) (c : Color) :
    mark w c (boundary w c) := by
  obtain ⟨i,j,e⟩ := a
  have s : ∃ k, mark w c k := by
    rcases (by decide : ∀ a b d : Color, a≠b → hit d a b ∨ hit d b a) _ _ c e with h|h
    · obtain ⟨k,_,r⟩ := circle (w:=w) (i:=i) (j:=j) (R:=hit c)
        (fun x y z => hit.trans x y z c) (by simp [hit]) h
      exact ⟨k,r⟩
    obtain ⟨k,_,r⟩ := circle (w:=w) (i:=j) (j:=i) (R:=hit c)
      (fun x y z => hit.trans x y z c) (by simp [hit]) h
    exact ⟨k,r⟩
  rw [boundary,dite_eq_left s]
  exact s.choose_spec

theorem detect (a : ∃ i j, w i≠w j) (h : boundary w = boundary v) : ∃ i j, v i≠v j := by
  by_contra! p
  have b (c : Color) : boundary v c=0 := by
    have u : ¬∃ i, mark v c i := fun ⟨i,t⟩ => t.1 (p _ _)
    rw [boundary,dite_eq_right u]
  have z (c : Color) : mark w c 0 := by
    have e := all_boundaries a c
    rwa [h,b] at e
  exact (by decide : ∀ a b : Color, ¬∀ c, hit c a b) _ _ z

theorem read_next (a : valid w) (b : valid v) (h : boundary w = boundary v)
    (u : w i=v i) : w (nxt i)=v (nxt i) := by
  have z {w v : Tape s} (a : valid w) (h : boundary w=boundary v)
      (c : Color) (r : mark w c i) : mark v c i := by
    have g := all_boundaries (detect ⟨_,_,r.1⟩ h) c
    rwa [←h,place a r] at g
  have r (c : Color) : hit c (w i) (w (nxt i)) ↔ hit c (v i) (v (nxt i)) :=
    ⟨z a h c,z b h.symm c⟩
  simp only [u] at r
  exact (by decide : ∀ a b d : Color, (∀ c, hit c a b ↔ hit c a d) → b=d) _ _ _ r

theorem distinguish (a : valid w) (b : valid v) (h : label w = label v) : w=v := by
  have k : w 0=v 0 := congrArg Prod.fst h
  have z : boundary w = boundary v := congrArg Prod.snd h
  funext j
  induction H : j.val generalizing j
  · rw [show j=0 from Fin.ext H,k]
  rename_i n ih
  have e : (prv j).val=n := by simp [prv,H]
  simpa only [nxt_prv] using read_next a b z (ih (prv j) e)

theorem upper (s : ℕ) [NeZero s] : (rings s).card ≤ 3*s^3 := by
  have h : (rings s).card ≤ (univ : Finset (Color × (Color → Fin s))).card := by
    apply card_le_card_of_injOn label (by simp [Set.MapsTo])
    intro u a v b e
    exact distinguish (mem_filter.mp a).2 (mem_filter.mp b).2 e
  simpa [Color,Fintype.card_fun] using h

def close (w : Tape s) (d : Color) :=
  boundary w d = boundary w (down d) ∨ boundary w d = nxt (boundary w (down d))

theorem absent (a : valid w) (h : ¬full w) : ∃ d, close w d := by
  unfold full at h
  push Not at h
  obtain ⟨d,r⟩ := h
  refine ⟨d,.inl ?_⟩
  by_cases v : ∃ i j, w i≠w j
  · have g := all_boundaries v d
    have l : ∀ a b d : Color, a≠d → b≠d → hit d a b → hit (down d) a b := by decide
    exact (place (c:=down d) a (i:=boundary w d) (l _ _ _ (r _) (r _) g)).symm
  have k (p : Color) : ¬ ∃ i, mark w p i := fun ⟨i,u⟩ => v ⟨i,nxt i,u.1⟩
  rw [boundary,boundary,dite_eq_right (k d),dite_eq_right (k (down d))]

theorem near (a : valid w) (h : ¬good w c) : ∃ d, close w d := by
  by_cases f : full w
  · obtain ⟨i,ei,u⟩ := f.exit c
    obtain ⟨j,_,q⟩ := f.exit (down c)
    have t : w (nxt j)=c := (target a f q).trans (up_down _)
    refine ⟨c,.inr ?_⟩
    rw [place a u,place a q]
    exact Classical.byContradiction fun n => h ⟨f,i,nxt j,n,ei,t⟩
  exact absent a f

def compress (d : Color) (w : Tape s) :=
  (d,decide (boundary w d = boundary w (down d)),w 0,boundary w (down d),boundary w (up d))

theorem short_inj {d z : Color} (p : close w d) (q : close v z)
    (u : compress d w=compress z v) : label w=label v := by
  simp only [compress,Prod.mk.injEq,decide_eq_decide] at u
  obtain ⟨rfl,e,a,b,c⟩ := u
  refine Prod.ext a ?_
  funext k
  rcases (by decide : ∀ x t : Color, x=t ∨ x=up t ∨ x=down t) k d with rfl|rfl|rfl
  · unfold close at p q
    change boundary w k = boundary v k
    grind
  · exact c
  exact b

theorem few (s : ℕ) [NeZero s] (c : Color) : (misses s c).card ≤ 18*s^2 := by
  have p (w : Tape s) (h : w∈misses s c) : ∃ d, close w d := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact near (mem_filter.mp a).2 b
  let f (w : Tape s) := if h : w∈misses s c then (p w h).choose else 0
  have q (w : Tape s) (h : w∈misses s c) : close w (f w) := by
    simpa [f,h] using (p w h).choose_spec
  have u : (misses s c).card ≤ (univ : Finset (Color × Bool × Color × Fin s × Fin s)).card := by
    apply card_le_card_of_injOn (fun w => compress (f w) w) (by simp [Set.MapsTo])
    intro x h y k z
    exact distinguish (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp (mem_filter.mp k).1).2
      (short_inj (q _ h) (q _ k) z)
  refine u.trans ?_
  simp [Color]
  exact le_of_eq (by ring)

def bands (s : ℕ) (r : Fin (s/4) × Fin (s/4) × Fin (s/4)) : Tape s :=
  fun i => if i.val ≤ r.1.val then 0 else
    if i.val ≤ s/4 + r.2.1.val then 1 else
    if i.val ≤ 2*(s/4) + r.2.2.val then 2 else 0

def pos (s : ℕ) (r : Fin (s/4) × Fin (s/4) × Fin (s/4)) (d : Color) : Fin s :=
  if d=0 then ⟨r.1.val, by omega⟩ else if d=1 then ⟨s/4+r.2.1.val,by omega⟩
    else ⟨2*(s/4)+r.2.2.val,by omega⟩

theorem ends (r : Fin (s/4) × Fin (s/4) × Fin (s/4)) (d : Color) :
    bands s r (pos s r d) = d ∧ bands s r (nxt (pos s r d))=up d := by
  have large : (pos s r d).val+1<s := by
    unfold pos
    split_ifs <;> simp only <;> omega
  rw [nxt,dite_eq_left large]
  rcases (by decide : ∀ t : Color, t=0 ∨ t=1 ∨ t=2) d with rfl|rfl|rfl <;> norm_num [pos,bands,up] <;> split_ifs <;> try omega
  all_goals simp; omega

theorem just (r : Fin (s/4) × Fin (s/4) × Fin (s/4)) :
    mark (bands s r) c i ↔ i=pos s r c := by
  have at_pos (d z : Color) : mark (bands s r) d (pos s r z) ↔ z=d := by
    unfold mark
    rw [(ends r z).1,(ends r z).2]
    exact (by decide : ∀ a b : Color, hit a b (up b) ↔ b=a) d z
  constructor
  · intro h
    have e : ∃ z, i=pos s r z := by
      by_contra! p
      have q := p 0
      have b := p 1
      have a := p 2
      norm_num [pos,Fin.ext_iff] at q b a
      apply h.1
      by_cases z : i.val+1<s
      · rw [nxt,dite_eq_left z]
        unfold bands
        simp only
        split_ifs <;> first | rfl | omega
      rw [nxt,dite_eq_right z]
      unfold bands
      simp only [Fin.val_zero]
      split_ifs <;> first | rfl | omega
    obtain ⟨z,rfl⟩ := e
    rw [(at_pos _ _).mp h]
  rintro rfl
  exact (at_pos _ _).mpr rfl

theorem band_ok (r : Fin (s/4) × Fin (s/4) × Fin (s/4)) : valid (bands s r) := by
  intro c i j a b
  exact ((just r).mp a).trans ((just r).mp b).symm

theorem band_inj (s : ℕ) [NeZero s] : Function.Injective (bands s) := by
  intro a b e
  have t (c : Color) : pos s a c=pos s b c := by
    have h := (just a (i:=pos s a c) (c:=c)).mpr rfl
    rw [e] at h
    exact (just b).mp h
  have h := t 0
  have u := t 1
  have l := t 2
  norm_num [pos,Fin.ext_iff] at h u l
  exact Prod.ext (Fin.ext h) (Prod.ext (Fin.ext u) (Fin.ext l))

theorem lower (s : ℕ) [NeZero s] : s^3 ≤ 512*(rings s).card := by
  have d : 0 < (rings s).card := by
    apply card_pos.mpr
    exact ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,fun _ _ _ a => (a.1 rfl).elim⟩⟩
  have q : (s/4)^3 ≤ (rings s).card := by
    have e : (univ : Finset (Fin (s/4) × Fin (s/4) × Fin (s/4))).card ≤ (rings s).card := by
      exact card_le_card_of_injOn (bands s) (fun r _ => mem_filter.mpr ⟨mem_univ _,band_ok r⟩)
        (band_inj s).injOn
    simpa [pow_succ,mul_assoc] using e
  rcases le_or_gt 4 s with u|u
  · have e := Nat.pow_le_pow_left (by omega : s≤8*(s/4)) 3
    rw [mul_pow] at e
    exact e.trans (Nat.mul_le_mul_left _ q)
  exact (Nat.pow_le_pow_left u.le 3).trans (by omega)

end
end Triad.Cylinder
