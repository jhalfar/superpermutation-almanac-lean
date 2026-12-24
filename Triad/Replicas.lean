import Cluster.Matcher
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

namespace Triad.Cylinder.Banks
noncomputable section
open scoped Classical
open Finset
variable {t : ℕ} {w v : Tape t} {c : Color} {i j : Fin t}

abbrev Guard (t : ℕ) := Fin t → Prop
abbrev Receipt := Charge × Color

def pin (r : Fin 27) (j : Fin (t/27)) : Fin t := ⟨27*j.val + r.val,by omega⟩
def line (w : Tape t) (r : Fin 27) : Tape (t/27) := fun j => w (pin r j)
variable {r b : Fin 27} {k l : Fin (t/27)} {A B : Guard t}

theorem pins (e : pin r k = pin b l) : r=b ∧ k=l := by
  have v := congrArg Fin.val e
  dsimp only [pin] at v
  constructor <;> apply Fin.ext <;> omega

theorem taller (e : (pin (t:=t) r k).val < (pin (t:=t) r l).val) : k.val < l.val := by
  dsimp only [pin] at e
  omega

theorem local_step (e : Switch w v c (pin r k)) :
    Switch (line w r) (line v r) c k := by
  refine ⟨e.1,e.2.1,fun j h => e.2.2 _ ?_⟩
  exact fun d => h (pins d).2

theorem other_rows (e : Switch w v c (pin r k)) (h : b≠r) :
    line w b=line v b := by
  funext j
  exact e.2.2 _ (fun d => h (pins d).1)

def clearRow (A : Guard t) (w : Tape t) (r : Fin 27) : Prop :=
  ∀ j ∈ watch (line w r), A (pin r j)

def candidates (A : Guard t) (w : Tape t) := univ.filter (clearRow A w)
def pick (A : Guard t) (w : Tape t) : Fin 27 :=
  if h : (candidates A w).Nonempty then (candidates A w).min' h else 0

theorem possible (p : clearRow A w r) : clearRow A w (pick A w) := by
  have h : (candidates A w).Nonempty := ⟨r, mem_filter.mpr ⟨mem_univ _,p⟩⟩
  rw [pick,dite_eq_left h]
  exact (mem_filter.mp (min'_mem _ h)).2

def shade (w : Tape t) := ∑ r, checksum (line w r)
def outside (t : ℕ) (r : Fin 27) := univ.filter fun i : Fin t => ¬∃ j, pin r j=i
def bill (A : Guard t) (w : Tape t) : Receipt :=
  (shade w, ∑ i ∈ outside t (pick A w), w i)

theorem one_term {ι G : Type} [DecidableEq ι] [AddCommGroup G]
    {S : Finset ι} {f g : ι → G} {x : ι} (h : x∈S) (e : ∀ i, i≠x → f i=g i) :
    (∑ i∈S, f i)=(∑ i∈S, g i) ↔ f x=g x := by
  have t : ∑ i∈S.erase x, f i = ∑ i∈S.erase x, g i :=
    sum_congr rfl fun i m => e i (mem_erase.mp m).1
  rw [← sum_erase_add _ _ h,← sum_erase_add _ g h, t,add_right_inj]

theorem shade_iff (e : Switch w v c (pin r k)) :
    shade w=shade v ↔ checksum (line w r)=checksum (line v r) :=
  one_term (mem_univ _) fun _ h => congrArg checksum (other_rows e h)

theorem guarded (e : Switch w v c i) (d : shade w=shade v) :
    clearRow A w=clearRow A v := by
  funext r
  by_cases z : ∃ k, pin r k=i
  · obtain ⟨k,rfl⟩ := z
    unfold clearRow
    rw [watch_stable (local_step e) ((shade_iff e).mp d)]
  have l : line w r=line v r := by
    funext j
    exact e.2.2 _ (fun h => z ⟨j,h⟩)
  unfold clearRow
  rw [l]

theorem stable (e : Switch w v c i) (d : shade w=shade v) :
    pick A w=pick A v := by
  have t : candidates A w=candidates A v := by rw [candidates,candidates,guarded e d]
  unfold pick
  simp only [t]

theorem equal_shade (d : bill A w=bill A v) : shade w=shade v := by
  unfold bill at d
  exact (Prod.mk.inj d).1

theorem selected (e : Switch w v c i) (d : bill A w=bill A v) :
    ∃ k, pin (pick A w) k=i := by
  by_contra h
  have g : i∈outside t (pick A w) := mem_filter.mpr ⟨mem_univ _,h⟩
  have p := stable (A:=A) e (equal_shade d)
  have f : (∑ j ∈ outside t (pick A w), w j)=∑ j ∈ outside t (pick A v), v j :=
    by unfold bill at d; exact (Prod.mk.inj d).2
  rw [←p,(one_term g e.2.2)] at f
  rw [e.1,e.2.1] at f
  exact (by decide : ∀ c : Color, c≠up c) c f

theorem conserved (e : Switch w v c (pin (pick A w) k))
    (d : checksum (line w (pick A w))=checksum (line v (pick A w))) :
    bill A w=bill A v := by
  have h := (shade_iff e).mpr d
  unfold bill
  rw [←stable (A:=A) e h,h]
  apply congrArg (Prod.mk (shade v))
  exact sum_congr rfl fun j t => e.2.2 _ (fun h => (mem_filter.mp t).2 ⟨k,h.symm⟩)

def Forward (A : Guard t) (w : Tape t) (c : Color) (i : Fin t) :=
  clearRow A w (pick A w) ∧ ∃ k, i=pin (pick A w) k ∧ L (line w (pick A w)) c k

def Reverse (A : Guard t) (w : Tape t) (c : Color) (i : Fin t) :=
  clearRow A w (pick A w) ∧ ∃ k, i=pin (pick A w) k ∧ R (line w (pick A w)) c k

theorem Forward.color (p : Forward A w c i) : w i=c := by
  obtain ⟨_,j,rfl,h⟩ := p
  exact h.color

theorem Reverse.color (p : Reverse A w c i) : w i=c := by
  obtain ⟨_,j,rfl,h⟩ := p
  exact h.color

theorem Reverse.safe (p : Reverse A w c i) : A i := by
  obtain ⟨r,j,rfl,h⟩ := p
  exact r j (watched_R h)

theorem Forward.unique (p : Forward A w c i) (q : Forward A w c j) : i=j := by
  obtain ⟨_,l,rfl,h⟩ := p
  obtain ⟨_,k,rfl,b⟩ := q
  exact congrArg _ (h.unique b)

theorem Reverse.unique (p : Reverse A w c i) (q : Reverse A w c j) : i=j := by
  obtain ⟨_,l,rfl,h⟩ := p
  obtain ⟨_,k,rfl,b⟩ := q
  exact congrArg _ (h.unique b)

theorem belongs : (∃ i, Forward A w c i) ↔ ∃ i, Reverse A w c i := by
  constructor
  · rintro ⟨_,h,k,rfl,g⟩
    obtain ⟨v,q⟩ := exists_iff.mp ⟨k,g⟩
    exact ⟨_,h,v,rfl,q⟩
  rintro ⟨_,h,k,rfl,g⟩
  obtain ⟨v,q⟩ := exists_iff.mpr ⟨k,g⟩
  exact ⟨_,h,v,rfl,q⟩

theorem paid (e : Switch w v c i) (h : Forward A w c i) : bill A w=bill A v := by
  obtain ⟨_,j,rfl,g⟩ := h
  exact conserved e (Cylinder.paid (local_step e) g)

theorem invert (e : Switch w v c i) : Forward A w c i ↔ Reverse A v (up c) i := by
  constructor
  · intro h
    have d : shade w=shade v := equal_shade (paid e h)
    obtain ⟨a,k,rfl,g⟩ := h
    unfold Reverse
    rw [←stable (A:=A) e d,←guarded (A:=A) e d]
    exact ⟨a,k,rfl,(chosen (local_step e)).mp g⟩
  rintro ⟨a,k,rfl,g⟩
  have y := (chosen (local_step e)).mpr g
  have d := (shade_iff e).mpr (Cylinder.paid (local_step e) y)
  unfold Forward
  rw [stable (A:=A) e d,guarded (A:=A) e d]
  exact ⟨a,k,rfl,y⟩

theorem punctual (e : Switch w v c i) (a : Reverse A v (up c) j) (d : j.val < i.val)
    (u : bill A w=bill A v) : ∃ k, Forward A w c k ∧ k.val < i.val := by
  obtain ⟨l,rfl⟩ := selected e u
  have h : shade w=shade v := equal_shade u
  unfold Reverse at a
  rw [←stable (A:=A) e h,←guarded (A:=A) e h] at a
  obtain ⟨z,k,rfl,g⟩ := a
  obtain ⟨f,p,r⟩ := timely (local_step e) g (taller d) ((shade_iff e).mp h)
  refine ⟨_,⟨z,f,rfl,p⟩,?_⟩
  dsimp only [pin]
  omega

-- Opening more sites can only move the first available row to the left.
-- The rows after a clear witness never take part in that choice.
def sturdy (A : Guard t) (w : Tape t) (c : Color) : Prop :=
  ∃ r, clearRow A w r ∧ ∀ b ≤ r, line w b ∉ loss (t/27) c

theorem pick_le (a : clearRow A w r) : pick A w ≤ r := by
  have m : r ∈ candidates A w := mem_filter.mpr ⟨mem_univ _,a⟩
  rw [pick,dite_eq_left (show (candidates A w).Nonempty from ⟨r,m⟩)]
  exact min'_le _ _ m

theorem robust (h : sturdy A w c) : ∃ i, Forward A w c i := by
  obtain ⟨r,a,m⟩ := h
  obtain ⟨k,d⟩ := not_not.mp (mt loss_iff.mpr (m _ (pick_le a)))
  exact ⟨_,possible a,k,rfl,d⟩

theorem sturdy.widen (h : sturdy A w c) (u : ∀ i, A i → B i) : sturdy B w c := by
  obtain ⟨r,a,m⟩ := h
  exact ⟨r,fun i t => u _ (a i t),m⟩

end
end Triad.Cylinder.Banks
