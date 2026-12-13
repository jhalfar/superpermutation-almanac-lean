import Sharp.Locator
import Quantitative.FiniteRoles

open Finset CoefficientTwoPrecision.FiniteRoles

namespace TwoErasures

open Deletion

variable {M k R : ℕ} {β : Type}

structure Shape (M k R : ℕ) (q : Fin k → ℕ) : Prop where
  size : 64 ≤ R
  width : 4*R ≤ M
  zero : ∀ i, i.val=0 → q i=0
  cut : ∀ i, 0 < i.val → R ≤ q i ∧ q i+R ≤ M
  gap : ∀ i j, i < j → q i+10 ≤ q j
  safe : ∀ i j, 0 < i.val → i < j → Secure (q i) (q j)
  dense : ∀ c : ℕ, R ≤ c+2 → c+R ≤ M+2 → ∀ u v : Role k,
    ∃ i : Fin k, 0 < i.val ∧ some i≠u ∧ some i≠v ∧ q i+4 ≤ c+R ∧ c+4 ≤ q i+R

variable {q z : Fin k → ℕ}

theorem Shape.lt (h : Shape M k R q) (i : Fin k) : q i < M := by
  have := h.size
  have := h.width
  by_cases e : i.val=0
  · have := h.zero i e
    omega
  have := h.cut i (by omega)
  omega

theorem Shape.mono (h : Shape M k R q) : StrictMono q := by
  intro i j ij
  have := h.gap i j ij
  omega

theorem exact_zero {x : ℤ} (e : (x:ZMod M)=0) (b : -(M:ℤ) < x) (c : x < M) : x=0 := by
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e) (abs_lt.mpr ⟨b,c⟩)

theorem Shape.clear (h : Shape M k R q) (i : Fin k) (p : 0 < i.val)
    {x : ℤ} (lo : -(R:ℤ) < x) (hi : x < R) (e : (q i:ZMod M)=↑x) : False := by
  obtain ⟨a,b⟩ := h.cut i p
  have u : ((↑(q i)-x : ℤ) : ZMod M)=0 := by push_cast; rw [e,sub_self]
  have := exact_zero u (by omega) (by omega)
  omega

structure Meeting (M : ℕ) (q z : Fin k → ℕ) (F G : Role k ≃ β) (p t : Vec k)
    (d : ZMod M) : Prop where
  lp : ∀ i, 0 ≤ p i ∧ p i≤1
  lt : ∀ i, 0 ≤ t i ∧ t i≤1
  eq : ∀ i j, Matches F G i j → (q i:ZMod M)+↑(p i)=↑(z j)+↑(t j)+d

variable {F G : Role k ≃ β} {p t : Vec k} {d : ZMod M}

theorem Meeting.center (e : Meeting M q z F G p t d)
    (a : Shape M k R q) (b : Shape M k R z) (hk : 0 < k)
    (c : ℕ) (hc : R ≤ c+2) (hm : c+R ≤ M+2) (eq : (c:ZMod M)=d) : False := by
  let y : Fin k := ⟨0,hk⟩
  obtain ⟨i,pos,ne,ny,lo,hi⟩ := a.dense c hc hm (F.symm (G none)) (F.symm (G (some y)))
  obtain ⟨j,hj⟩ := G.surjective (F (some i))
  have h : some i=F.symm (G j) := by rw [hj,F.symm_apply_apply]
  cases j
  · exact ne h
  rename_i j
  have nz : 0 < j.val := by
    have q : j≠y := fun e => ny (e ▸ h)
    dsimp [y] at q
    exact Nat.pos_of_ne_zero (fun e => q (Fin.ext e))
  have be := e.eq i j hj.symm
  have left := e.lp i
  have right := e.lt j
  apply b.clear j nz (x:=(q i:ℤ)+p i-t j-c) (by omega) (by omega)
  push_cast
  rw [eq,be]
  ring

theorem Shape.upper (h : Shape M k R q) (i) : q i+R ≤ M := by
  by_cases e : i.val=0
  · have := h.width
    rw [h.zero i e]
    omega
  exact (h.cut i (by omega)).2

structure LineUp (q z : Fin k → ℕ) (F G : Role k ≃ β) (p t : Vec k) (v : ℤ)
    (M R : ℕ) : Prop where
  a : Shape M k R q
  b : Shape M k R z
  lp : ∀ i, 0 ≤ p i ∧ p i≤1
  lt : ∀ i, 0 ≤ t i ∧ t i≤1
  small : |v|+2<(R:ℤ)
  eq : ∀ i j, Matches F G i j → (q i:ℤ)+p i=↑(z j)+t j+v

theorem Meeting.unroll (e : Meeting M q z F G p t d)
    (a : Shape M k R q) (b : Shape M k R z) (hk : 0 < k) :
    ∃ v, LineUp q z F G p t v M R := by
  have pos : 0 < M := by have := a.size; have := a.width; omega
  let _ : NeZero M := ⟨pos.ne'⟩
  have av : ∃ v : ℤ, (v:ZMod M)=d ∧ |v|+2<(R:ℤ) := by
    have dl := d.val_lt
    by_cases small : d.val+2 < R
    · exact ⟨d.val,by simp,by rw [abs_of_nonneg (by positivity)]; omega⟩
    have n : ¬d.val+R ≤ M+2 := fun h => e.center a b hk d.val (by omega) h (ZMod.natCast_zmod_val d)
    refine ⟨(d.val:ℤ)-M,by simp,?_⟩
    rw [abs_of_neg (by omega)]
    omega
  obtain ⟨v,hv,sv⟩ := av
  refine ⟨v,a,b,e.lp,e.lt,sv,?_⟩
  intro i j m
  have eq : (((q i:ℤ)+p i-(↑(z j)+t j+v) : ℤ) : ZMod M)=0 := by
    push_cast
    rw [hv,e.eq i j m,sub_self]
  have hi := a.upper i
  have hj := b.upper j
  have bp := e.lp i
  have bt := e.lt j
  have bi := abs_le.mp (le_refl |v|)
  exact sub_eq_zero.mp (exact_zero eq (by omega) (by omega))

variable {v : ℤ}

theorem LineUp.mark (h : LineUp q z F G p t v M R) (i j) (m : Matches F G i j) :
    i.val=0 ↔ j.val=0 := by
  have eq := h.eq i j m
  have bp := h.lp i
  have bt := h.lt j
  have s := h.small
  have bi := abs_le.mp (le_refl |v|)
  constructor
  · intro l
    by_contra r
    have := h.a.zero i l
    have := h.b.cut j (by omega)
    omega
  · intro l
    by_contra r
    have := h.b.zero j l
    have := h.a.cut i (by omega)
    omega

theorem LineUp.order (h : LineUp q z F G p t v M R) {i j a b : Fin k}
    (m : Matches F G i j) (n : Matches F G a b) : i < a ↔ j < b := by
  have e := h.eq i j m
  have f := h.eq a b n
  have pi := h.lp i
  have pa := h.lp a
  have tj := h.lt j
  have tb := h.lt b
  constructor
  · intro l
    have g := h.a.gap i a l
    by_contra! r
    have := h.b.mono.monotone r
    omega
  · intro l
    have g := h.b.gap j b l
    by_contra! r
    have := h.a.mono.monotone r
    omega

theorem LineUp.shift (h : LineUp q z F G p t v M R) {i j : Fin k}
    (m : Matches F G i j) (zero : i.val=0) : |v|≤1 := by
  have e := h.eq i j m
  have pi := h.lp i
  have tj := h.lt j
  rw [h.a.zero i zero,h.b.zero j ((h.mark i j m).mp zero)] at e
  rw [abs_le]
  omega

theorem LineUp.close (h : LineUp q z F G p t v M R) (small : |v|≤1)
    {i j : Fin k} (m : Matches F G i j) : Close (q i) (z j) := by
  have e := h.eq i j m
  have pi := h.lp i
  have tj := h.lt j
  have bound := abs_le.mp small
  unfold Close
  omega

theorem LineUp.self (h : LineUp q q F G p t v M R) (small : |v|≤1)
    {i j : Fin k} (m : Matches F G i j) : i=j := by
  have c := h.close small m
  unfold Close at c
  rcases lt_trichotomy i j with l|l|l
  · have := h.a.gap _ _ l
    omega
  · exact l
  · have := h.a.gap _ _ l
    omega

theorem rank_le {f : Fin k → Fin k → Prop} (total : ∀ i, ∃ j, f i j)
    (strict : ∀ i j a b, f i j → f a b → i < a → j < b)
    (i j : Fin k) (e : f i j) : i ≤ j := by
  suffices hh : ∀ x : ℕ, ∀ i j, f i j → x ≤ i.val → x ≤ j.val from hh i.val i j e le_rfl
  intro x
  induction x
  · exact fun _ _ _ _ => Nat.zero_le _
  rename_i x ih
  intro u w a b
  let y : Fin k := ⟨x,by omega⟩
  obtain ⟨z,hz⟩ := total y
  have l := ih y z hz (by exact le_refl x)
  have r := strict y z u w hz a (by exact b)
  omega
end TwoErasures
