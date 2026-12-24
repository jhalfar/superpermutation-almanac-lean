-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Odds

/-! Count initial admissibility simultaneously with priority using
the marked-order injection, paying only the atypical mass as error. -/
namespace Barrier.Lift
noncomputable section
open Finset Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m c : ℕ}
  {F : Fleet α β} {P : Point α g} {R : Relays β g} {B : Catalogue β g}
  {q C : ℝ} {w : List α → ℝ}

namespace Odds
variable {p : Lottery (Design β g a.length)} (h : Odds F a o p q C w)

def tested (F : Fleet α β) (a : List α) (i : ℕ) (P : Point α g) (z : Design β g a.length) :=
  Started F z.B i P ∧ ∀ m<a.length-1, Leads F z.R (expand P m) i

def roots (p : Lottery (Design β g a.length)) (F : Fleet α β) (a : List α)
    (o : α) (i : ℕ) := p.avg (fun z => ∑ P∈picked F z.R a o z.B i, paid F i P z)

theorem root_sum :
    roots p F a o i=∑ P∈station F a o i g, p.avg (billed F i P (tested F a i P)) := by
  rw [←p.sum (station F a o i g) (fun P => billed F i P (tested F a i P))]
  apply p.congr
  intro z
  have yes {t : Prop} (d : t) : flag t=1 := by simp [flag,d]
  have no {t : Prop} (d : ¬t) : flag t=0 := by simp [flag,d]
  simp only [picked,sum_filter,billed,tested]
  apply sum_congr rfl
  intro P _
  split
  · rename_i h
    exact (congrArg (paid F i P z * ·) (yes h)).trans (mul_one _) |>.symm
  rename_i h
  exact (congrArg (paid F i P z * ·) (no h)).trans (mul_zero _) |>.symm

theorem tests :
    ((a.length-1:ℕ):ℝ)*roots p F a o i=
    ∑ e∈(station F a o i g ×ˢ range (a.length-1)), p.avg (billed F i e.1 (tested F a i e.1)) := by
  simp only [root_sum,sum_product,sum_const,card_range,nsmul_eq_mul,mul_sum]

include h

theorem compare (l : i<F.count) :
    (a.length:ℝ)*(residents F a i).card*(((a.length-1:ℕ):ℝ)*roots p F a o i)≤
      ∑ e∈(orders a o ×ˢ residents F a i),
        (6*C*((phase i:ℝ)+1)^4*q^i+((i:ℝ)+2)*(a.length:ℝ)*(residents F a i).card*w e.1) := by
  rw [tests,mul_sum]
  refine sum_le_sum_of_injOn expandPair (expand_inj h.distinct) ?_ ?_ ?_
  · intro e m
    obtain ⟨_,d,rfl⟩ := mem_image.mp m
    exact expand_maps h.anchor d
  · rintro ⟨P,m⟩ d
    obtain ⟨e,t⟩ := mem_product.mp d
    have k := mem_range.mp t
    refine le_trans (mul_le_mul_of_nonneg_left (p.mono ?_) (by positivity)) (h.root i l P e m k)
    intro z
    exact mul_le_mul_of_nonneg_left (flag_mono (fun r => ⟨r.1,r.2 _ k⟩)) (paid_nonneg z)
  intro e d _
  have := h.positive
  have := h.decay.1
  have := h.harmless _ (mem_product.mp d).1
  positivity

theorem each (l : i<F.count) :
    (a.length:ℝ)*((a.length-1:ℕ):ℝ)*roots p F a o i≤
      (volume a.length:ℝ)*(6*C*((phase i:ℝ)+1)^4*q^i)+
      ((i:ℝ)+2)*(a.length:ℝ)*(residents F a i).card*(∑ D∈orders a o, w D) := by
  have b := h.compare l
  rw [sum_product] at b
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,orders_card h.distinct h.anchor,←mul_sum] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(residents F a i).card by exact_mod_cast h.inhabited i l)
  linarith only [b]

end Odds
end
end Barrier.Lift
