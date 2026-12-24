-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.FirstLaw

/-! The probability of the three possible colors is the same, even
after requiring that the first qualifying gap be unmasked. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

def ink (S : Finset (Fin g)) (l : Block s) (c : Color) : Field g s → Prop :=
  first S (Qualifies l) (Solid l c)
def painted (S : Finset (Fin g)) (l : Block s) (x : Field g s) :=
  ∃ c∈(univ : Finset Color), ink S l c x

variable {S : Finset (Fin g)} {l : Block s} {c b : Color} {x : Field g s}

theorem ink.single (h : ink S l c x) (q : ink S l b x) : c=b := by
  obtain ⟨i,u,p,e⟩ := h
  obtain ⟨j,v,w,t⟩ := q
  obtain rfl := same_first u v p.yes w.yes e t
  exact p.unique w

theorem ink.depends (S : Finset (Fin g)) (l : Block s) (c : Color) :
    Uses S (ink S l c) := first_depends _ _ _

variable {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}
namespace IID
variable (a : IID (r.cell s (k+3)) μ)
include a

theorem ink_prob (S : Finset (Fin g)) (l : Block s) (c : Color) :
    μ.prob (ink S l c)=r.pairMass l*trials μ S (Qualifies l) := by
  rw [ink,a.first_law S (fun _ q => q.yes),r.solid_mass]

theorem painted_prob (S : Finset (Fin g)) (l : Block s) :
    μ.prob (painted S l)=3*r.pairMass l*trials μ S (Qualifies l) := by
  unfold painted
  rw [union_exact μ _ (ink S l) (fun _ _ _ _ _ u v => u.single v)]
  simp only [a.ink_prob,sum_const,nsmul_eq_mul,card_univ,Color,Fintype.card_fin,
    Nat.cast_ofNat,mul_assoc]

theorem ink_upper (S : Finset (Fin g)) (l : Block s) (c : Color) :
    μ.prob (ink S l c)≤1/3 := by
  have h := μ.prob_le (painted S l)
  rw [a.painted_prob] at h
  rw [a.ink_prob]
  linarith

theorem blank (S : Finset (Fin g)) (l : Block s) :
    μ.prob (fun x => ¬painted S l x)≤
      (1-(r.cell s (k+3)).prob (Qualifies l))^S.card+3*r.z := by
  rw [μ.complement,a.painted_prob]
  have h := mul_le_mul_of_nonneg_right (r.qualifies_upper (k+3) l)
    (trials_pos μ S (Qualifies l))
  let d := (1-(r.cell s (k+3)).prob (Qualifies l))^S.card
  have e : (1-d)*(1-r.z)^3≤3*r.pairMass l*trials μ S (Qualifies l) := by
    rw [mul_right_comm] at h
    rw [a.any_law] at h
    exact h
  have dn : 0≤d := pow_nonneg (sub_nonneg.mpr (Lottery.prob_le _ _)) _
  have z0 := r.outside
  have z1 := r.less
  have c : (1-r.z)^3≤1 := pow_le_one₀ (by linarith) (by linarith)
  have b : 1-3*r.z≤(1-r.z)^3 := by
    linarith [mul_nonneg (sq_nonneg r.z) (show 0≤3-r.z by linarith)]
  change _≤d+_
  linarith only [b,e,mul_le_mul_of_nonneg_left c dn]

end IID

-- Dropping the isolation requirement leaves the color of a qualifying pair unchanged.
def mark (d : Bool) (S : Finset (Fin g)) (l : Block s) (c : Color) : Field g s → Prop :=
  first S (Qualifies l) (scan d (request l c))

variable {v : Cell s} {d : Bool}

theorem shade_of_scan (h : scan d (request l c) v) :
    (∃ x y, tags v=[x,y] ∧ Fits id l x y ∧ down (x l.level)=c) ∧ (d=true → others v=0) := by
  obtain ⟨⟨x,y,e,⟨m,u⟩,n,f⟩,a⟩ := (scanned _ _ _ _).mp h
  exact ⟨⟨x,y,e,⟨m,n,by simp only [id,u,f]⟩,by simp only [u,down_up]⟩,a⟩

theorem accepts_mark (h : scan d (request l c) v) : Qualifies l v := by
  obtain ⟨x,y,e,f,_⟩ := (shade_of_scan h).1
  exact ⟨x,y,e,f⟩

theorem mark.single {d' : Bool} (h : mark d S l c x) (q : mark d' S l b x) : c=b := by
  obtain ⟨i,u,p,e⟩ := h
  obtain ⟨j,v,w,t⟩ := q
  obtain rfl := same_first u v (accepts_mark p) (accepts_mark w) e t
  obtain ⟨x,y,e,_,d⟩ := (shade_of_scan p).1
  obtain ⟨u,w,o,_,a⟩ := (shade_of_scan w).1
  obtain ⟨t,_⟩ := List.cons.inj (e.symm.trans o)
  exact d.symm.trans (t ▸ a)

theorem mark.depends (d : Bool) (S : Finset (Fin g)) (l : Block s) (c : Color) :
    Uses S (mark d S l c) := first_depends _ _ _

theorem Rates.scan_zero (r : Rates) (P : Pattern s) (p : P.length≤2) :
    (r.cell s 0).prob (scan d P) = 0 := by
  have q : ¬scan d P (spill s) := by
    intro h
    have t : P.length=3 := h.1.length_eq
    omega
  change flag (scan d P (spill s))=0
  exact ite_eq_right q

theorem Rates.color_eq (r : Rates) (k : ℕ) (l : Block s) (c b : Color) :
    (r.cell s k).prob (scan d [Digit l c])=(r.cell s k).prob (scan d [Digit l b]) := by
  induction k
  · rw [r.scan_zero _ (by simp),r.scan_zero _ (by simp)]
  rename_i n ih
  rw [r.scan_cons_step,r.scan_cons_step,digit_mass,digit_mass,ih]

theorem Rates.scan_eq (r : Rates) (k : ℕ) (l : Block s) (c b : Color) :
    (r.cell s k).prob (scan d (request l c))=(r.cell s k).prob (scan d (request l b)) := by
  induction k
  · rw [r.scan_zero _ (by simp [request]),r.scan_zero _ (by simp [request])]
  rename_i n ih
  unfold request at *
  rw [r.scan_cons_step,r.scan_cons_step,digit_mass,digit_mass,r.color_eq _ _ _ (up (up b)),ih]

theorem Rates.shaded (r : Rates) (k : ℕ) (l : Block s) (c : Color) :
    (r.cell s k).prob (Qualifies l) ≤ 3*(r.cell s k).prob (scan false (request l c)) := by
  let E (b : Color) := scan false (request l b)
  let p := r.cell s k
  have e := (p.prob_mono (P:=Qualifies l) (fun _ h => h.inspect)).trans (p.union univ E)
  refine e.trans ?_
  have h (b : Color) : p.prob (E b)=p.prob (E c) := r.scan_eq _ _ _ _
  rw [sum_congr rfl (fun b _ => h b), sum_const,nsmul_eq_mul,card_univ]
  simp [Color,p,E]

namespace IID
variable (a : IID (r.cell s (k+3)) μ)
include a

theorem loose_mark (S : Finset (Fin g)) (l : Block s) (c : Color) :
    1-3*μ.prob (mark false S l c) ≤ (1-(r.cell s (k+3)).prob (Qualifies l))^S.card := by
  rw [mark,a.first_law S (fun _ q => accepts_mark q)]
  have w := mul_le_mul_of_nonneg_right (r.shaded (k+3) l c) (trials_pos μ S (Qualifies l))
  rw [a.any_law] at w
  linarith

theorem tight_mark (S : Finset (Fin g)) (l : Block s) (c : Color) :
    1-3*μ.prob (mark true S l c) ≤ (1-(r.cell s (k+3)).prob (Qualifies l))^S.card + 3*r.z := by
  have w := a.blank S l
  rw [μ.complement,a.painted_prob] at w
  change 1-3*μ.prob (ink S l c) ≤ _
  rw [a.ink_prob]
  linarith

end IID
end
end Barrier.Sampling
