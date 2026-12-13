import Sharp.Move

open Finset
namespace TwoErasures

variable {d s T : ℕ}

abbrev Points (s d : ℕ) := Fin s → Vec d
abbrev Path (d : ℕ) := ℤ → Vec d

def turn (j : Fin T) (_ : Fin s) (z : ℤ) := ramp j z
def line (j : Fin T) (P : Points s d) (N : Path d) (l : Fin d) (i : Fin s) (z : ℤ) :=
  head (P i) (N z) (ramp j z) l
def quad (j : Fin T) (P : Points s d) (N : Path d) (i : Fin s) (z : ℤ) :=
  tail (P i) (N z) (ramp j z)
def center (j : Fin T) (P : Points s d) (N : Path d) (a b : Vec d) (i : Fin s) (z : ℤ) :=
  kernel a b (P i) (N z) (ramp j z)

theorem agg_center (j : Fin T) (P : Points s d) (N : Path d) (a b : Vec d) (g : Vec s) :
    agg (center j P N a b) g = agg (quad j P N) g -
      2*inner a (fun l => agg (line j P N l) g) +
      (4*(square a-square (b-a)))*agg (turn j) g := by
  simp only [agg,center,kernel,quad,inner,line,turn,sum_add_distrib,sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]

def lineChange (j : Fin T) (P : Points s d) (N : Path d) (g h : Vec s) : Vec d :=
  fun l => change (line j P N l) g h

theorem change_center (j : Fin T) (P : Points s d) (N : Path d) (a b : Vec d) (g h : Vec s)
    (counter : change (turn j) g h = 0) :
    change (center j P N a b) g h = change (quad j P N) g h - 2*inner a (lineChange j P N g h) := by
  unfold change at counter ⊢
  rw [agg_center,agg_center,sub_eq_zero.mp counter]
  simp only [inner,lineChange,change,mul_sub,sum_sub_distrib]
  ring

structure Exact (j : Fin T) (P Q : Points s d) (N : Path d) (g h v w : Vec s) : Prop where
  left : change (turn j) g h = 0
  right : change (turn j) v w = 0
  vectors : ∀ l, lineChange j P N g h l + lineChange j Q 0 v w l = 0
  squares : change (quad j P N) g h + change (quad j Q 0) v w = 0

variable {j : Fin T} {P Q : Points s d} {N : Path d} {g h v w : Vec s}

theorem Exact.centered (r : Exact j P Q N g h v w) (a b : Vec d) :
    change (center j P N a a) g h + change (center j Q 0 a b) v w = 0 := by
  rw [change_center _ _ _ _ _ _ _ r.left,change_center _ _ _ _ _ _ _ r.right]
  have i : inner a (lineChange j P N g h)+inner a (lineChange j Q 0 v w) = 0 := by
    simp [inner,←sum_add_distrib,←mul_add,r.vectors]
  linarith only [i,r.squares]

variable {x a y b : Fin s} {u : ℤ}

theorem evenDelta (m : Move g h x a u)
    (step : ramp j (g x+1)=ramp j (g x)+1)
    (noise : x≠a → ∀ i, |N (h x) i - N (g x) i| ≤ 1) (P : Points s d) :
    0 ≤ change (center j P N (P a) (P a)) g h ∧
    (change (center j P N (P a) (P a)) g h = 0 → P x=P a) := by
  rw [m.observed _ (fun z => kernel_self _ _ _)]
  by_cases e : x=a
  · simp [e,center,kernel_self]
  · exact kernel_even _ _ _ _ _ _ (by rw [m.step e,step]) (noise e)

theorem oddDelta {q : ℕ} (m : Move v w y b u)
    (step : ramp j (v y+1)=ramp j (v y)+1)
    (close : ∀ i, 2*|Q b i-P a i| < q)
    (res : ∀ i, (q:ℤ) ∣ Q y i-Q b i) :
    0 ≤ change (center j Q 0 (P a) (Q b)) v w ∧
    (change (center j Q 0 (P a) (Q b)) v w = 0 → Q y=Q b) := by
  rw [m.observed _ (fun z => kernel_zero _ _ _)]
  by_cases e : y=b
  · simp [e,center,kernel_zero]
  · exact kernel_odd _ _ _ _ _ (by rw [m.step e,step]) close res

theorem Exact.detect {q : ℕ} (r : Exact j P Q N g h v w)
    (m : Move g h x a u) (n : Move v w y b u)
    (first : ramp j (g x+1)=ramp j (g x)+1)
    (second : ramp j (v y+1)=ramp j (v y)+1)
    (noise : x≠a → ∀ i, |N (h x) i - N (g x) i| ≤ 1)
    (close : ∀ i, 2*|Q b i-P a i| < q)
    (res : ∀ i, (q:ℤ) ∣ Q y i-Q b i) :
    P x=P a ∧ Q y=Q b := by
  obtain ⟨le,eq⟩ := evenDelta m first noise P
  obtain ⟨le',eq'⟩ := oddDelta n second close res
  have e := r.centered (P a) (Q b)
  exact ⟨eq (by linarith),eq' (by linarith)⟩

theorem Move.alone (m : Move g h a a u) (f : Fin s → ℤ → ℤ) :
    change f g h = f a (h a) - f a (g a) := by
  unfold change agg
  rw [←sum_sub_distrib]
  refine sum_eq_single a ?_ (by simp)
  intro i _ ne
  rw [m.stay ne ne,sub_self]

theorem Exact.recover (r : Exact j P Q N g h v w)
    (m : Move g h a a u) (n : Move v w b b u) :
    N (h a) = N (g a) := by
  have e := sub_eq_zero.mp ((m.alone (turn j)).symm.trans r.left)
  have e' := sub_eq_zero.mp ((n.alone (turn j)).symm.trans r.right)
  simp only [turn] at e e'
  funext l
  have t := r.vectors l
  unfold lineChange at t
  rw [m.alone,n.alone] at t
  simp only [line,head,e,e',Pi.zero_apply] at t
  linarith
end TwoErasures
