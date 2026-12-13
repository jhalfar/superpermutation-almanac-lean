import Sharp.Ink

open Finset
namespace TwoErasures

variable {t d h s D : ℕ}

def left (i : Fin s) : Fin (2*s) := ⟨2*i.val,by omega⟩

def right (i : Fin s) : Fin (2*s) := ⟨2*i.val+1,by omega⟩

@[simp] theorem ll (i j : Fin s) : left i=left j ↔ i=j := by
  simp only [left,Fin.mk.injEq]
  omega

@[simp] theorem rr (i j : Fin s) : right i=right j ↔ i=j := by
  simp only [right,Fin.mk.injEq]
  omega

@[simp] theorem lr (i j : Fin s) : left i≠right j := by
  simp only [left,right,ne_eq,Fin.mk.injEq]
  omega

@[simp] theorem rl (i j : Fin s) : right i≠left j := Ne.symm (lr j i)

theorem splitIndex (i : Fin (2*s)) : (∃ j : Fin s, i=left j) ∨ ∃ j : Fin s, i=right j := by
  let j : Fin s := ⟨i.val/2,by omega⟩
  have e : i.val = 2*j.val ∨ i.val=2*j.val+1 := by dsimp [j]; omega
  exact e.imp (fun a => ⟨j,Fin.ext a⟩) (fun b => ⟨j,Fin.ext b⟩)

def tint (p : 0<h) (c : s≤h^(t*d)) (cap : D<h^((t+2)*d))
    (g : Vec (2*s)) : Ink t d h := paint (furnish p c cap) (g ∘ left) (g ∘ right)

theorem twin (p : 0<h) (c : s≤h^(t*d)) (cap : D<h^((t+2)*d))
    {g z : Vec (2*s)} (vg : Valid D g) (vz : Valid D z)
    (e : tint p c cap g=tint p c cap z)
    {x y a b : Fin s} {u : ℤ} (ab : Next a b)
    (m : Move (g ∘ left) (z ∘ left) x a u)
    (n : Move (z ∘ right) (g ∘ right) y b u) : g=z := by
  obtain ⟨f,w⟩ := decode (furnish p c cap) (fun i => vg (left i)) (fun i => vz (left i))
    m n (address_near p c ab) e
  funext i
  rcases splitIndex i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrFun f j
  · exact congrFun w.symm j

def err {k : ℕ} (x i : Fin k) : ℤ := if i=x then 1 else 0

def Exchange {k : ℕ} (g z : Vec k) (x y : Fin k) :=
  ∀ i, z i-g i = err x i-err y i

def Mix (g z : Vec (2*s)) (x y a b : Fin s) (u : ℤ) :=
  ∀ i, z i-g i = err (left x) i-err (right y) i +
    u*(err (left a) i-err (right b) i)

variable (p : 0<h) (c : s≤h^(t*d)) (cap : D<h^((t+2)*d))
  {g z : Vec (2*s)} (vg : Valid D g) (vz : Valid D z)
  (eq : tint p c cap g=tint p c cap z)

include vg vz eq in

theorem recover_mix {x y a b : Fin s} {u : ℤ} (ab : Next a b)
    (diff : Mix g z x y a b u) : g=z := by
  refine twin p c cap vg vz eq (x:=x) (y:=y) (u:=u) ab ?_ ?_
  · intro i
    simpa [err,mul_ite] using diff (left i)
  · intro i
    have e := diff (right i)
    simp [err,mul_ite] at e
    simp only [Function.comp_apply]
    omega
include vg vz eq in

theorem recover_even {x y : Fin s} (diff : Exchange g z (left x) (left y)) : g=z := by
  refine twin p c cap vg vz eq (x:=x) (y:=y) (u:=-1) (a:=y) (b:=y) (Or.inl rfl) ?_ ?_
  · intro i
    simpa [err,sub_eq_add_neg,apply_ite Neg.neg] using diff (left i)
  · intro i
    have e := diff (right i)
    simp [err] at e
    simp only [Function.comp_apply,sub_eq_zero.mp e,sub_self]
    split <;> decide
include vg vz eq in

theorem recover_odd {x y : Fin s} (diff : Exchange g z (right x) (right y)) : g=z := by
  refine twin p c cap vg vz eq (x:=x) (y:=y) (u:=-1) (a:=x) (b:=x) (Or.inl rfl) ?_ ?_
  · intro i
    have e := diff (left i)
    simp [err] at e
    simp only [Function.comp_apply,sub_eq_zero.mp e,sub_self]
    split <;> decide
  · intro i
    have e := diff (right i)
    simp [err] at e
    simp only [Function.comp_apply]
    split_ifs at * <;> omega
include vg vz eq in

theorem recover_single {x y : Fin (2*s)} (diff : Exchange g z x y) : g=z := by
  rcases splitIndex x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases splitIndex y with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact recover_even p c cap vg vz eq diff
  · apply recover_mix p c cap vg vz eq (x:=i) (y:=j) (u:=0) (a:=i) (b:=i) (Or.inl rfl)
    simpa [Mix,Exchange] using diff
  · symm
    apply recover_mix p c cap vz vg eq.symm (x:=j) (y:=i) (u:=0) (a:=i) (b:=i) (Or.inl rfl)
    intro l
    have := diff l
    omega
  · exact recover_odd p c cap vg vz eq diff

def Detected (s D : ℕ) {α : Type} (f : Vec (2*s) → α) : Prop :=
  ∀ g z, Valid D g → Valid D z → f g=f z →
    ((∀ x y, Exchange g z x y → g=z) ∧ (∀ x y a b u, Next a b → Mix g z x y a b u → g=z))

theorem coloring (p : 0<h) (c : s≤h^(t*d)) (cap : D<h^((t+2)*d)) :
    ∃ (C : Type) (_ : Fintype C) (f : Vec (2*s) → C),
      Fintype.card C ≤ budget t d 1 * h^((d+2)*(t+2)) ∧ Detected s D f := by
  refine ⟨Ink t d h,inferInstance,tint p c cap,ink_bound t d h p,?_⟩
  intro g z vg vz eq
  exact ⟨fun _ _ => recover_single p c cap vg vz eq,
    fun _ _ _ _ _ => recover_mix p c cap vg vz eq⟩
#print axioms TwoErasures.coloring
end TwoErasures
