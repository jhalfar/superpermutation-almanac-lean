import Cluster.Tile

/-! Repeated independent trials. Two trits ensure that a one-site
edit preserving the total code stays in the selected trial. -/
namespace Triad.Cylinder
noncomputable section
open scoped Classical
open Finset
variable {s r : ℕ} [NeZero s] [NeZero r] {I C : Type}
namespace Tile
variable (T : Tile s I C) {x y : Fin r × I → Color}

def sheet (x : Fin r × I → Color) (j : Fin r) : I → Color := fun i => x (j,i)
def flags (x : Fin r × I → Color) (j : Fin r) := T.ok (sheet x j)
def pick (f : Fin r → Prop) : Fin r := if h : ∃ j, f j then h.choose else 0
def win (x : Fin r × I → Color) := pick (T.flags x)
def someWin (x : Fin r × I → Color) := ∃ j, T.flags x j
def localize (x : Fin r × I → Color) : Fin s → Fin r × I :=
  fun i => (T.win x,T.atSite (sheet x (T.win x)) i)

theorem localized (x : Fin r × I → Color) : Function.Injective (T.localize x) := by
  intro i j e
  exact (T.atSite _).injective (congrArg Prod.snd e)

theorem winning (a : T.someWin x) : T.ok (sheet x (T.win x)) := by
  have u : ∃ j, T.flags x j := a
  rw [win,pick,dite_eq_left u]
  exact u.choose_spec

theorem lit (a : T.someWin x) : valid (x ∘ T.localize x) :=
  T.read _ (T.winning a)

theorem away (d : ∀ i, i ∉ Set.range (T.localize x) → x i=y i) {j : Fin r}
    (n : j≠T.win x) : sheet x j=sheet y j := by
  funext i
  exact d _ fun ⟨k,e⟩ => n (congrArg Prod.fst e.symm)

theorem inner (d : ∀ i, i ∉ Set.range (T.localize x) → x i=y i)
    (i : I) (n : i∉Set.range (T.atSite (sheet x (T.win x)))) :
    sheet x (T.win x) i=sheet y (T.win x) i :=
  d _ fun ⟨k,e⟩ => n ⟨k,congrArg Prod.snd e⟩

omit [NeZero r] in
theorem sheet_away {i : I} {j k : Fin r} (a : one x y (j,i)) (d : k≠j) : sheet x k=sheet y k :=
  funext fun l => a.2 (k,l) fun e => d (congrArg Prod.fst e)

omit [NeZero r] in
theorem sheet_one {i : I} {j : Fin r} (a : one x y (j,i)) : one (sheet x j) (sheet y j) i :=
  ⟨a.1,fun k n => a.2 (j,k) fun e => n (congrArg Prod.snd e)⟩

def indicator (p : Prop) : Color := if p then 1 else 0

theorem flag_eq (p q : Prop) : indicator p=indicator q → (p↔q) := by
  by_cases a : p <;> by_cases b : q <;> simp [indicator,a,b]

theorem single {A G : Type} [Fintype A] [AddCommGroup G] {f g : A → G} {j : A}
    (e : ∑ k, f k=∑ k, g k) (p : ∀ i, i≠j → f i=g i) : f j=g j := by
  rw [←add_sum_erase _ _ (mem_univ j),←add_sum_erase _ g (mem_univ j)] at e
  have t : ∑ k ∈ univ.erase j, f k = ∑ k ∈ univ.erase j, g k :=
    sum_congr rfl fun _ m => p _ (mem_erase.mp m).1
  rw [t] at e
  exact add_right_cancel e

variable [AddCommGroup C] [Fintype I]

def outside (x : Fin r × I → Color) (j : Fin r) : Color :=
  if j=T.win x then 0 else ∑ i, sheet x j i

def check (x : Fin r × I → Color) : C × Color × Color :=
  (∑ j, T.ink (sheet x j), ∑ j, indicator (T.flags x j), ∑ j, T.outside x j)

theorem steady (p : T.someWin x) (q : valid (y ∘ T.localize x))
    (d : ∀ i, i ∉ Set.range (T.localize x) → x i=y i) :
    T.someWin y ∧ T.localize y=T.localize x ∧ T.check y=T.check x := by
  obtain ⟨a,b,c⟩ := T.stay _ (sheet y (T.win x)) (T.winning p) q (T.inner d)
  have f : T.flags x=T.flags y := by
    funext j
    by_cases h : j=T.win x
    · exact propext (h ▸ iff_of_true (T.winning p) a)
    rw [flags,flags,T.away d h]
  have e : T.win y=T.win x := congrArg pick f.symm
  refine ⟨⟨T.win x,a⟩,by funext i; simp only [localize,e,b],?_⟩
  simp only [check,f,Prod.mk.injEq,true_and]
  constructor
  · apply sum_congr rfl
    intro j _
    by_cases h : j=T.win x
    · rw [h];exact c
    rw [T.away d h]
  apply sum_congr rfl
  intro j _
  by_cases h : j=T.win x
  · simp [outside,e,h]
  rw [outside,outside,e,T.away d h]

theorem protected_step (p : T.someWin x) (q : T.someWin y) {j : Fin r} {i : I}
    (d : one x y (j,i)) (u : T.check x=T.check y) :
    T.localize x=T.localize y ∧ (j,i)∈Set.range (T.localize x) := by
  simp only [check,Prod.mk.injEq] at u
  have f : T.flags x=T.flags y := by
    funext k
    by_cases h : k=j
    · subst k
      apply propext
      apply flag_eq
      exact single u.2.1 fun l v => by rw [flags,flags,sheet_away d v]
    rw [flags,flags,sheet_away d h]
  have e : T.win x=T.win y := congrArg pick f
  have t := sheet_one d
  have w : j=T.win x := by
    by_contra z
    have v : T.outside x j=T.outside y j :=
      single u.2.2 fun k n => by rw [outside,outside,e,sheet_away d n]
    rw [outside,outside,←e,ite_eq_right z,ite_eq_right z] at v
    exact t.1 (single v t.2)
  have g : T.ink (sheet x j)=T.ink (sheet y j) :=
    single u.1 fun k n => by rw [sheet_away d n]
  obtain ⟨l,k,a⟩ := T.lock _ _ _ (w.symm ▸ T.winning p) ((w.trans e).symm ▸ T.winning q) t g
  exact ⟨by funext h; simp only [localize,←e,←w,l],k,by rw [localize,←w,a]⟩

def trials (r : ℕ) [NeZero r] : Tile s (Fin r × I) (C × Color × Color) where
  ok := T.someWin
  atSite x := ⟨T.localize x,T.localized x⟩
  ink := T.check
  read _ p := T.lit p
  stay _ _ p q d := (T.steady p q d).imp_right fun ⟨f,g⟩ => ⟨Function.Embedding.ext (congrFun f),g⟩
  lock _ _ _ p q d t := (T.protected_step p q d t).imp_left fun f => Function.Embedding.ext (congrFun f)

theorem missed_many (r : ℕ) [NeZero r] : (T.trials r).lost.card ≤ T.lost.card^r := by
  let f (x : ↥(T.trials r).lost) (j : Fin r) : ↥T.lost :=
    ⟨sheet x.val j,mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp x.property).2 ⟨j,e⟩⟩⟩
  have v : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext a
    exact congrFun (congrArg Subtype.val (congrFun e a.1)) a.2
  simpa only [Fintype.card_pi_const,Fintype.card_coe] using Fintype.card_le_of_injective f v

end Tile

theorem once (a b k : ℕ) : b^(k+1)+(k+1)*a*b^k ≤ (b+a)^(k+1) := by
  induction k
  · simp
  rename_i n ih
  have p := Nat.mul_le_mul_right (b+a) ih
  rw [←pow_succ] at p
  refine le_trans ?_ p
  have q := Nat.zero_le ((n+1)*a^2*b^n)
  simp only [pow_succ] at *
  nlinarith only [q]

theorem amplify (a b d : ℕ) (pos : 0<d) (h : b+a ≤ d*a) (r m : ℕ) (v : d*m≤r) :
    b^r*2^m ≤ (b+a)^r := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le v
  have t : b^d*2 ≤ (b+a)^d := by
    cases d
    · omega
    rename_i k
    have e : b≤(k+1)*a := by omega
    have p := Nat.mul_le_mul_right (b^k) e
    rw [←pow_succ'] at p
    have q := once a b k
    omega
  rw [pow_add,pow_add,pow_mul,pow_mul, mul_right_comm,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left (by omega) _)

end
end Triad.Cylinder
