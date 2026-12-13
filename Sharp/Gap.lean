import Sharp.Wide

open Finset

namespace TwoErasures

open CoefficientTwoPrecision.FiniteRoles

variable {M R k : ℕ} {β : Type}

def hop (i : Fin k) : Fin k :=
  if e : i.val+1<k then ⟨i.val+1,e⟩ else ⟨0,by omega⟩

def prev (i : Fin k) : Fin k :=
  if e : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨k-1,by omega⟩

def gaps (M : ℕ) (q : Fin k → ℕ) : Vec k :=
  fun i => (q (hop i) : ℤ)-q i + if i.val+1=k then (M:ℤ) else 0

theorem hop_val (i : Fin k) : ((hop i).val=i.val+1 ∧ i.val+1<k) ∨
    ((hop i).val=0 ∧ i.val+1=k) := by
  unfold hop
  split
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

theorem prev_val (i : Fin k) : ((prev i).val+1=i.val ∧ 0 < i.val) ∨
    ((prev i).val+1=k ∧ i.val=0) := by
  unfold prev
  split
  · left
    change i.val-1+1=i.val ∧ _
    omega
  · right
    change k-1+1=k ∧ _
    omega

@[simp] theorem prev_hop (i : Fin k) : prev (hop i) = i := by
  have := hop_val i
  have := prev_val (hop i)
  omega

@[simp] theorem hop_prev (i : Fin k) : hop (prev i) = i := by
  have := prev_val i
  have := hop_val (prev i)
  omega

theorem prev_adjacent (i : Fin k) : Adjacent i (prev i) := by
  have := prev_val i
  unfold Adjacent
  omega

def turnIndex (k : ℕ) : Fin k ≃ Fin k := ⟨hop,prev,prev_hop,hop_prev⟩

theorem gaps_balanced (M : ℕ) (q z : Fin k → ℕ) : ∑ i, gaps M q i = ∑ i, gaps M z i := by
  have van (x : Fin k → ℕ) : (∑ i, (x (hop i):ℤ))=∑ i, (x i:ℤ) :=
    (turnIndex k).sum_comp (fun i => (x i:ℤ))
  simp only [gaps,sum_add_distrib,sum_sub_distrib,van]
  ring

theorem Shape.of_gaps {q z : Fin k → ℕ} (a : Shape M k R q) (b : Shape M k R z)
    (e : gaps M q=gaps M z) : q=z := by
  funext i
  suffices h : ∀ l, ∀ j : Fin k, j.val=l → q j=z j from h i.val i rfl
  intro l
  induction l
  · intro j f
    rw [a.zero j f,b.zero j f]
  rename_i l ih
  intro j eq
  have u := ih (prev j) (by have := prev_val j; omega)
  have de := congrFun e (prev j)
  simp only [gaps,hop_prev,u] at de
  omega

theorem Shape.blocked {q : Fin k → ℕ} (a : Shape M k R q) (i j : Fin k)
    (mate : j=hop i) :
    ¬∃ l, q i < q l ∧ q l < q j := by
  rintro ⟨l,u,w⟩
  have left := a.mono.lt_iff_lt.mp u
  have right := a.mono.lt_iff_lt.mp w
  subst j
  have := hop_val i
  omega

theorem Shape.good_gaps {q : Fin k → ℕ} (a : Shape M k R q) : Valid (2*R) (gaps M q) := by
  intro i
  have base := a.upper i
  have room (h : q i+2*R ≤ M) : ∃ j, q i < q j ∧ q j < q i+2*R := by
    obtain ⟨j,_,_,_,l,r⟩ := a.dense (q i+R) (by omega) (by omega) none none
    exact ⟨j,by omega,by omega⟩
  unfold gaps
  rcases hop_val i with ⟨eq,lt⟩|⟨eq,last⟩
  · have step := a.gap i (hop i) (by omega)
    rw [ite_eq_right (by omega)]
    refine ⟨by omega,?_⟩
    by_contra! h
    have := a.upper (hop i)
    obtain ⟨j,p,t⟩ := room (by omega)
    exact a.blocked _ _ rfl ⟨j,p,by omega⟩
  · rw [ite_eq_left last,a.zero _ eq]
    refine ⟨by omega,?_⟩
    by_contra! h
    obtain ⟨j,p,_⟩ := room (by omega)
    have := a.mono.lt_iff_lt.mp p
    omega

def progress (x i : Fin k) : ℤ := if x < i then 1 else 0

theorem progress_diff (x i : Fin k) :
    progress x (hop i) - progress x i = err x i - if i.val+1=k then 1 else 0 := by
  have := hop_val i
  unfold progress err
  split_ifs <;> omega

variable {q z : Fin k → ℕ} {F G : Role k ≃ β} {v : ℤ} {x y : Fin k}

theorem LineUp.pair (e : LineUp q z F G (progress x) (progress y) v M R) (i : Fin k)
    (u : Matches F G i i) (w : Matches F G (hop i) (hop i)) :
    gaps M z i - gaps M q i = err x i-err y i := by
  have h := e.eq i i u
  have g := e.eq _ _ w
  have a := progress_diff x i
  have b := progress_diff y i
  unfold gaps
  omega

theorem LineUp.way (_e : LineUp q z F G (progress x) (progress y) v M R)
    (diag : ∀ i j, Matches F G i j → i=j) (i) (hz : F (some i)≠G none) :
    Matches F G i i := by
  obtain ⟨j,m⟩ := right_match hz
  have := diag i j m
  exact this.symm ▸ m

theorem LineUp.same_gap {s : ℕ} {q z : Fin (2*s) → ℕ} {F G : Role (2*s) ≃ β}
    {x y : Fin (2*s)} {α : Type} {paint : Vec (2*s) → α}
    (e : LineUp q z F G (progress x) (progress y) v M R)
    (diag : ∀ i j, Matches F G i j → i=j)
    (detect : Detected s (2*R) paint) (color : paint (gaps M q)=paint (gaps M z))
    (different : F none≠G none → Apart x y) : q=z := by
  apply e.a.of_gaps e.b
  by_cases same : F none=G none
  · have m (i) := e.way diag i (by rw [←same]; simp)
    apply (detect _ _ e.a.good_gaps e.b.good_gaps color).1 x y
    exact fun i => e.pair i (m i) (m _)
  obtain ⟨a,ha⟩ := crossed same
  have m (i) (ne : i≠a) : Matches F G i i := by
    apply e.way diag
    rw [←ha]
    exact F.injective.ne (fun c => ne (Option.some.inj c))
  apply detect.cut e.a.good_gaps e.b.good_gaps color (different same) (prev_adjacent a)
    (gaps_balanced M q z)
  intro i l r
  refine e.pair i (m i l) (m _ ?_)
  exact fun h => r ((prev_hop i).symm.trans (congrArg prev h))
#print axioms TwoErasures.LineUp.same_gap
end TwoErasures
