import Sharp.Density

open Finset

namespace TwoErasures

namespace Census
open Deletion

variable {M k R t w c : ℕ} {f : Sample t}

structure Useful (M R w : ℕ) (f : Sample t) : Prop where
  range : ∀ i, f i ∈ Ico R (M-R)
  avoid : ∀ i j, i ≠ j → f i ∉ Census.avoid w (f j)
  dense : ∀ c, R ≤ c+2 → c+R ≤ M+2 → 3 ≤ (localHits R c f).card

theorem Useful.lt (a : Useful M R w f) (p : M ≤ 2^w) (i : Fin t) : f i < 2^w := by
  have := mem_Ico.mp (a.range i)
  omega

theorem Useful.inj (a : Useful M R w f) : Function.Injective f := by
  intro i j e
  by_contra v
  apply a.avoid i j v
  rw [e]
  exact mem_union_left _ (mem_Icc.mpr (by omega))

/-- The order embedding of the image, as in L-0045, Quantitative.SortedCuts. -/

theorem sorted (h : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin t), StrictMono (fun i => f (p i)) := by
  let S := univ.image f
  have size : S.card=t := by rw [show S=univ.image f from rfl,card_image_of_injective _ h,
    card_univ,Fintype.card_fin]
  let g (i) : S := ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have onto : Function.Bijective g := by
    refine ⟨fun _ _ e => h (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨i,_,e⟩ := mem_image.mp y.property
    exact ⟨i,Subtype.ext e⟩
  let e := Equiv.ofBijective g onto
  let p := (S.orderIsoOfFin size).toEquiv.trans e.symm
  have eq : (fun i => f (p i))=⇑(S.orderEmbOfFin size) := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (S.orderIsoOfFin size i))
  exact ⟨p,eq.symm ▸ (S.orderEmbOfFin size).strictMono⟩

def ordered (p : Equiv.Perm (Fin t)) (f : Sample t) : Sample (t+1) :=
  Fin.cons 0 (fun i => f (p i))

@[simp] theorem ordered_succ (p : Equiv.Perm (Fin t)) (f : Sample t) (i : Fin t) :
    ordered p f i.succ=f (p i) := by simp [ordered]

theorem role_room (p : Equiv.Perm (Fin t)) (u v : Option (Fin (t+1)))
    (e : 3 ≤ (localHits R c f).card) :
    ∃ i : Fin t, some i.succ ≠ u ∧ some i.succ ≠ v ∧
      f (p i)+4 ≤ c+R ∧ c+4 ≤ f (p i)+R := by
  by_contra! h
  let j : Fin t → Option (Fin (t+1)) := fun i => some (p.symm i).succ
  have inj : Function.Injective j := fun _ _ g => p.symm.injective (Fin.succ_injective _ (Option.some.inj g))
  have sub : (localHits R c f).image j ⊆ {u,v} := by
    intro x g
    obtain ⟨i,a,rfl⟩ := mem_image.mp g
    rw [mem_insert,mem_singleton]
    by_contra! y
    have m := h (p.symm i) y.1 y.2
    rw [p.apply_symm_apply] at m
    obtain ⟨l,r⟩ := local_mem.mp a
    exact (m l).not_ge r
  have b := card_le_card sub
  rw [card_image_of_injective _ inj] at b
  have := card_insert_le u {v}
  rw [card_singleton] at this
  omega
#print axioms TwoErasures.Census.role_room

theorem ordered_zero (p : Equiv.Perm (Fin t)) (f : Sample t) {i : Fin (t+1)}
    (z : i.val=0) : ordered p f i=0 := by
  have e : i=0 := Fin.ext z
  simp [e,ordered]

theorem Useful.to_shape (good : Useful M R w f) (pos : 64 ≤ R) (size : 4*R ≤ M)
    (bound : M ≤ 2^w) (p : Equiv.Perm (Fin t)) (mono : StrictMono (fun i => f (p i))) :
    Shape M (t+1) R (ordered p f) := by
  have ord (i j : Fin t) (h : i < j) : f (p i)+10 ≤ f (p j) ∧ Secure (f (p i)) (f (p j)) :=
    disjoint_pair (good.lt bound _) (good.lt bound _) (mono h).le
      (good.avoid _ _ (p.injective.ne h.ne)) (good.avoid _ _ (p.injective.ne h.ne'))
  have cut (i : Fin (t+1)) (h : 0 < i.val) : R ≤ ordered p f i ∧ ordered p f i+R ≤ M := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr (show i≠0 by intro h; simp [h] at *)
    rw [ordered_succ]
    have := mem_Ico.mp (good.range (p j))
    omega
  refine ⟨pos,size,fun i u => ordered_zero p f u,cut,?_,?_,?_⟩
  · intro i j h
    have jp : 0 < j.val := by omega
    by_cases zero : i.val=0
    · rw [ordered_zero p f zero]
      have := cut j jp
      omega
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr (show i≠0 by intro g; have z : i.val=0 := congrArg Fin.val g; omega)
    obtain ⟨y,rfl⟩ := Fin.exists_succ_eq.mpr (show j≠0 by intro g; have z : j.val=0 := congrArg Fin.val g; omega)
    rw [ordered_succ,ordered_succ]
    exact (ord x y (Fin.succ_lt_succ_iff.mp h)).1
  · intro i j nz h
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr (show i≠0 by intro g; have z : i.val=0 := congrArg Fin.val g; omega)
    obtain ⟨y,rfl⟩ := Fin.exists_succ_eq.mpr (show j≠0 by intro g; have z : j.val=0 := congrArg Fin.val g; omega)
    rw [ordered_succ,ordered_succ]
    exact (ord x y (Fin.succ_lt_succ_iff.mp h)).2
  intro c lo hi u v
  obtain ⟨i,a,b,h,g⟩ := role_room p u v (good.dense c lo hi)
  exact ⟨i.succ,by simp,a,b,by rwa [ordered_succ],by rwa [ordered_succ]⟩
#print axioms TwoErasures.Census.Useful.to_shape

def Abundant (M k R d : ℕ) : Prop :=
  ∃ T : Finset (Sample k), (∀ q ∈ T, Shape M k R q) ∧ M^(k-1) ≤ d*k.factorial*T.card

theorem enough_shapes {d : ℕ} (H : Finset (Sample t)) (good : ∀ f ∈ H, Useful M R w f)
    (pos : 64 ≤ R) (size : 4*R ≤ M) (bound : M ≤ 2^w) (m : M^t ≤ d*(t+1)*H.card) :
    Abundant M (t+1) R d := by
  choose p hp using fun i : H => sorted (good _ i.property).inj
  let q (i : H) := ordered (p i) i.val
  let T := univ.image q
  have valid : ∀ a ∈ T, Shape M (t+1) R a := by
    intro a v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact (good _ i.property).to_shape pos size bound _ (hp i)
  have inj : Function.Injective (fun i => (p i,q i)) := by
    intro i j e
    obtain ⟨eq,u⟩ := Prod.mk.inj e
    apply Subtype.ext
    funext l
    obtain ⟨x,rfl⟩ := (p i).surjective l
    have g := congrFun u x.succ
    simpa only [q,ordered_succ,←eq] using g
  have count : (univ : Finset H).card ≤ ((univ : Finset (Equiv.Perm (Fin t))) ×ˢ T).card := by
    apply card_le_card_of_injOn _ _ inj.injOn
    exact fun i _ => mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  rw [card_univ,Fintype.card_coe,card_product,card_univ,Fintype.card_perm,Fintype.card_fin] at count
  refine ⟨T,valid,?_⟩
  rw [Nat.add_sub_cancel,Nat.factorial_succ]
  exact m.trans ((Nat.mul_le_mul_left _ count).trans_eq (by ring))
#print axioms TwoErasures.Census.enough_shapes
end Census
end TwoErasures
