import Interlace.Seed
import Cluster.Repeat

/-! Amplification on independent trials. All nonselected tapes
are kept fixed within each new fiber. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
open Triad.Cylinder.Tile
variable {s a r : ℕ} [NeZero r] {I B C : Type} {c : Color}
namespace Pack
variable (P : Pack s a I B C)

def hit (x : I → Color) := ∃ z, P.put z=x

def active (x : Fin r × I → Color) (j : Fin r) := P.hit (sheet x j)

theorem picked {f : Fin r → Prop} (p : ∃ j, f j) : f (pick f) := by
  rw [pick,dite_eq_left p]
  exact p.choose_spec

abbrev Batch (r : ℕ) [NeZero r] :=
  {u : (Fin r × B) × (Fin r → I → Color) //
    u.2 u.1.1=0 ∧ pick (fun i => i=u.1.1 ∨ P.hit (u.2 i))=u.1.1}

variable {P} (f : P.Batch r) (z : Arc s a)

def writeAt (v : P.Batch r × Arc s a) (q : Fin r × I) : Color :=
  if q.1=v.1.val.1.1 then P.put (v.1.val.1.2,v.2) q.2 else v.1.val.2 q.1 q.2

theorem on_target : sheet (writeAt (f,z)) f.val.1.1 = P.put (f.val.1.2,z) := by
  funext i
  simp [sheet,writeAt]

theorem off_target {j : Fin r} (h : j≠f.val.1.1) :
    sheet (writeAt (f,z)) j = f.val.2 j := by
  funext i
  simp [sheet,writeAt,h]

def flagsAt (f : P.Batch r) (j : Fin r) := j=f.val.1.1 ∨ P.hit (f.val.2 j)

theorem mask : P.active (writeAt (f,z))=flagsAt f := by
  funext j
  apply propext
  by_cases h : j=f.val.1.1
  · subst j
    exact iff_of_true (show P.hit _ from ⟨_,(on_target f z).symm⟩) (.inl rfl)
  unfold active flagsAt
  rw [off_target _ _ h,or_iff_right h]

theorem choose : pick (P.active (writeAt (f,z))) = f.val.1.1 := by
  rw [mask]
  exact f.property.2

theorem raw_match {f g : P.Batch r} {z v : Arc s a}
    (j : f.val.1.1=g.val.1.1)
    (u : ∀ i, i≠f.val.1.1 → sheet (writeAt (f,z)) i=sheet (writeAt (g,v)) i) :
    f.val.2=g.val.2 := by
  funext i
  by_cases k : i=f.val.1.1
  · rw [k,f.property.1,j,g.property.1]
  rw [←off_target f z k,←off_target g v (show i≠g.val.1.1 from j ▸ k),u i k]

theorem image_inj : Function.Injective (writeAt (P:=P) (r:=r)) := by
  rintro ⟨f,z⟩ ⟨g,v⟩ h
  have j : f.val.1.1=g.val.1.1 := by rw [←choose f z,h,choose]
  have u := raw_match (z:=z) (v:=v) j (by intro i _;rw [h])
  have k := on_target f z
  rw [h,j,on_target] at k
  obtain ⟨l,m⟩ := Prod.mk.inj (P.put.injective k.symm)
  exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext j l) u)) m

theorem move_at {z v : Arc s a} (p : z.forward c v) :
    Turn (writeAt (f,z)) c (writeAt (f,v)) := by
  have t := P.write (i:=f.val.1.2) p
  rw [←on_target f z,←on_target f v] at t
  obtain ⟨i,u,l,w⟩ := t
  refine ⟨(f.val.1.1,i),u,l,?_⟩
  rintro ⟨j,k⟩ e
  by_cases a : j=f.val.1.1
  · subst j
    exact w k (by intro h; exact e (Prod.ext rfl h))
  simp [writeAt,a]

variable [Fintype I]

def digits (f : P.Batch r) : C × Color × Color :=
  (P.ink f.val.1.2,∑ i, indicator (flagsAt f i),∑ i, ∑ j, f.val.2 i j)

theorem read_at {f g : P.Batch r} {z v : Arc s a}
    (e : digits f=digits g) (p : Turn (writeAt (f,z)) c (writeAt (g,v))) :
    f=g ∧ z.forward c v := by
  obtain ⟨⟨j,k⟩,l,t,h⟩ := p
  obtain ⟨e,u⟩ := Prod.mk.inj e
  obtain ⟨d,w⟩ := Prod.mk.inj u
  have away (i : Fin r) (n : i≠j) : sheet (writeAt (f,z)) i=sheet (writeAt (g,v)) i :=
    funext fun a => h (i,a) fun q => n (congrArg Prod.fst q)
  have a : flagsAt f=flagsAt g := by
    have same (i : Fin r) (n : i≠j) : flagsAt f i=flagsAt g i := by
      rw [←mask f z,←mask g v,active,active,away i n]
    funext i
    by_cases q : i=j
    · subst i
      exact propext (flag_eq _ _ (single d (fun i n => congrArg indicator (same i n))))
    exact same i q
  have eq : f.val.1.1=g.val.1.1 := by rw [←choose f z,←choose g v,mask,mask,a]
  have jk : j=f.val.1.1 := by
    by_contra n
    have m : j≠g.val.1.1 := eq ▸ n
    have q : ∑ i, f.val.2 j i=∑ i, g.val.2 j i := by
      apply single w
      intro i nj
      by_cases ni : i=f.val.1.1
      · rw [ni,f.property.1,eq,g.property.1]
      rw [←off_target f z ni,←off_target g v (show i≠g.val.1.1 from eq ▸ ni),away i nj]
    have b : f.val.2 j k=g.val.2 j k := by
      apply single q
      intro i ni
      rw [←off_target f z n,←off_target g v m]
      exact h (j,i) fun u => ni (congrArg Prod.snd u)
    rw [←off_target f z n,←off_target g v m] at b
    change writeAt (f,z) (j,k)=writeAt (g,v) (j,k) at b
    rw [l,t] at b
    exact up_ne _ b.symm
  have y := raw_match (z:=z) (v:=v) eq (jk ▸ away)
  have changeOn : Turn (sheet (writeAt (f,z)) j) c (sheet (writeAt (g,v)) j) :=
    ⟨k,l,t,fun i ni => h (j,i) fun u => ni (congrArg Prod.snd u)⟩
  rw [jk,on_target,eq,on_target] at changeOn
  obtain ⟨k,h⟩ := P.read e changeOn
  exact ⟨Subtype.ext (Prod.ext (Prod.ext eq k) y),h⟩

def series (P : Pack s a I B C) (r : ℕ) [NeZero r] :
    Pack s a (Fin r × I) (P.Batch r) (C × Color × Color) where
  put := ⟨_,image_inj⟩
  ink := digits
  write := fun h => move_at _ h
  read := fun e h => read_at e h

theorem series_hit {x : Fin r × I → Color} :
    (P.series r).hit x ↔ ∃ j, P.active x j := by
  constructor
  · rintro ⟨⟨f,z⟩,rfl⟩
    exact ⟨f.val.1.1,(show P.hit (sheet (writeAt (f,z)) f.val.1.1) from ⟨_,(on_target f z).symm⟩)⟩
  intro e
  let j := pick (P.active x)
  obtain ⟨⟨b,z⟩,h⟩ := picked e
  let y (i : Fin r) : I → Color := if i=j then 0 else sheet x i
  have t : (fun i => i=j ∨ P.hit (y i))=P.active x := by
    funext i
    apply propext
    by_cases q : i=j
    · subst i
      exact iff_of_true (.inl rfl) (picked e)
    simp [q,y,active]
  let g : P.Batch r := ⟨((j,b),y),by simp [y],by rw [t]⟩
  refine ⟨(g,z),?_⟩
  change writeAt (g,z)=x
  funext ⟨i,k⟩
  by_cases q : i=j
  · subst i
    exact congrFun ((on_target g z).trans h) k
  exact congrFun ((off_target g z q).trans (show y i=sheet x i by simp [y,q])) k

end Pack
end
end Triad.Interlace
