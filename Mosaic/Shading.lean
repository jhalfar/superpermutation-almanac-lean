import Mosaic.Abundant
import Interlace.Label

/- A small paint and one flag suffice on clean configurations. -/
namespace Triad.Interlace.Stencil
noncomputable section
open scoped Classical
open Finset
open Cylinder.Tile
variable {s a L t m : ℕ} {I B C : Type} {c : Color} {w v : Tape t} {i j : Fin t}

section Rename
variable {P : Pack s a I B C} (S : Stencil L P) (f : Fin t ≃ I)

def place : Stencil L (P.place f (Equiv.refl C)) := by
  refine ⟨S.paint,S.dirt,S.small,?_⟩
  intro i j x y c a b e
  apply S.guarded (y:=y) (c:=c) a b
  obtain ⟨k,u,v,r⟩ := e
  refine ⟨f k,u,v,?_⟩
  intro l d
  have b := r (f.symm l) (fun h => d (f.symm_apply_eq.mp h))
  change P.put (i,x) (f (f.symm l))=P.put (j,y) (f (f.symm l)) at b
  simpa using b

theorem share [Fintype I] (c : Color) :
    ((S.place f).lost c).card ≤ (S.lost c).card := by
  apply Finset.card_le_card_of_injOn (fun w => w ∘ f.symm)
  · intro w q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨b,x,e,m⟩
    apply (Finset.mem_filter.mp q).2
    refine ⟨b,x,?_,m⟩
    funext j
    change P.put (b,x) (f j)=w j
    simpa using congrFun e (f j)
  intro w _ v _ h
  funext j
  simpa using congrFun h (f j)

end Rename

variable {P : Pack s a (Fin t) B C} (S : Stencil L P)

def go (w : Tape t) (c : Color) (i : Fin t) := P.go w c i ∧ S.complete w c
def back (w : Tape t) (c : Color) (i : Fin t) := P.back w c i ∧ S.complete w c

theorem complete_at (b : B) (x : Arc s a) :
    S.complete (P.put (b,x)) c ↔ x.live c ∧ Arc.clean (S.dirt b) x c := by
  refine ⟨?_,fun h => ⟨b,x,rfl,h⟩⟩
  rintro ⟨d,y,e,p⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (P.put.injective e)
  exact p

theorem can_go : (∃ i, S.go w c i) ↔ S.complete w c := by
  refine ⟨fun ⟨_,_,p⟩ => p,fun h => ?_⟩
  obtain ⟨b,x,e,d,r⟩ := h
  obtain ⟨i,p⟩ := (P.has_go).mpr ⟨b,x,e,d⟩
  exact ⟨i,p,b,x,e,d,r⟩

theorem can_back : (∃ i, S.back w c i) ↔ S.complete w c := by
  refine ⟨fun ⟨_,_,p⟩ => p,fun h => ?_⟩
  obtain ⟨b,x,e,d,r⟩ := h
  obtain ⟨i,p⟩ := (P.has_back).mpr ⟨b,x,e,d⟩
  exact ⟨i,p,b,x,e,d,r⟩

theorem opposite (e : Switch w v c i) : S.go w c i ↔ S.back v (up c) i := by
  unfold go back
  rw [P.opposite e]
  apply and_congr_right
  intro h
  obtain ⟨b,x,y,rfl,rfl,p⟩ := (P.matched e).mp ((P.opposite e).mpr h)
  rw [S.complete_at,S.complete_at,Arc.stays _ p]
  exact and_congr_left' (iff_of_true p.present.1 p.present.2)

def named (w : Tape t) (b : B) :=
  ∃ x, P.put (b,x)=w ∧ x ∉ S.dirt b

def lit (w : Tape t) := ∃ b, S.named w b

def code (b : B) (j : Fin 2) := if j=0 then (S.paint b).1 else (S.paint b).2

def tag (w : Tape t) : Fin 2 → Color :=
  if h : S.lit w then S.code h.choose else 0

def badge (w : Tape t) := (S.tag w,indicator (S.lit w))

theorem tag_eq {b : B} (h : S.named w b) : S.tag w=S.code b := by
  obtain ⟨x,e,r⟩ := h
  have p : S.lit w := ⟨b,x,e,r⟩
  obtain ⟨y,d,_⟩ := p.choose_spec
  have a := (Prod.mk.inj (P.put.injective (d.trans e.symm))).1
  rw [tag,dite_eq_left p,a]

theorem entitled (h : S.complete w c) : S.lit w := by
  obtain ⟨b,x,e,_,r⟩ := h
  exact ⟨b,x,e,Arc.outside r⟩

theorem paid (e : Switch w v c i) (h : S.go w c i) : S.badge w=S.badge v := by
  have z := (S.opposite e).mp h
  obtain ⟨b,x,y,rfl,rfl,p⟩ := (P.matched e).mp h.1
  have m : S.named (P.put (b,x)) b := ⟨x,rfl,Arc.outside ((S.complete_at b x).mp h.2).2⟩
  have n : S.named (P.put (b,y)) b := ⟨y,rfl,Arc.outside ((S.complete_at b y).mp z.2).2⟩
  rw [badge,badge,S.tag_eq m,S.tag_eq n]
  exact Prod.ext rfl (congrArg indicator (propext (iff_of_true ⟨b,m⟩ ⟨b,n⟩)))

theorem both (_e : Switch w v c i) (d : S.badge w=S.badge v) :
    S.lit w ↔ S.lit v := flag_eq _ _ (congrArg Prod.snd d)

theorem owner {b b' : B} (e : Switch w v c i) (d : S.badge w=S.badge v)
    (m : S.named w b) (n : S.named v b') : b=b' := by
  have t : S.code b=S.code b' :=
    (S.tag_eq m).symm.trans ((congrArg Prod.fst d).trans (S.tag_eq n))
  have p : S.paint b = S.paint b' := by
    apply Prod.ext
    · simpa only [code,ite_true] using congrFun t 0
    simpa only [code,ite_eq_right (by decide : (1:Fin 2)≠0)] using congrFun t 1
  obtain ⟨x,rfl,q⟩ := m
  obtain ⟨y,rfl,_⟩ := n
  exact S.guarded q p ⟨i,e⟩

theorem restricted (e : Switch w v c i) (h : S.back v (up c) j)
    (d : S.badge w=S.badge v) : i=j := by
  have l := S.entitled h.2
  obtain ⟨b,x,rfl,q⟩ := (S.both e d).mpr l
  obtain ⟨b',y,rfl,u⟩ := l
  obtain rfl := S.owner (b:=b) (b':=b') e d ⟨x,rfl,q⟩ ⟨y,rfl,u⟩
  have p := (P.read (i:=b) (j:=b) (x:=x) (y:=y) (c:=c) rfl ⟨i,e⟩).2
  have g : P.link (P.put (b,x)) (P.put (b,y)) c := ⟨b,x,y,rfl,rfl,p⟩
  exact P.back_once ((P.opposite e).mp ((P.matched e).mpr g)) h.1

def store (use : B → Finset (Fin t)) (w : Tape t) :=
  if h : S.lit w then use h.choose else ∅

theorem assigned (use : B → Finset (Fin t)) {b : B} (h : S.named w b) :
    S.store use w=use b := by
  obtain ⟨x,e,r⟩ := h
  have p : S.lit w := ⟨b,x,e,r⟩
  obtain ⟨y,d,_⟩ := p.choose_spec
  have a := (Prod.mk.inj (P.put.injective (d.trans e.symm))).1
  rw [store,dite_eq_left p,a]

theorem compact (p : P.Short m) :
    ∃ watch : Tape t → Finset (Fin t), (∀ w, (watch w).card ≤ m) ∧
     (∀ {w v c i}, Switch w v c i → S.badge w=S.badge v → watch w=watch v) ∧
     (∀ {w c i}, S.go w c i → i∈watch w) ∧ (∀ {w c i}, S.back w c i → i∈watch w) := by
  obtain ⟨use,card,cover⟩ := p
  have diff {w v : Tape t} {c : Color} {i : Fin t} (e : Switch w v c i) : w i≠v i := by
    rw [e.1,e.2.1]
    exact (show ∀ z : Color, z≠up z by decide) c
  refine ⟨S.store use,?_,?_,?_,?_⟩
  · intro w
    unfold store
    split
    · exact card _
    simp
  · intro w v c i e d
    have r := S.both e d
    by_cases h : S.lit w
    · obtain ⟨b,u⟩ := h
      obtain ⟨a,y⟩ := r.mp ⟨b,u⟩
      rw [S.assigned use u,S.assigned use y,S.owner e d u y]
    rw [store,store,dite_eq_right h,dite_eq_right (mt r.mpr h)]
  · rintro w c i ⟨⟨v,⟨b,x,y,rfl,rfl,_⟩,e⟩,k⟩
    have n : S.named (P.put (b,x)) b := ⟨x,rfl,Arc.outside ((S.complete_at b x).mp k).2⟩
    rw [S.assigned use n]
    exact cover b x y i (diff e)
  rintro w c i ⟨⟨v,⟨b,x,y,rfl,rfl,_⟩,e⟩,k⟩
  have n : S.named (P.put (b,y)) b := ⟨y,rfl,Arc.outside ((S.complete_at b y).mp k).2⟩
  rw [S.assigned use n]
  exact cover b x y i (diff e)

end
end Triad.Interlace.Stencil
