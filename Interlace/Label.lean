import Interlace.Links

/-! The success bit together with the label of the selected fiber
rejects spurious single-site steps. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a t : ℕ} {B C : Type} [Zero C]
open Cylinder.Tile

namespace Pack
variable (P : Pack s a (Fin t) B C) {w v : Tape t} {c : Color} {i j : Fin t}

def label (w : Tape t) : C := if h : P.hit w then P.ink h.choose.1 else 0
def badge (w : Tape t) := (P.label w,indicator (P.hit w))

theorem value (b : B) (x : Arc s a) :
    P.badge (P.put (b,x))=(P.ink b,indicator True) := by
  have h : P.hit (P.put (b,x)) := ⟨(b,x),rfl⟩
  have u := P.put.injective h.choose_spec
  unfold badge label
  rw [dite_eq_left h]
  exact Prod.ext (congrArg (fun z => P.ink z.1) u) (congrArg indicator (propext (iff_true_intro h)))

theorem paid (e : Switch w v c i) (h : P.go w c i) : P.badge w=P.badge v := by
  obtain ⟨b,x,y,rfl,rfl,p⟩ := (P.matched e).mp h
  rw [P.value,P.value]

theorem restricted (e : Switch w v c i) (h : P.back v (up c) j)
    (d : P.badge w=P.badge v) : i=j := by
  have t := h
  obtain ⟨u,⟨b,x,y,hx,rfl,p⟩,_⟩ := t
  have a : P.hit w := (flag_eq _ _ (congrArg Prod.snd d)).mpr ⟨(b,y),rfl⟩
  obtain ⟨⟨b',z⟩,rfl⟩ := a
  rw [P.value,P.value] at d
  have m : P.ink b'=P.ink b := congrArg Prod.fst d
  obtain ⟨rfl,q⟩ := P.read (x:=z) (y:=y) (c:=c) m ⟨i,e⟩
  have g : P.link (P.put (b',z)) (P.put (b',y)) c := ⟨b',z,y,rfl,rfl,q⟩
  exact P.back_once ((P.opposite e).mp ((P.matched e).mpr g)) h

end Pack
end
end Triad.Interlace
