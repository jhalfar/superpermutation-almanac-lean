-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Equipped

/-! Bounds on the number of sections in one box, including the
spare. The tag map and the actual gaps do not enter this count. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

local instance : Nonempty Signature := ⟨⟨0,0,0⟩⟩

-- The child index already lives in the box. An extra number gives
-- either the return index or a single counter chunk.
def decodeMark (q b v : ℕ) (l r : Digit) : Signature × Signature :=
  if q=0 then (⟨v,0,l⟩,⟨b,0,r⟩)
  else if q=1 then (⟨v,0,l⟩,⟨0,0,r⟩)
  else if q=2 then (⟨v,0,l⟩,⟨b,v,r⟩)
  else if q=3 then (⟨b,v,l⟩,⟨b+1,0,r⟩)
  else if q=4 then (⟨v,1,l⟩,⟨0,0,r⟩)
  else if q=5 then (⟨0,0,l⟩,⟨v,0,r⟩)
  else (⟨0,0,l⟩,⟨v,1,r⟩)

def diagram (child : ℕ) (X Y : Badge) : Prop :=
  ∃ q v, q<7 ∧ (v=X.sign.count ∨ v=Y.sign.count ∨ v=X.sign.terminal) ∧
    decodeMark q child v X.sign.lamp Y.sign.lamp=(X.sign,Y.sign)

abbrev MarkPacket := (Stream × Signature) × (Stream × Signature)
abbrev MarkRecipe := Stream × Stream × ℕ × ℕ × Digit × Digit

def recipe (child : ℕ) (u : MarkRecipe) : MarkPacket :=
  let m := decodeMark u.2.2.1 child u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
  ((u.1,m.1),(u.2.1,m.2))

def packets (n h child : ℕ) : Finset MarkPacket :=
  ((strings (width h)) ×ˢ strings (width h) ×ˢ range 7 ×ˢ range (3^n) ×ˢ
    (univ : Finset Digit) ×ˢ (univ : Finset Digit)).image (recipe child)

def notes (h : ℕ) : Finset Record := (strings (h/16+9)).image (Function.invFun code)
def edits (h : ℕ) : Finset Write :=
  ((notes h) ×ˢ (notes h) ×ˢ (notes h)).image (fun v => Write.mk v.1 v.2.1 v.2.2)
def demands (h : ℕ) : Finset Demand :=
  ((edits h) ×ˢ (univ : Finset Message)).image (fun v => Demand.mk v.1 v.2)

abbrev Batch := ℕ × (Stream × Signature) × (Stream × Signature) × Demand
def batches (b : Width) (h child : ℕ) : Finset Batch :=
  (times ×ˢ packets (b h) h child ×ˢ demands h).image
    (fun v => (v.1,v.2.1.1,v.2.1.2,v.2.2))

theorem packets_card (n h child : ℕ) : (packets n h child).card≤3^(n+2*(h/16)+22) := by
  apply le_trans card_image_le
  simp only [card_product,strings_card,card_range,card_univ,Digit,ZMod.card]
  have e : 7≤3^2 := by decide
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))) ?_
  rw [←pow_two,←pow_add,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)

theorem notes_card (h : ℕ) : (notes h).card≤3^(h/16+9) := by
  unfold notes;exact card_image_le.trans_eq (strings_card _)

theorem edits_card (h : ℕ) : (edits h).card≤3^(3*(h/16+9)) := by
  unfold edits
  apply le_trans card_image_le
  rw [card_product,card_product,show 3*(h/16+9)=(h/16+9)+(h/16+9+(h/16+9)) by omega,
    pow_add,pow_add (3:ℕ) (h/16+9) (h/16+9)]
  exact Nat.mul_le_mul (notes_card _) (Nat.mul_le_mul (notes_card _) (notes_card _))

theorem message_card : (univ : Finset Message).card=3^6 := by
  simp only [card_univ,Message,Tests,Fintype.card_fun,Fintype.card_prod,ZMod.card,
    Fintype.card_bool]
  decide

theorem demands_card (h : ℕ) : (demands h).card≤3^(3*(h/16+9)+6) := by
  unfold demands
  apply le_trans card_image_le
  rw [card_product,pow_add,message_card]
  exact Nat.mul_le_mul_right _ (edits_card _)

theorem batch_fine (b : Width) (h child : ℕ) :
    (batches b h child).card≤3^(b h+5*(h/16)+59) := by
  have t : times.card≤3^4 := by rw [times,card_range];decide
  apply le_trans card_image_le
  simp only [card_product]
  refine le_trans (Nat.mul_le_mul t (Nat.mul_le_mul (packets_card _ _ _) (demands_card _))) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem batches_card (b : Width) (h child : ℕ) (e : h+32≤b h) :
    (batches b h child).card≤3^(11*b h) :=
  (batch_fine b h child).trans (Nat.pow_le_pow_right (by decide) (by omega))

end
end Barrier.Lift.Wiring
