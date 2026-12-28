import DualMask
import Guarded

namespace SuperpermLowerBounds.Seven.Dual
open PS J15 J16 S Seeds7
set_option maxHeartbeats 3200000

def clean (x y : TRow) : Prop :=
  apart (y.2.headD []) (K16.tau2 7 (x.2.getLast?.getD []))
instance (x y : TRow) : Decidable (clean x y) := by
  unfold clean
  infer_instance

def codeOf (x : Piece7) := encB 7 ((x.headD (0,[])).2.headD [])

def Good (f : Form) : Prop :=
  checked f.piece f.rows f.holes ∧ 8 ≤ f.holes ∧ f.holes ≤ 82 ∧
  f.holes+7 ≤ f.rows ∧ f.rows ≤ f.holes+1000 ∧
  f.piece.IsChain clean ∧ f.code = codeOf f.piece ∧ SeedMask.representative f.code = true ∧
  (image f).Pairwise apart
instance (f : Form) : Decidable (Good f) := by
  unfold Good
  infer_instance

def Valid (m : ℕ × Word7) : Prop :=
  m.1 < forms.length ∧ letter m.2 ∧ (∀ w ∈ source m, letter w) ∧
  (source m).map (SeedMask.rename m.2) = image (selected m)
instance (m : ℕ × Word7) : Decidable (Valid m) := by
  unfold Valid
  infer_instance

def Audit : Prop :=
  SeedMask.small.IsChain clean ∧ (∀ f ∈ forms, Good f) ∧ (∀ m ∈ moves, Valid m)
instance : Decidable Audit := by
  unfold Audit
  infer_instance

theorem clean_ok {x : Piece7} (c : x.IsChain clean) : K16.NoJS 7 x := by
  intro u r s t e bad
  rw [e] at c
  have p := (List.isChain_append.mp c).2.1
  have h : clean r s := (List.isChain_cons_cons.mp p).1
  obtain ⟨hr,v,w,a,y,rot⟩ := bad
  unfold clean at h
  rw [y,List.getLast?_eq_some_getLast hr] at h
  obtain ⟨i,hi,eq⟩ := List.isRotated_iff_mod.mp rot
  exact h ⟨i,by simp; omega⟩ eq

theorem Good.piece {f : Form} (g : Good f) :
    IsPieceCV 7 Grade.rear f.piece ∧ f.piece.length = f.rows ∧ holesT 7 f.piece = f.holes := by
  obtain ⟨t,lo,hi,r,p,_⟩ := g
  have z : ∀ x ∈ f.piece, x.1 = 0 := fun x hx => (t.2.2.2.1 x hx).1
  have n := t.2.1
  have d := t.2.2.1
  refine ⟨⟨⟨⟨sequence_ok t,z,t.1,close_ok t,d ▸ lo,d ▸ hi⟩,?_⟩,fun _ => cyc_ok t⟩,n,d⟩
  intro _
  change 7 ≤ valK 7 f.piece ∧ valK 7 f.piece ≤ 1000
  rw [ring_val z]
  omega

theorem Good.injective {f : Form} (g : Good f) :
    (labels (image f)).card = (image f).length := by
  apply clsCount_of_pairwise
  apply List.Pairwise.imp _ g.2.2.2.2.2.2.2.2
  intro u v sep rot
  obtain ⟨i,hi,eq⟩ := List.isRotated_iff_mod.mp rot
  exact sep ⟨i,by omega⟩ eq

theorem Good.persist {f : Form} (g : Good f) (m : f ∈ forms) (M : ByteArray) :
    accept M 1 f.piece.length (holesT 7 f.piece) (codeOf f.piece) = true := by
  obtain ⟨_,n,d⟩ := g.piece
  have k : keep f.piece.length (holesT 7 f.piece) (codeOf f.piece) = true :=
    List.any_eq_true.mpr ⟨f,m,decide_eq_true ⟨n,d,g.2.2.2.2.2.2.1.symm⟩⟩
  simp [accept,k]

theorem Valid.shows {m : ℕ × Word7} (v : Valid m) {M : ByteArray} {u : Batch7}
    (hu : ∀ w ∈ u, PermW 7 w) (I : inv M u)
    (test : SeedMask.covers M (make m).bits = true) :
    labels (image (selected m)) ⊆ labels (u.map (List.map (relab m.2))) := by
  have take : labels (source m) ⊆ labels u := by
    intro l hl
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    have mem : SeedMask.whereAt w ∈ (make m).bits := List.mem_map.mpr ⟨w,hw,rfl⟩
    have hn := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test (SeedMask.whereAt w) mem)).2
    obtain ⟨y,hy,eq⟩ := I _ (bne_iff_ne.mp hn)
    have rot := (encB_enc 7 (by decide) (by decide)).ci_inj w y
      (valid_letter (v.2.2.1 w hw)) (hu y hy) eq
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,(cls_eq.mpr rot).symm⟩)
  rw [← v.2.2.2]
  exact labels_le take _

theorem Valid.mem {m : ℕ × Word7} (v : Valid m) : selected m ∈ forms := by
  unfold selected
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v.1]
  exact List.getElem_mem _

end SuperpermLowerBounds.Seven.Dual
