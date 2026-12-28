import Seven.SeedCore
import Seven.SeedMask

namespace SuperpermLowerBounds.Seven.Seeds7
open S PS J15 J16
set_option maxHeartbeats 2600000

def letter (w : Word7) : Prop :=
  w.Nodup ∧ w.length = 7 ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ 7) ∧ ∀ x ∈ List.range' 1 7, x ∈ w
instance (w : Word7) : Decidable (letter w) := by
  unfold letter
  infer_instance

theorem valid_letter {w : Word7} (h : letter w) : PermW 7 w := by
  refine ⟨h.1,h.2.1,fun x => ⟨h.2.2.1 x,?_⟩⟩
  intro b
  exact h.2.2.2 x (List.mem_range'_1.mpr (by omega))

def apart (u v : Word7) : Prop := ∀ n : Fin (u.length+1), u.rotate n.val ≠ v
instance (u v : Word7) : Decidable (apart u v) := by
  unfold apart
  infer_instance

def step (d : ℕ) (u v : Word7) : Prop := (u.rotate 6).drop d = v.take (7-d)
instance (d : ℕ) (u v : Word7) : Decidable (step d u v) := by
  unfold step
  infer_instance

def inside (x : TRow) : Prop :=
  x.1 = 0 ∧ x.2 ≠ [] ∧ x.2.length ≤ 6 ∧
  (∀ w ∈ x.2, letter w) ∧ x.2.IsChain (step 2)
instance (x : TRow) : Decidable (inside x) := by
  unfold inside
  infer_instance

def next (x y : TRow) : Prop := y.1 = 0 ∧ step 3 (x.2.getLast?.getD []) (y.2.headD [])
instance (x y : TRow) : Decidable (next x y) := by
  unfold next
  infer_instance

def checked (a : Piece7) (n h : ℕ) : Prop :=
  2 ≤ a.length ∧ a.length = n ∧ holesT 7 a = h ∧
  (∀ x ∈ a, inside x) ∧ a.IsChain next ∧
  (blocksR a).Pairwise apart ∧
  step 3 ((a.getLast?.bind fun x => x.2.getLast?).getD [])
    ((a.head?.bind fun x => x.2.head?).getD []) ∧
  ∀ i : Fin (a.length + 1), holesT 7 (a.take i.val) * a.length ≤ i.val * holesT 7 a
instance (a : Piece7) (n h : ℕ) : Decidable (checked a n h) := by
  unfold checked
  infer_instance

theorem sequence_ok {a : Piece7} {n h : ℕ} (u : checked a n h) : IsSeq 7 a := by
  obtain ⟨_,_,_,rows,adj,dist,_,_⟩ := u
  refine ⟨fun x hx w hw => valid_letter ((rows x hx).2.2.2.1 w hw),
    fun x hx => (rows x hx).2.1,fun x hx => (rows x hx).2.2.1,
    fun x hx => (rows x hx).2.2.2.2,?_,?_⟩
  · apply List.IsChain.imp _ adj
    intro x y st hx hy
    obtain ⟨zero,w⟩ := st
    refine ⟨fun _ => ?_,fun nh => False.elim (by omega)⟩
    rw [List.getLast?_eq_some_getLast hx] at w
    have front : y.2.headD [] = y.2.head hy := by
      exact List.headD_eq_head?_getD.trans (by rw [List.head?_eq_some_head hy];rfl)
    rw [front] at w
    exact w
  apply List.Pairwise.imp _ dist
  intro u v sep rot
  obtain ⟨i,hi,eq⟩ := List.isRotated_iff_mod.mp rot
  exact sep ⟨i,by omega⟩ eq

theorem close_ok {a : Piece7} {n h : ℕ} (u : checked a n h) : Closes 7 a := by
  obtain ⟨_,_,_,_,_,_,seam,_⟩ := u
  intro p hp q hq
  rw [Option.mem_def] at hp hq
  rw [hp,hq] at seam
  exact seam

theorem cyc_ok {a : Piece7} {n h : ℕ} (u : checked a n h) : Cyc 7 a := by
  obtain ⟨_,_,_,_,_,_,_,test⟩ := u
  intro b c e
  have hb : b.length ≤ a.length := by simp [e]
  have z := test ⟨b.length,by omega⟩
  have eq : a.take b.length = b := by simp [e]
  simpa only [eq] using z

abbrev ringQ : Q := ((0,8,15),(-1000,1000))
abbrev pathQ : Q := ((8,0,0),(-1000,1000))

theorem ring_ok {a : Piece7} {n h : ℕ} (u : checked a n h)
    (lo : 8 ≤ h) (hi : h ≤ 15) (sz : n ≤ 32) :
    IsPieceCV 7 ringQ a ∧ a.length = n ∧ holesT 7 a = h := by
  have t := sequence_ok u
  have z : ∀ x ∈ a, x.1 = 0 := fun x hx => (u.2.2.2.1 x hx).1
  have v := ring_val (k:=7) z
  have len := u.2.1
  have d := u.2.2.1
  refine ⟨⟨⟨?_,?_⟩,fun _ => cyc_ok u⟩,len,d⟩
  · exact ⟨t,z,u.1,close_ok u,d ▸ lo,d ▸ hi⟩
  intro _
  change -1000 ≤ valK 7 a ∧ valK 7 a ≤ 1000
  omega

def fixes (e : Word7) : Prop :=
  ∀ w ∈ blocksR SeedMask.small,
  ∃ v ∈ blocksR SeedMask.small, ∃ i : Fin 7, w.rotate i.val = SeedMask.rename e v
instance (e : Word7) : Decidable (fixes e) := by
  unfold fixes
  infer_instance

theorem fixes_ok {e : Word7} (h : fixes e) :
    labels (blocksR SeedMask.small) ⊆ labels (blocksR (relabSeq e SeedMask.small)) := by
  intro l hl
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  obtain ⟨v,hv,i,eq⟩ := h w hw
  rw [blocksR_relab]
  have z : cls w = cls (v.map (relab e)) := cls_eq.mpr ⟨i.val,eq⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,z.symm⟩)

def Audit : Prop :=
  checked SeedMask.small 16 8 ∧ checked SeedMask.medium 21 14 ∧
  (∀ e ∈ SeedMask.shifts, letter e) ∧ (∀ e ∈ SeedMask.orbit, letter e ∧ fixes e)
instance : Decidable Audit := by
  unfold Audit
  infer_instance

theorem audit : Audit := by
  native_decide

end SuperpermLowerBounds.Seven.Seeds7
