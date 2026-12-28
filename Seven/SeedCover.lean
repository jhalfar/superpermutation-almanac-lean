import Seven.SeedCore
import Seven.SeedMask

namespace SuperpermLowerBounds.Seven.Seeds7
open S PS J15 J16
open scoped Classical
set_option maxHeartbeats 2600000

theorem unpack_ok (w : Word7) (h : ∀ a ∈ w, a < 16) :
    SeedMask.unpack w.length (code w) = w := by
  induction w using List.reverseRecOn
  · rfl
  rename_i w a ih
  have ha := h a (by simp)
  have he : ∀ x ∈ w, x < 16 := fun x hx => h _ (by simp [hx])
  rw [List.length_append,PS.code_concat]
  simp only [List.length_singleton,SeedMask.unpack]
  rw [show (code w*16+a)/16=code w by omega, show (code w*16+a)%16=a by omega,ih he]

theorem at_label {w : Word7} (p : PermW 7 w) :
    SeedMask.unpack 7 ((permCodes 7 7).toArray[encB 7 w]!) = w := by
  rw [encB,arr_get _ (mem_perm (by decide) p)]
  exact p.2.1 ▸ unpack_ok w (p.lt16 (by decide))

abbrev inv (M : ByteArray) (u : Batch7) :=
  MInv (encB 7) (fun i => (ciTab 7 (permCodes 7 7))[i]!) M u

theorem in_rows {a : Piece7} (h : IsSeq 7 a) (w : Word7) (hw : w ∈ blocksR a) : PermW 7 w := by
  obtain ⟨l,hl,u⟩ := List.mem_flatten.mp hw
  obtain ⟨r,z,rfl⟩ := List.mem_map.mp hl
  exact h.words r z w u

theorem marked {a b : Piece7} {M : ByteArray} (ha : IsSeq 7 a) (hb : IsSeq 7 b)
    (I : inv M (blocksR a)) (h : SeedMask.covers M (SeedMask.mask b) = true) :
    labels (blocksR b) ⊆ labels (blocksR a) := by
  intro l hl
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  have m : SeedMask.whereAt w ∈ SeedMask.mask b := List.mem_map.mpr ⟨w,hw,rfl⟩
  have hn := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h (SeedMask.whereAt w) m)).2
  obtain ⟨v,hv,eq⟩ := I _ (bne_iff_ne.mp hn)
  have rot := (encB_enc 7 (by decide) (by decide)).ci_inj w v
    (in_rows hb w hw) (in_rows ha v hv) eq
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,(cls_eq.mpr rot).symm⟩)

theorem labels_le {a b : Batch7} (h : labels a ⊆ labels b) (e : Word7) :
    labels (a.map (List.map (relab e))) ⊆ labels (b.map (List.map (relab e))) := by
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have u : cls w ∈ labels a := List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (h u))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,cls_eq.mpr ((cls_eq.mp eq).map _)⟩)

theorem area {a : Piece7} (ha : IsSeq 7 a) :
    (blocksR a).length + holesT 7 a = 6 * a.length := by
  induction a
  · rfl
  rename_i x xs ih
  have t := ih (ha.infix (List.IsSuffix.isInfix (List.suffix_cons _ _)))
  have l := ha.size_le x List.mem_cons_self
  simp only [blocksR,holesT,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,
    List.length_cons] at t ⊢
  omega

theorem same {a b : Piece7} (ha : IsSeq 7 a) (hb : IsSeq 7 b)
    (u : a.length = b.length) (v : holesT 7 a = holesT 7 b)
    (s : labels (blocksR b) ⊆ labels (blocksR a)) : labels (blocksR a) = labels (blocksR b) := by
  symm
  apply Finset.eq_of_subset_of_card_le s
  rw [inject b hb,inject a ha]
  have z := area ha
  have w := area hb
  omega

theorem stable {a b : Piece7} (e : Word7) (h : labels (blocksR a) = labels (blocksR b))
    (sub : labels (blocksR b) ⊆ labels (blocksR (relabSeq e b))) :
    labels (blocksR a) ⊆ labels (blocksR (relabSeq e a)) := by
  rw [blocksR_relab] at sub ⊢
  rw [h]
  exact Finset.Subset.trans sub (labels_le (le_of_eq h.symm) e)

end SuperpermLowerBounds.Seven.Seeds7
