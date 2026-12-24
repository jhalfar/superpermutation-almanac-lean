import Mosaic.Volume

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I B C : Type} [Fintype I] [Fintype B] {P : Pack s 1 I B C}

def sumMarks (f : B → Finset (Arc s 1)) := ∑ i, (f i).card

namespace Layout
variable (R : Layout P) (sh : P.Short s)
abbrev ordinary := (i : B) × {x : Arc s 1 // x ∉ R.marked i}

theorem standard :
    Fintype.card B*Fintype.card (Arc s 1) ≤
    Fintype.card (R.chart sh).hits + sumMarks R.marked := by
  let f : R.ordinary → (R.chart sh).hits :=
    fun p => ⟨plain P p.1 p.2.val,p.1,Or.inl ⟨_,p.2.property,rfl⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨i,⟨x,g⟩⟩ ⟨j,⟨y,h⟩⟩ e
    have a : plain P i x=plain P j y := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := plain_eq.mp a
    rfl
  have k := Fintype.card_le_of_injective f inj
  refine le_trans ?_ (Nat.add_le_add_right k _)
  rw [Fintype.card_sigma,sumMarks,← sum_add_distrib]
  calc
    _ = ∑ _ : B, Fintype.card (Arc s 1) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have l := card_filter_add_card_filter_not (s:=univ) (fun x => x ∈ R.marked i)
      rw [Fintype.card_subtype,Nat.add_comm]
      simpa only [card_univ,show (univ.filter (fun x => x ∈ R.marked i))=R.marked i by ext; simp] using l.symm.le

def draw (i : B) (x : Arc s 1) (c : Color) (u : Stage) : Film I :=
  if h : Nonempty (Bridge x c) then film P i (Classical.choice h) u else plain P i x

omit [Fintype B] in
theorem draw_eq (i : B) {x : Arc s 1} {c : Color} (p : Bridge x c) (u : Stage) :
    draw (P:=P) i x c u=film P i p u := by
  rw [draw,dite_eq_left (show Nonempty (Bridge x c) from ⟨p⟩),Subsingleton.elim (Classical.choice (show Nonempty (Bridge x c) from ⟨p⟩)) p]

abbrev boundaryCode {s : ℕ} {B : Type} (c : Color) := B × {x : Arc s 1 // ¬ x.live c}
abbrev lostCode (c : Color) := (i : B) × {x : Arc s 1 // ¬ Arc.clean (R.discard i) x c}
abbrev markedCode := ((i : B) × ↥(R.marked i)) × Color × Stage
abbrev code (c : Color) := boundaryCode (s:=s) (B:=B) c ⊕ R.lostCode c ⊕ R.markedCode

def decode (c : Color) : R.code c → Film I
  | .inl (i,x) => plain P i x.val
  | .inr (.inl ⟨i,x⟩) => plain P i x.val
  | .inr (.inr (⟨i,x⟩,d,u)) => draw (P:=P) i x.val d u

theorem decoded (c : Color) (w : (R.chart sh).bad c) : ∃ t, R.decode c t=w.val := by
  obtain ⟨w,⟨i,h⟩,g⟩ := w
  rcases h with ⟨x,a,rfl⟩|⟨x,d,p,u,k,l,rfl⟩
  · by_cases q : x.live c
    · have r : ¬Arc.clean (R.discard i) x c := fun t => g ⟨i,(R.plain_active a).mpr ⟨q,t⟩⟩
      exact ⟨.inr (.inl ⟨i,⟨x,r⟩⟩),rfl⟩
    exact ⟨.inl (i,⟨x,q⟩),rfl⟩
  exact ⟨.inr (.inr (⟨i,⟨x,k.1⟩⟩,d,u)),draw_eq i p u⟩

theorem coded (c : Color) : Fintype.card ((R.chart sh).bad c) ≤ Fintype.card (R.code c) := by
  apply Fintype.card_le_of_injective (fun w => (R.decoded sh c w).choose)
  intro w v h
  exact Subtype.ext ((R.decoded sh c w).choose_spec.symm.trans ((congrArg (R.decode c) h).trans (R.decoded sh c v).choose_spec))

omit [Fintype I] in
theorem lostCode_bound (c : Color) :
    Fintype.card (R.lostCode c) ≤ 3*s*sumMarks R.discard := by
  rw [Fintype.card_sigma,sumMarks,mul_sum]
  apply sum_le_sum
  intro i _
  exact (Arc.discarded _ _).trans (by ring_nf;exact le_rfl)

omit [Fintype I] in
theorem markedCode_size : Fintype.card R.markedCode = 36 * sumMarks R.marked := by
  simp only [markedCode,Stage,Fintype.card_prod,Fintype.card_sigma,Fintype.card_coe,
    Color,Fintype.card_fin,sumMarks]
  ring

def debt := 37*s*sumMarks R.marked + 3*s^2*sumMarks R.discard

theorem margin {M : ℕ} (size : 3≤s) (p :
    M*Fintype.card (Arc s 1)+2*R.debt ≤ 2*(Fintype.card B*Fintype.card (Arc s 1))) :
    M*Fintype.card (Arc s 1) ≤ 2*Fintype.card (R.chart sh).hits := by
  have t : sumMarks R.marked ≤ 37*s*sumMarks R.marked :=
    Nat.le_mul_of_pos_left _ (by omega)
  have f := R.standard sh
  unfold debt at p
  omega

theorem local_loss {L : ℕ} (g : 3*1+L=s) (c : Color)
    (p : R.debt ≤ Fintype.card B*Fintype.card (Arc s 1)) :
    Fintype.card ((R.chart sh).bad c)*L ≤ 3*Fintype.card (R.chart sh).hits := by
  let D := sumMarks R.marked
  let E := sumMarks R.discard
  let T := Fintype.card B*Fintype.card (Arc s 1)
  have b : Fintype.card (boundaryCode (B:=B) (s:=s) c)*L ≤ 2*T := by
    rw [Fintype.card_prod,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (boundary_two g c)).trans (by unfold T;ring_nf;exact le_rfl)
  have t : (3*s*E+36*D)*L + 3*D ≤ T := by
    calc
      _ = 3*s*L*E + (36*L+3)*D := by ring
      _ ≤ 3*s*s*E + 37*s*D := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_right _ (by omega))
      _ = R.debt := by unfold debt D E;ring
      _ ≤ _ := p
  have n : Fintype.card ((R.chart sh).bad c) ≤ Fintype.card (boundaryCode (B:=B) (s:=s) c)+(3*s*E+36*D) := by
    refine (R.coded sh c).trans ?_
    rw [Fintype.card_sum,Fintype.card_sum,R.markedCode_size]
    exact Nat.add_le_add_left (Nat.add_le_add_right (R.lostCode_bound c) _) _
  have f := Nat.mul_le_mul_right L n
  rw [add_mul] at f
  have a : T ≤ Fintype.card (R.chart sh).hits + D := R.standard sh
  omega

end Layout
end
end Triad.Interlace.Bypass
