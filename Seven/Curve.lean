import Seven.Base
import LowerBounds.K16Sound
import LowerBounds.KRules
import LowerBounds.K16Defs

/-!
A reversal comparison on two additive coordinates of row sequences.
For the search at defect 16 it is convenient to put the nonlinearity
on the weight coordinate. The proof permits any monotone scoring rule.
-/

namespace SuperpermLowerBounds.Seven

open PS (TRow IsSeq holesT linksT)
open KS (phiAt hdK revA)

variable {k : ℕ}

variable (C : Scale)

def score (k : ℕ) (A B : List TRow) : ℤ :=
  rank C (phiAt k C.a C.b C.h A B) (phiAt k 0 1 3 A B)

def opposite (k : ℕ) (L A B : List TRow) : ℤ :=
  rank C (phiAt k C.a C.b C.h L [] - phiAt k C.a C.b C.h A B)
    (phiAt k 0 1 3 L [] - phiAt k 0 1 3 A B)

def Good (k : ℕ) (L : List TRow) : Prop :=
  ∀ A B, L = A ++ B → ∃ U V, L = U ++ V ∧ opposite C k L U V ≤ score C k A B

theorem rank_mono {x y x' y' : ℤ} (h : x ≤ x') (h' : y ≤ y') :
    rank C x y ≤ rank C x' y' := by
  exact add_le_add h (C.inc h')

theorem mirror {L A B : List TRow} (n : L ≠ []) (tags : ∀ x ∈ L, x.1 ≤ 1) (e : L = A ++ B) :
    score C k (revA k 0 B) (revA k (hdK B) A) = opposite C k L A B ∧
    opposite C k (revA k 0 L) (revA k 0 B) (revA k (hdK B) A) = score C k A B := by
  have row (a b h : ℕ) : phiAt k a b h (revA k 0 L) [] = phiAt k a b h L [] := by
    rw [KS.phiAt_end a b h (KS.revA_ne_nil 0 n), KS.phiAt_end a b h n, KS.linksT_revA,
      KS.length_revA, KS.holesT_revA]
  subst L
  unfold score opposite
  rw [row,row, KS.phiAt_mirror C.a C.b C.h n tags, KS.phiAt_mirror 0 1 3 n tags]
  simp

theorem good_or_rev {L : List TRow} (n : L ≠ []) (tags : ∀ x ∈ L, x.1 ≤ 1) :
    Good C k L ∨ Good C k (revA k 0 L) := by
  by_cases g : Good C k L
  · exact Or.inl g
  right
  unfold Good at g
  push Not at g
  obtain ⟨A,B,e,v⟩ := g
  intro X Y split
  obtain ⟨U,V,h,rfl,rfl⟩ := KS.split_rev split
  refine ⟨revA k 0 B,revA k (hdK B) A,by rw [e]; exact KS.revA_split A B,?_⟩
  rw [(mirror (k:=k) C n tags e).2,(mirror (k:=k) C n tags h).1]
  exact (v U V h).le

def Dom (k : ℕ) (L N : List TRow) : Prop :=
  ∀ a b h, (∀ i, phiAt k a b h (L.take i) (L.drop i) ≤ phiAt k a b h (N.take i) (N.drop i)) ∧
    phiAt k a b h N [] = phiAt k a b h L []

theorem transfer {L N : List TRow} (mono : Dom k L N) (g : Good C k L) :
    Good C k N := by
  intro A B e
  obtain ⟨U,V,m,z⟩ := g (L.take A.length) (L.drop A.length) (List.take_append_drop _ _).symm
  refine ⟨N.take U.length,N.drop U.length,(List.take_append_drop _ _).symm,?_⟩
  refine le_trans ?_ (z.trans ?_)
  · have cut (a b h : ℕ) :
        phiAt k a b h N [] - phiAt k a b h (N.take U.length) (N.drop U.length) ≤
          phiAt k a b h L [] - phiAt k a b h U V := by
      rw [(mono a b h).2]
      apply sub_le_sub_left
      simpa only [m,List.take_left,List.drop_left] using (mono a b h).1 U.length
    exact rank_mono C (cut _ _ _) (cut _ _ _)
  · have cut (a b h : ℕ) :
        phiAt k a b h (L.take A.length) (L.drop A.length) ≤ phiAt k a b h A B := by
      simpa only [e,List.take_left,List.drop_left] using (mono a b h).1 A.length
    exact rank_mono C (cut _ _ _) (cut _ _ _)

private theorem minimizer (f : ℕ → ℤ) (n : ℕ) : ∃ i ≤ n, ∀ j ≤ n, f i ≤ f j := by
  induction n
  · exact ⟨0,le_rfl,fun _ e => by rw [Nat.eq_zero_of_le_zero e]⟩
  case succ n ih =>
    obtain ⟨i,p,h⟩ := ih
    by_cases b : f i ≤ f (n+1)
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases d : j=n+1
      · exact d.symm ▸ b
      exact h j (by omega)
    refine ⟨n+1,le_rfl,?_⟩
    intro j hj
    by_cases d : j=n+1
    · rw [d]
    exact le_trans (by omega) (h j (by omega))

theorem witness {L : List TRow} (g : Good C k L) :
    ∃ z : ℤ, z ≤ 0 ∧ (∀ A B, L = A ++ B → z ≤ score C k A B) ∧
      ∃ U V, L = U ++ V ∧ opposite C k L U V ≤ z := by
  let f (i : ℕ) := score C k (L.take i) (L.drop i)
  obtain ⟨i,_,h⟩ := minimizer f L.length
  refine ⟨f i,?_,?_,g (L.take i) (L.drop i) (List.take_append_drop _ _).symm⟩
  · have v := h 0 (Nat.zero_le _)
    simpa [f,score,rank,KS.phiAt_nil,C.zero] using v
  intro A B e
  have v := h A.length (by rw [e,List.length_append]; omega)
  simpa only [f,e,List.take_left,List.drop_left] using v

theorem signed_ge {x y z : ℤ} (hz : z ≤ 0) (h : z ≤ x) : z ≤ signed x y := by
  unfold signed
  split <;> omega
theorem signed_witness {x y z : ℤ} (h : z ≤ x) (t : y ≤ z) : -z ≤ signed x y := by
  unfold signed
  split <;> omega

end SuperpermLowerBounds.Seven
