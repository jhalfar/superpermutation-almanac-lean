import Seven.SixCover
import Seven.Middle

namespace SuperpermLowerBounds.Seven
open T5901J J16

def T7r : Prop := K16.JP (fun L => K16.R8 L ∧ K16.RNN L)
    [.seq 1, .seq 1, .ring, .ring] 62 70 3

def T7middle : Prop := K16.JP (fun L => K16.R8 L ∧ K16.RNN L)
    [.seq 1, .ring, .ring, .seq 1] 62 70 3

theorem middleRings (h : T7middle) : T7r := by
  intro ls hp hs hw
  cases hp with | @cons _ a _ _ p0 hp =>
  cases hp with | @cons _ b _ _ p1 hp =>
  cases hp with | @cons _ c _ _ p2 hp =>
  cases hp with | @cons _ d _ _ p3 hp =>
  cases hp
  have p : [a,c,d,b].Perm [a,b,c,d] := by
    exact .cons a ((List.Perm.cons c (List.Perm.swap b d [])).trans (List.Perm.swap b c [d]))
  obtain ⟨keep, rem, he, hlen, hpw⟩ := hs
  rw [← (p.map KS.valT).sum_eq]
  apply h _ (.cons p0 (.cons p2 (.cons p3 (.cons p1 .nil))))
  · exact ⟨keep, rem, (p.flatMap_right KS.blocksT).trans he, hlen, hpw⟩
  simpa only [(p.map KS.wtT).sum_eq] using hw

theorem middleJV (hT : KS.TableT) (hK : K16.TheoremK16)
    (h : Ev DRj [(2,0,0),(0,8,70),(0,8,70),(2,0,0)] sevenRules 62 70 3) :
    JV 7 ([(2,0,0),(0,8,70),(0,8,70),(2,0,0)].zip sevenRules.vcl) 62 70 3 := by
  obtain ⟨fuel, gs, hgs, hcov⟩ := h
  have hJ := jw_of_search (sm := 7) (by decide) (by decide) hgs (by decide)
    ⟨seq_okD hK (by norm_num), fun q _ => ringOK_D hT hK (by norm_num) q⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcov
  exact_mod_cast hJ

theorem middleJP (hT : KS.TableT) (hK : K16.TheoremK16)
    (h : Ev DRj [(2,0,0),(0,8,70),(0,8,70),(2,0,0)] sevenRules 62 70 3) : T7r := by
  apply middleRings
  unfold T7middle
  have rr := middleJV hT hK h
  exact jp_of_jv rr (.cons (rel_seq _) (.cons
    (rel_ring hK (by norm_num) (fun _ _ hP hH => ⟨hP.1, hH⟩)
       (fun _ _ hP => Or.inl hP.2) (fun _ _ _ => Or.inr rfl)) (.cons
    (rel_ring hK (by norm_num) (fun _ _ hP hH => ⟨hP.1, hH⟩)
       (fun _ _ hP => Or.inl hP.2) (fun _ _ _ => Or.inr rfl)) (.cons (rel_seq _) .nil))))

structure MiddleRuns : Prop where
  at0 : sevenPart 0 12 = false
  at12 : sevenPart 12 24 = false
  at24 : sevenPart 24 36 = false
  at36 : sevenPart 36 48 = false
  at48 : sevenPart 48 60 = false
  at60 : sevenPart 60 72 = false
  at72 : sevenPart 72 84 = false
  at84 : sevenPart 84 96 = false
  at96 : sevenPart 96 105 = false

theorem middleChecked (h : MiddleRuns) :
    Ev DRj [(2,0,0),(0,8,70),(0,8,70),(2,0,0)] sevenRules 62 70 3 := by
  refine ⟨400,sevenGates,by decide,?_⟩
  change J15.Cov 105 sevenPart
  have run0 := covBase sevenPart
  have run12 := covStep run0 h.at0
  have run24 := covStep run12 h.at12
  have run36 := covStep run24 h.at24
  have run48 := covStep run36 h.at36
  have run60 := covStep run48 h.at48
  have run72 := covStep run60 h.at60
  have run84 := covStep run72 h.at72
  have run96 := covStep run84 h.at84
  have run105 := covStep run96 h.at96
  exact run105

theorem middleBound (hT : KS.TableT) (hK : K16.TheoremK16)
    (h : MiddleRuns) : T7r := by
  exact middleJP hT hK (middleChecked h)

end SuperpermLowerBounds.Seven
