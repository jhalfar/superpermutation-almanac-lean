-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.ActiveTurn

/-! Build guides by restricting a deterministic collection of
sweeps to one check value and one checksum. For lower bounds on selection one can
work at an arbitrary cut before restricting. -/
namespace Barrier.Lift
noncomputable section
open Gap Circle
open scoped Classical
variable {α : Type} {g k : ℕ} {Q : Rule α (Fin g)} {u v : Local α g} {a b j : Fin g}
  {C H : Course (Local α g) g} {L : Trace (Local α g) g} {M : Mask g}

structure Pilot (α : Type) (g : ℕ) where
  path : Mask g → Course (Local α g) g → Prop
  period : ℕ
  clock : Mask g → Local α g → ℕ

namespace Pilot
variable (p : Pilot α g)

def firing (M : Mask g) (u : Local α g) (b : Fin g) :=
  ∃ C, p.path M C ∧ C.fired u b
def into (M : Mask g) (u : Local α g) (a : Fin g) :=
  ∃ C, p.path M C ∧ C.landed u a
def across (M : Mask g) (u : Local α g) (a b : Fin g) :=
  p.into M u a ∧ p.firing M u b
def has (M : Mask g) (u : Local α g) := ∃ C, p.path M C ∧ C.cut u
def initial (M : Mask g) (u : Local α g) := ∃ C, p.path M C ∧ C.s=u

structure Valid (Q : Rule α (Fin g)) (k : ℕ) (fee : Mask g → Local α g → Triad.Cylinder.Banks.Receipt) : Prop where
  billed : ∀ M C, p.path M C → ∀ u, C.cut u → fee M C.s = fee M u
  active : ∀ M C, p.path M C → Active Q M C
  sorted : ∀ M C, p.path M C → C.ordered
  long : ∀ M C, p.path M C → 2≤C.path.length
  simple : ∀ M C, p.path M C → C.simple
  history : ∀ M C H u, p.path M C → p.path M H → C.source u → H.source u → C=H
  inverse : ∀ M C H, p.path M C → p.path M H → C.t=H.t → C=H
  cycle : ∀ M C, p.path M C → k^2≤p.period ∧ 0<p.period ∧
    p.clock M C.s<p.period ∧ p.clock M C.t=(p.clock M C.s+1)%p.period
  separate : ∀ M u a b, p.across M u a b → a≠b
  same : ∀ M u a b c d, p.across M u a b → p.across M u c d → a=c ∧ b=d
  crossing : ∀ M u v a b c d l, p.across M u a b → p.across M v c d → Act Q u l v → fee M u=fee M v →
    Visits a.val b.val ⟨l.val,2⟩ → Visits c.val d.val ⟨l.val,0⟩ → False

def restrict (Q : Rule α (Fin g)) (z : Value)
    (fee : Mask g → Local α g → Triad.Cylinder.Banks.Receipt) (ψ : Triad.Cylinder.Banks.Receipt) : Guide α g :=
  ⟨Q,z,fun M C => p.path M C ∧ C.s.check Q=z ∧ fee M C.s=ψ,p.period,p.clock⟩

variable {p} {z : Value} {fee : Mask g → Local α g → Triad.Cylinder.Banks.Receipt} {ψ : Triad.Cylinder.Banks.Receipt}
theorem across_of (h : (p.restrict Q z fee ψ).run M u a b) : p.across M u a b := by
  obtain ⟨⟨_,⟨t,_⟩,r⟩,⟨_,⟨v,_⟩,e⟩⟩ := h
  exact ⟨⟨_,t,r⟩,_,v,e⟩

theorem Valid.collected (h : p.Valid Q k fee) (r : (p.restrict Q z fee ψ).run M u a b) :
    fee M u=ψ := by
  obtain ⟨C,⟨m,_,d⟩,q⟩ := Guide.outgoing.cut r.2
  exact (h.billed _ _ m _ q).symm.trans d

theorem Valid.ok (h : p.Valid Q k fee) (z : Value) (ψ : Triad.Cylinder.Banks.Receipt) : (p.restrict Q z fee ψ).OK k := by
  refine ⟨fun _ _ r => (h.active _ _ r.1).follows,
    fun _ _ r _ m => ((h.active _ _ r.1).steps _ m).1.rot,
    fun _ _ r => h.sorted _ _ r.1,fun _ _ r => h.long _ _ r.1,fun _ _ r => h.simple _ _ r.1,
    fun _ _ _ _ r s => h.history _ _ _ _ r.1 s.1,fun _ _ _ r s => h.inverse _ _ _ r.1 s.1,
    fun _ _ r => h.cycle _ _ r.1,?_,?_,?_,?_,?_⟩
  · intro _ _ r
    obtain ⟨C,⟨r,d,_⟩,q⟩ := r
    exact ((h.active _ _ r).constant q).2.symm.trans d
  · intro _ _ _ r
    obtain ⟨C,⟨r,_⟩,d,t,_,rfl⟩ := r
    exact ((h.active _ _ r).steps _ t).2
  · exact fun _ _ _ _ r => h.separate _ _ _ _ (across_of r)
  · exact fun _ _ _ _ _ _ r t => h.same _ _ _ _ _ _ (across_of r) (across_of t)
  exact fun _ _ _ _ _ _ _ _ r t a b e =>
    h.crossing _ _ _ _ _ _ _ _ (across_of r) (across_of t) ⟨e,a,b⟩
      ((h.collected r).trans (h.collected t).symm)

theorem Valid.select (h : p.Valid Q k fee) (r : p.has M u) :
    (p.restrict Q (u.check Q) fee (fee M u)).select M u := by
  obtain ⟨C,a,b⟩ := r
  exact ⟨C,⟨a,((h.active _ _ a).constant b).2,h.billed _ _ a _ b⟩,b⟩

theorem Valid.resume (h : p.Valid Q k fee) (r : (p.restrict Q z fee ψ).blocked u W) :
    ∃ M C, p.path M C ∧ M≤W ∧ C.t=u ∧ ¬p.initial M u := by
  obtain ⟨M,C,⟨c,e,t⟩,m,rfl,no⟩ := r
  refine ⟨_,_,c,m,rfl,?_⟩
  rintro ⟨H,f,d⟩
  refine no ⟨H,⟨f,?_,?_⟩,d⟩
  · rw [d]
    exact ((h.active _ _ c).constant (v:=C.t) (.inl rfl)).2.symm.trans e
  rw [d]
  exact (h.billed _ _ c _ (.inl rfl)).symm.trans t

end Pilot
end
end Barrier.Lift
