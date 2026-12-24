-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.RecordCode
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-! The two rows of the header contain x and x²+1 in the field of
3^9 elements. Its difference determines both operands. Labels
outside the counted range also have a private coordinate. -/

namespace Barrier.Marker
noncomputable section
open Ledger Finset
open scoped Classical
abbrev Label := ℕ × ℕ
abbrev Phase := ℕ × ℕ

def serial (p : Label) : ℕ :=
  if p.1<64 ∧ p.2<306 then 64*p.2+p.1 else 64*306+Nat.pair p.1 p.2

theorem serial_injective : Function.Injective serial := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [serial] at h
  split_ifs at h
  · have : i=k ∧ j=l := by omega
    exact Prod.ext this.1 this.2
  · omega
  · omega
  · have p : Nat.pair i j=Nat.pair k l := by omega
    have e := Nat.pair_eq_pair.mp p
    exact Prod.ext e.1 e.2

def trit (m i : ℕ) : Digit := ↑(m/3^i)

theorem trit_next (m i : ℕ) : trit (m/3) i = trit m (i+1) := by
  rw [trit,trit,Nat.div_div_eq_div_mul,pow_succ']

theorem trit_ext {m n : ℕ} (e : ∀ i, trit m i = trit n i) : m=n := by
  generalize h : m+n=k
  induction k using Nat.strong_induction_on generalizing m n with
  | h k ih =>
    have r := congrArg ZMod.val (e 0)
    simp only [trit,pow_zero,Nat.div_one,ZMod.val_natCast] at r
    have q : ∀ i, trit (m/3) i = trit (n/3) i := by
      intro i
      rw [trit_next,trit_next,e]
    by_cases v : k=0
    · omega
    have t : m/3+n/3<k := by omega
    have a := ih _ t q rfl
    omega

def tagTrit (p : Label) (i : ℕ) := trit (serial p) i

theorem letter_ext {p q : Label} (e : ∀ i, tagTrit p i = tagTrit q i) : p=q :=
  serial_injective (trit_ext e)

theorem letter_tail {p : Label} (h : p.1<64) (v : p.2<306) {i : ℕ} (u : 9 ≤ i) :
    tagTrit p i=0 := by
  have t : serial p<3^9 := by rw [serial,ite_eq_left (And.intro h v)];omega
  have m := t.trans_le (Nat.pow_le_pow_right (by decide) u)
  rw [tagTrit,trit,Nat.div_eq_of_lt m,Nat.cast_zero]

abbrev F9 := GaloisField 3 9

def fieldCoords : F9 ≃ₗ[Digit] (Fin 9 → Digit) :=
  (Module.finBasisOfFinrankEq Digit F9 (GaloisField.finrank 3 (by decide : 9 ≠ 0))).equivFun

def embed (p : Label) : F9 := fieldCoords.symm fun i => tagTrit p i

theorem read_embed (p : Label) (i : Fin 9) : fieldCoords (embed p) i = tagTrit p i := by
  simp only [embed, LinearEquiv.apply_symm_apply]

theorem square_diff (x y : F9) : x*x+1-(y*y+1) = (x-y)*(x+y) := by
  ring

theorem product_comm (x y : F9) : x*y=y*x := mul_comm _ _

def unit (p : Label) : Label → Digit
  | (0,j) => tagTrit p j
  | (1,j) => if h : j < 9 then fieldCoords (embed p * embed p + 1) ⟨j,h⟩ else 0
  | (i+2,j) => if 3^9 ≤ serial p ∧ (i,j)=p then 1 else 0

theorem unit_injective : Function.Injective unit := by
  intro p q eq
  exact letter_ext fun i => congrFun eq (0,i)

theorem trit_cancel : ∀ a b c : Digit, a≠0 → a*b=a*c → b=c := by decide

theorem pair_ext : ∀ a b c d : Digit, b-a=d-c → b+a=d+c → a=c ∧ b=d := by decide

theorem short_inj {a b : Label} (ha : serial a < 3^9) (hb : serial b < 3^9)
    (e : embed a = embed b) : a=b := by
  apply letter_ext
  intro i
  by_cases hi : i < 9
  · rw [← read_embed a ⟨i,hi⟩, ← read_embed b ⟨i,hi⟩, e]
  have h := Nat.pow_le_pow_right (show 0<3 by decide) (Nat.le_of_not_gt hi)
  simp only [tagTrit,trit,Nat.div_eq_of_lt (ha.trans_le h),Nat.div_eq_of_lt (hb.trans_le h),
    Nat.cast_zero]

theorem high_head {a b c d : Label} (cd : c≠d)
    (eq : ∀ k, unit b k - unit a k = unit d k - unit c k)
    (hc : 3^9 ≤ serial c) : a=c ∧ b=d := by
  have t := eq (c.1+2,c.2)
  have e : a=c := by
    by_contra h
    simp only [unit, Prod.mk.eta, hc, cd, Ne.symm h, and_false, ite_false, and_self, ite_true] at t
    split at t <;> revert t <;> decide
  subst a
  exact ⟨rfl,unit_injective (funext fun k => sub_left_inj.mp (eq k))⟩

theorem low_head {a b c d : Label} (cd : c≠d)
    (eq : ∀ k, unit b k - unit a k = unit d k - unit c k)
    (ha : serial a < 3^9) (hb : serial b < 3^9)
    (hc : serial c < 3^9) (hd : serial d < 3^9) : a=c ∧ b=d := by
  have l : embed b - embed a = embed d - embed c := by
    apply fieldCoords.injective
    rw [map_sub,map_sub]
    funext j
    rw [Pi.sub_apply,Pi.sub_apply,read_embed,read_embed,read_embed,read_embed]
    exact eq (0,j)
  have q : embed b * embed b + 1 - (embed a * embed a + 1) =
           embed d * embed d + 1 - (embed c * embed c + 1) := by
    apply fieldCoords.injective
    rw [map_sub,map_sub]
    funext j
    simpa only [unit, dite_eq_left j.isLt, Pi.sub_apply] using eq (1,j)
  rw [square_diff,square_diff,l] at q
  have nz : embed d - embed c ≠ 0 := sub_ne_zero.mpr fun h => cd (short_inj hc hd h.symm)
  have add := mul_left_cancel₀ nz q
  have u := congrArg fieldCoords add
  have v := congrArg fieldCoords l
  rw [map_add,map_add] at u
  rw [map_sub,map_sub] at v
  have r (i : Fin 9) := pair_ext _ _ _ _ (congrFun v i) (congrFun u i)
  exact ⟨short_inj ha hc (fieldCoords.injective (funext fun i => (r i).1)),
    short_inj hb hd (fieldCoords.injective (funext fun i => (r i).2))⟩

theorem header {a b c d : Label} (cd : c≠d)
    (eq : ∀ k, unit b k - unit a k = unit d k - unit c k) : a=c ∧ b=d := by
  have ab : a≠b := by
    intro h
    subst b
    apply cd
    apply unit_injective
    funext k
    exact (sub_eq_zero.mp ((eq k).symm.trans (sub_self _))).symm
  have rev (k : Label) : unit a k - unit b k = unit c k - unit d k := by
    rw [← neg_sub,eq,neg_sub]
  by_cases ha : 3^9 ≤ serial a
  · have u := high_head ab (fun k => (eq k).symm) ha
    exact ⟨u.1.symm,u.2.symm⟩
  by_cases hb : 3^9 ≤ serial b
  · have u := high_head ab.symm (fun k => (rev k).symm) hb
    exact ⟨u.2.symm,u.1.symm⟩
  by_cases hc : 3^9 ≤ serial c
  · exact high_head cd eq hc
  by_cases hd : 3^9 ≤ serial d
  · exact And.symm (high_head cd.symm rev hd)
  exact low_head cd eq (lt_of_not_ge ha) (lt_of_not_ge hb) (lt_of_not_ge hc) (lt_of_not_ge hd)

theorem unit_tail {z : Label} (h : z.1<64) (v : z.2<306)
    (k : Label) (p : ¬((k.1=0 ∧ k.2<9) ∨ (k.1=1 ∧ k.2<9))) : unit z k=0 := by
  rcases k with ⟨_|(_|i),j⟩
  · have y : ¬j<9 := fun t => p (.inl ⟨rfl,t⟩)
    exact letter_tail h v (by omega)
  · have y : ¬j<9 := fun t => p (.inr ⟨rfl,t⟩)
    simp only [unit, dite_eq_right y]
  have e : serial z<3^9 := by rw [serial,ite_eq_left (And.intro h v)]; omega
  simp only [unit,not_le.mpr e,false_and,ite_false]

theorem spare_ne (a b : Label) : unit b-unit a ≠ unit (0,0) := by
  intro l
  have t (i : ℕ) : tagTrit b i - tagTrit a i = tagTrit (0,0) i := congrFun l (0,i)
  have z (i : ℕ) : tagTrit (0,0) i = 0 := by
    simp [tagTrit,trit,serial]
  have e : b=a := letter_ext fun i => sub_eq_zero.mp ((t i).trans (z i))
  rw [e,sub_self] at l
  have u : fieldCoords (embed (0,0) * embed (0,0) + 1) = 0 := by
    funext j
    have r := congrFun l.symm (1,j)
    simpa only [unit,dite_eq_left j.isLt,Pi.zero_apply] using r
  have y : embed (0,0) = 0 := by
    apply fieldCoords.injective
    rw [map_zero]
    funext j
    rw [read_embed]
    exact z j
  rw [y,zero_mul,zero_add,← map_zero fieldCoords] at u
  exact one_ne_zero (fieldCoords.injective u)

structure Face where
  time : ℕ
  kind : ℕ
  level : ℕ

def Face.label (a : Face) : Label := (a.time%64,a.kind)
def Face.phase (a : Face) : Phase := (a.kind,a.level)
def Face.parity (a : Face) := a.time%2

abbrev Latent := Phase → Stream

def park (a : Face) (x : Latent) : Latent :=
  fun p => if p=a.phase then 0 else x p

def showAt (a : Face) (v : Stream) : ℕ → Stream :=
  fun i => if i=a.parity then v else 0

def incAt (p : Phase) (v : Stream) : Latent := fun k => if k=p then v else 0

structure Tag (S : Type*) where
  face : Face
  hidden : Latent
  value : S
  live : ∀ p, hidden p ≠ 0

structure Move {S : Type*} (enc : Phase → Stream → S → Stream) (x y : Tag S)
    (a b : Face) (old new : Stream) (u v : S) : Prop where
  kind : a.kind≠b.kind
  clock : b.time=a.time+1
  label : ∀ k, unit y.face.label k - unit x.face.label k = unit b.label k - unit a.label k
  phase : ∀ k, park y.face y.hidden k - park x.face x.hidden k =
    incAt a.phase old k - incAt b.phase new k
  copies : ∀ i,
    showAt y.face (enc y.face.phase (y.hidden y.face.phase) y.value) i -
      showAt x.face (enc x.face.phase (x.hidden x.face.phase) x.value) i =
    showAt b (enc b.phase new v) i - showAt a (enc a.phase old u) i

variable {S : Type*} {enc : Phase → Stream → S → Stream} {x y : Tag S}
  {a b : Face} {old new : Stream} {u v : S}

namespace Move

variable (m : Move enc x y a b old new u v)
include m

theorem headers : x.face.label=a.label ∧ y.face.label=b.label :=
  header (fun e => m.kind (congrArg Prod.snd e)) m.label

theorem phases : x.face.phase=a.phase ∧ y.face.phase=b.phase := by
  obtain ⟨l,r⟩ := m.headers
  have h : x.face.kind=a.kind := congrArg Prod.snd l
  have k : y.face.kind=b.kind := congrArg Prod.snd r
  have xy : x.face.phase ≠ y.face.phase := fun e =>
    m.kind (h.symm.trans ((congrArg Prod.fst e).trans k))
  have xb : x.face.phase ≠ b.phase := fun e =>
    m.kind (h.symm.trans (congrArg Prod.fst e))
  have ya : y.face.phase ≠ a.phase := fun e =>
    m.kind ((congrArg Prod.fst e.symm).trans k)
  constructor
  · by_contra xa
    have z := m.phase x.face.phase
    simp only [park,incAt,ite_eq_right xy,ite_eq_right xb,ite_eq_right xa,ite_true,sub_zero] at z
    exact y.live _ z
  by_contra yb
  have z := m.phase y.face.phase
  simp only [park,incAt,ite_eq_right xy.symm,ite_eq_right ya,ite_eq_right yb,
    ite_true,sub_zero,zero_sub,neg_eq_zero] at z
  exact x.live _ z

theorem uncopy (injective : ∀ p i j r s, enc p i r = enc p j s → i=j ∧ r=s) :
    x.hidden x.face.phase=old ∧ x.value=u ∧ y.hidden y.face.phase=new ∧ y.value=v := by
  have l : x.face.time%64=a.time%64 := congrArg Prod.fst m.headers.1
  have r : y.face.time%64=b.time%64 := congrArg Prod.fst m.headers.2
  have e := m.clock
  have p : x.face.parity=a.parity := by unfold Face.parity; omega
  have q : y.face.parity=b.parity := by unfold Face.parity; omega
  have ne : a.parity ≠ b.parity := by unfold Face.parity; omega
  have atA := m.copies a.parity
  have atB := m.copies b.parity
  simp only [showAt,p,q,ite_eq_right ne,ite_eq_right ne.symm,ite_true,
    sub_zero,zero_sub,neg_inj] at atA atB
  obtain ⟨s,t⟩ := m.phases
  rw [← s] at atA
  rw [← t] at atB
  exact ⟨(injective _ _ _ _ _ atA).1,(injective _ _ _ _ _ atA).2,injective _ _ _ _ _ atB⟩

theorem latent (inj : ∀ p i j r s, enc p i r = enc p j s → i=j ∧ r=s) :
    x.hidden=y.hidden := by
  obtain ⟨s,t⟩ := m.phases
  obtain ⟨l,_,r,_⟩ := m.uncopy inj
  rw [s] at l
  rw [t] at r
  funext k
  have z := m.phase k
  have ne : a.phase ≠ b.phase := fun e => m.kind (congrArg Prod.fst e)
  by_cases e : k=a.phase
  · subst k
    simpa only [park,incAt,s,t,ite_eq_right ne,ite_true,sub_zero,← l,eq_comm] using z
  by_cases h : k=b.phase
  · subst k
    simpa only [park,incAt,s,t,ite_eq_right ne.symm,ite_true,zero_sub,neg_inj,← r] using z
  simpa only [park,incAt,s,t,ite_eq_right h,ite_eq_right e,sub_self,
    sub_eq_zero,eq_comm] using z

end Move
end
end Barrier.Marker
