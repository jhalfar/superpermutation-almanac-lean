import Interlace.Batch
import Interlace.Fuse
import Mathlib.Data.Fintype.Sum

/-! The density in a single trial is bounded below by an absolute
constant at every height. All bounds below use integer arithmetic. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
variable {s a b L M r : ℕ} [NeZero r] {I B C : Type} {c : Color}
namespace Arc

/- The two reflected copies of the triangle fill the rectangle exactly. -/
abbrev Rectangle (s L : ℕ) := Fin s × Fin (L+1) × Fin (L+2)

def reflect (e : 3*a+L=s) (u : Arc s a × Bool) : Rectangle s L := by
  let x := u.1
  let i := (x.p 1 - x.p 0 - a).toNat
  let j := (x.p 2 - x.p 1 - a).toNat
  have g : i+j ≤ L := by
    have := x.gaps
    unfold i j
    omega
  have z : (x.p 0).toNat < s := by
    have l := x.lo
    have := x.hi
    omega
  exact (⟨(x.p 0).toNat,z⟩,⟨if u.2 then L-i else i,by split <;> omega⟩,
    ⟨if u.2 then L+1-j else j,by split <;> omega⟩)

theorem reflect_inj (e : 3*a+L=s) : Function.Injective (reflect e) := by
  rintro ⟨x,b⟩ ⟨y,d⟩ h
  have p := x.gaps
  have q := y.gaps
  have gx := x.lo
  have gy := y.lo
  have c := congrArg (fun w => w.1.val) h
  have u := congrArg (fun w => w.2.1.val) h
  have v := congrArg (fun w => w.2.2.val) h
  dsimp only [reflect] at c u v
  cases b <;> cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] at u v
  · exact Prod.ext (same (x:=x) (y:=y) (by omega) (by omega) (by omega)) rfl
  · omega
  · omega
  exact Prod.ext (same (x:=x) (y:=y) (by omega) (by omega) (by omega)) rfl

def point (x : Fin s) (a i j : ℕ) (k : Color) : ℤ :=
  if k=0 then x.val else if k=1 then x.val+(a:ℤ)+i else x.val+(a:ℤ)+i+a+j

def triangle (e : 3*a+L=s) (x : Fin s) (i j : ℕ) (l : i+j ≤ L) : Arc s a := by
  refine ⟨point x a i j,by simp [point],by simp [point],?_⟩
  apply gap_ok
  · simp [point]
    omega
  · simp [point]
    omega
  simp [point]
  omega

theorem onto (e : 3*a+L=s) : Function.Surjective (reflect e) := by
  rintro ⟨x,i,j⟩
  by_cases b : i.val + j.val ≤ L
  · refine ⟨(triangle e x i.val j.val b,false),?_⟩
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    all_goals simp [reflect, triangle, point]
    all_goals omega
  refine ⟨(triangle e x (L-i.val) (L+1-j.val) (by omega),true),?_⟩
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  all_goals simp [reflect, triangle, point]
  all_goals omega

theorem exact_card (e : 3*a+L=s) :
    Fintype.card (Arc s a)*2 = s*((L+1)*(L+2)) := by
  have k := Fintype.card_congr (Equiv.ofBijective (reflect e) ⟨reflect_inj e,onto e⟩)
  simpa only [Rectangle,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using k

end Arc

namespace Pack
variable [Fintype I] (P : Pack s a I B C)

def lost := univ.filter (fun x => ¬P.hit x)
def dense (m : ℕ) := P.lost.card * 2^m ≤ 3^(Fintype.card I)

theorem repeated (r : ℕ) [NeZero r] : (P.series r).lost.card ≤ P.lost.card^r := by
  let f (x : ↥(P.series r).lost) (j : Fin r) : ↥P.lost :=
    ⟨Cylinder.Tile.sheet x.val j,mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp x.property).2 (series_hit.mpr ⟨j,e⟩)⟩⟩
  have v : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext a
    exact congrFun (congrArg Subtype.val (congrFun e a.1)) a.2
  simpa only [Fintype.card_pi_const,Fintype.card_coe] using Fintype.card_le_of_injective f v

variable [Fintype B]

theorem total : P.lost.card + Fintype.card B*Fintype.card (Arc s a)=3^(Fintype.card I) := by
  have e : univ.filter P.hit = univ.map P.put := by
    ext x
    simp [hit]
  have u := card_filter_add_card_filter_not (s:=univ) P.hit
  rw [e,card_map,card_univ,card_univ,Fintype.card_prod,Fintype.card_fun] at u
  rw [Nat.add_comm]
  simpa only [lost,Color,Fintype.card_fin] using u

end Pack
end
end Triad.Interlace
