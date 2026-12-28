import HingeReturn

/- Completeness of a single geometric row with tagged marks. The word
   induction follows LowerBounds.KSound by Jakub Halfar (Apache 2.0). -/
namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Packed
open S (DoorEq PermW)
open PS (Enc MInv)

def solid (B : ByteArray) : ByteArray :=
  ByteArray.mk (B.data.map fun c => if c == 1 then 1 else 0)

theorem solid_at (B : ByteArray) (i : ℕ) :
    (solid B).get! i = if B.get! i == 1 then 1 else 0 := by
  simp only [solid,S.get!_eq,Array.getElem?_map]
  cases B.data[i]? with
  | none => rfl
  | some c => rfl

theorem lit (ci nxt : ℕ → ℕ) (d : ℕ) (B : ByteArray) (m : ℕ) :
    lightScan (shape ci nxt d) B m = KS.scanLive ci nxt (solid B) 6 m d := by
  rw [← scan6_ok]
  have z : ∀ i, ((solid B).get! i != 0) = (B.get! i == 1) := by
    intro i
    rw [solid_at]
    split <;> simp_all
  have tail : ∀ a : Bool, (if a then true else false) = a := by
    intro a; cases a <;> rfl
  simp only [lightScan,shape,scan6,more,z,tail]
  rfl

def climb (ci nxt : ℕ → ℕ) (fn : Call) (top : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ByteArray → ByteArray
  | 0,_,_,_,B => B
  | n+1,m,d,z,B => Hinge.point fn top (fun a z' B' => climb ci nxt fn top n a (nxt d) z' B')
    n (ci d) d m z B

variable {enc : List ℕ → ℕ} {ci nxt : ℕ → ℕ} {s3 s4 : ℕ → List ℕ} {jl : List ℕ} {st : ℕ}
    {fn : Call} {top occ : ℕ} {B : ByteArray} {used : Words}

theorem visible_solid (h : Visible enc ci B top occ used) : MInv enc ci (solid B) used := by
  obtain ⟨sel,a,b⟩ := h
  intro i hi
  rw [solid_at] at hi
  split at hi
  · rename_i h
    exact b i (.inr (by rw [beq_iff_eq.mp h]; exact a.one))
  contradiction

theorem climb_step (n m d z : ℕ) (B : ByteArray) :
    climb ci nxt fn top (n+1) m d z B =
      if m = 0 then B
      else if busy z (B.get! (ci d)) then B
      else
        let z' := activate z (B.get! (ci d))
        let T := B.set! (ci d) 1
        let Z := if m % 2 = 1 then fn n d top z' T else T
        if Z.size = 0 then Z else
          (climb ci nxt fn top n (m/2) (nxt d) z' Z).set! (ci d) (B.get! (ci d)) := by
  rw [climb]
  simp only [Hinge.point,beq_iff_eq]

theorem climb_found (E : Enc 7 enc ci nxt s3 s4 jl st) (ok : Orderly fn) :
    ∀ (R : Words) (n m : ℕ) (v : List ℕ) (B : ByteArray) (used : Words) (occ : ℕ),
      R.length ≤ n → m / 2^R.length % 2 = 1 →
      (∀ w ∈ v::R, PermW 7 w) → (v::R).IsChain (DoorEq 7) →
      Visible enc ci B top occ used → (∀ u ∈ used, PermW 7 u) →
      (∀ u ∈ used, ∀ w ∈ v::R, ¬ u ~r w) → (v::R).Pairwise (fun a b => ¬ a ~r b) →
      (∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
        (fn (n-R.length) (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0) →
      (climb ci nxt fn top (n+1) m (enc v) occ B).size = 0 := by
  intro R
  induction R with
  | nil =>
      intro n m v B used z _ bit perm _ viz words fresh _ fin
      obtain ⟨free,mark⟩ := viz.extend E words (perm v List.mem_cons_self)
        (fun u hu => fresh u hu v List.mem_cons_self)
      have b : m%2=1 := by simpa using bit
      have nz : m ≠ 0 := by omega
      have hit : (fn n (enc v) top (activate z (B.get! (ci (enc v)))) (B.set! (ci (enc v)) 1)).size = 0 :=
        fin _ _ _ mark
      rw [climb_step]
      simp only [nz,b,free,hit,↓reduceIte,Bool.false_eq_true]
  | cons w R ih =>
      intro n m v B used z len bit perm door viz words fresh pw fin
      obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by simp only [List.length_cons] at len; omega⟩
      have pv := perm v List.mem_cons_self
      obtain ⟨free,mark⟩ := viz.extend E words pv (fun u hu => fresh u hu v List.mem_cons_self)
      have dc := List.isChain_cons_cons.mp door
      have pc := List.pairwise_cons.mp pw
      have ext : ∀ u ∈ used ++ [v], PermW 7 u := by
        intro u hu
        rcases List.mem_append.mp hu with a|a
        · exact words u a
        rwa [List.mem_singleton.mp a]
      have nz : m ≠ 0 := by intro h; simp [h] at bit
      have b : m / 2 / 2^R.length % 2 = 1 := by
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm,←Nat.pow_succ]
        exact bit
      let g := activate z (B.get! (ci (enc v)))
      let T := B.set! (ci (enc v)) 1
      let Z := if m % 2 = 1 then fn (j+1) (enc v) top g T else T
      have next : Visible enc ci Z top g (used++[v]) := by
        unfold Z
        split
        · exact mark.sub (ok _ _ _ _ _)
        exact mark
      rw [climb_step]
      simp only [nz,free,↓reduceIte,Bool.false_eq_true]
      by_cases endNow : Z.size = 0
      · rw [ite_eq_left endNow]
        exact endNow
      rw [ite_eq_right endNow,ByteArray.size_set!,E.nxt_eq _ _ pv dc.1]
      apply ih j (m/2) w Z (used++[v]) g (by simp only [List.length_cons] at len; omega) b
        (fun u hu => perm u (List.mem_cons_of_mem _ hu)) dc.2 next ext (by
          intro u hu t ht
          rcases List.mem_append.mp hu with a|a
          · exact fresh _ a _ (List.mem_cons_of_mem _ ht)
          rw [List.mem_singleton.mp a]
          exact pc.1 _ ht) pc.2
      intro t z' X good
      have e : used ++ [v] ++ w::R = used ++ v::w::R := by simp
      rw [e] at good
      simpa only [List.getLast_cons (List.cons_ne_nil w R),List.length_cons,
        Nat.succ_sub_succ_eq_sub] using fin t z' X good

theorem strip_found (E : Enc 7 enc ci nxt s3 s4 jl st) (ok : Orderly fn)
    {R : Words} {m : ℕ} {v : List ℕ}
    (len : R.length ≤ 5) (bit : m / 2^R.length % 2 = 1)
    (perm : ∀ w ∈ v::R, PermW 7 w) (door : (v::R).IsChain (DoorEq 7))
    (viz : Visible enc ci B top occ used) (words : ∀ u ∈ used, PermW 7 u)
    (fresh : ∀ u ∈ used, ∀ w ∈ v::R, ¬ u ~r w) (pw : (v::R).Pairwise (fun a b => ¬ a ~r b))
    (fin : ∀ t z Z, Visible enc ci Z t z (used ++ v::R) →
      (fn (5-R.length) (enc ((v::R).getLast (List.cons_ne_nil _ _))) t z Z).size = 0) :
    (strip (row ci nxt (enc v)) fn top occ m B).size = 0 := by
  have see := KS.scanLive_true E R 5 m v (solid B) used len bit perm door (visible_solid viz) words fresh
  unfold strip row
  rw [lit,ite_eq_left see]
  exact climb_found E ok R 5 m v B used occ len bit perm door viz words fresh pw fin

end SuperpermLowerBounds.Seven.Ports.Hinge
