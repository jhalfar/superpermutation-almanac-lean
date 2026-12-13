import Sharp.Patch

open Finset
namespace TwoErasures

variable {d s T U q D : ℕ}

abbrev Hamming (T s d : ℕ) := Fin T → Points s d
abbrev Walk (T d : ℕ) := Fin T → Path d

def Separated (P : Hamming T s d) : Prop :=
  ∀ x a : Fin s, ∀ i j : Fin T, (∀ l, l≠i → l≠j → P l x=P l a) → x=a

def Near (q : ℕ) (P Q : Hamming T s d) (a b : Fin s) : Prop :=
  ∀ j i, 2*|Q j b i-P j a i| < (q:ℤ)

def Valid (D : ℕ) (g : Vec s) : Prop := ∀ i, 0≤g i ∧ g i ≤ (D:ℤ)

structure Kit (T s d D U q : ℕ) where
  P : Hamming T s d
  Q : Hamming T s d
  N : Walk T d
  pos : 0<T
  Ps : ∀ j i, Small U (P j i)
  Qs : ∀ j i, Small U (Q j i)
  Ns : ∀ j z, Small U (N j z)
  sepP : Separated P
  sepQ : Separated Q
  step : ∀ j z, 0≤z → z+1≤(D:ℤ) → ∀ i, |N j (z+1) i - N j z i| ≤ 1
  inj : ∀ x y, 0≤x → x≤(D:ℤ) → 0≤y → y≤(D:ℤ) → (∀ j, N j x=N j y) → x=y

abbrev Color (T d U q : ℕ) :=
  ZMod q × (Fin T → Fin d → ZMod q) × (Fin T → Patch T U d)

def paint (K : Kit T s d D U q) (g w : Vec s) : Color T d U q :=
  (↑(agg (fun _ z => z) g), (fun j i => ↑(agg (fun l z => z*K.Q j l i) w)),
    fun j => patch U j (K.P j) (K.Q j) (K.N j) g w)

variable {g h v w : Vec s} {x a y b : Fin s} {u : ℤ}

theorem Move.scalar {q : ℕ} (m : Move g h x a u)
    (e : (agg (fun _ z => z) g : ZMod q) = ↑(agg (fun _ z => z) h)) :
    (q:ℤ) ∣ 1+u := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [←m.mass,change,Int.cast_sub,e,sub_self]

theorem Move.residue (n : Move v w y b u) (f : Vec s)
    (mass : (q:ℤ) ∣ 1+u)
    (e : (agg (fun i z => z*f i) w : ZMod q) = ↑(agg (fun i z => z*f i) v)) :
    (q:ℤ) ∣ f y-f b := by
  have de : (q:ℤ) ∣ f y+u*f b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [←n.weighted f,change,Int.cast_sub,e,sub_self]
  rw [show f y-f b=(f y+u*f b)-(1+u)*f b by ring]
  exact dvd_sub de (dvd_mul_of_dvd_left mass _)

/-- The two lane orders are deliberately opposite on the right and left inputs. -/
theorem decode (K : Kit T s d D U q)
    (vg : Valid D g) (vh : Valid D h)
    (m : Move g h x a u) (n : Move v w y b u) (close : Near q K.P K.Q a b)
    (color : paint K g w = paint K h v) :
    g=h ∧ v=w := by
  simp only [paint,Prod.mk.injEq] at color
  have mass := m.scalar color.1
  have res (j : Fin T) (i : Fin d) : (q:ℤ) ∣ K.Q j y i - K.Q j b i :=
    n.residue (fun l => K.Q j l i) mass (congrFun (congrFun color.2.1 j) i)
  have exactBlock (j : Fin T) : Exact j (K.P j) (K.Q j) (K.N j) g h v w :=
    decode_patch j _ _ _ (K.Ps j) (K.Qs j) (K.Ns j) m n (congrFun color.2.2 j)
  have unit (j : Fin T) (ne : x≠a) : ∀ i, |K.N j (h x) i - K.N j (g x) i| ≤ 1 := by
    rw [m.step ne]
    exact K.step j _ (vg x).1 ((m.step ne) ▸ (vh x).2)
  obtain ⟨i,hi⟩ := ramp_good K.pos (g x)
  obtain ⟨j,hj⟩ := ramp_good K.pos (v y)
  have both (l) (li : l≠i) (lj : l≠j) :=
    (exactBlock l).detect m n (hi l li) (hj l lj) (unit l) (close l) (res l)
  have ex := K.sepP x a i j (fun l li lj => (both l li lj).1)
  have ey := K.sepQ y b i j (fun l li lj => (both l li lj).2)
  subst x y
  have key := K.inj _ _ (vh a).1 (vh a).2 (vg a).1 (vg a).2
    (fun l => (exactBlock l).recover m n)
  have zero := m a
  simp [key] at zero
  refine ⟨(m.finish key).symm,(n.finish ?_).symm⟩
  have other := n b
  simp at other
  omega
#print axioms TwoErasures.decode
end TwoErasures
