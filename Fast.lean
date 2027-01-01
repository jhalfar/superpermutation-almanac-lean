import TabC

/-!
The search of `Raw` as an ordinary compiled program, for `native_decide`. It visits the same states with the same tests; `FastOK` proves
that its answer `true` gives the same statement (`Good`) about the walks. The prices, paths and numbers of the certificates are data.
-/
namespace N7.Fast

def getC : T → Nat → Nat
  | .lf v, _ => v
  | .nd a b, x => if x % 2 = 0 then getC a (x/2) else getC b (x/2)

def blC (t : T) (x i : Nat) : Nat := (getC t x >>> (4614 + 10*i)) &&& 1023
def lsC (t : T) (x i : Nat) : Nat := (getC t x >>> (769*i)) &&& 8191
def scC (t : T) (x j : Nat) : Nat := (getC t x >>> (4674 + 13*j)) &&& 8191
def mkC (bl : Nat → Nat) : Nat → Nat
  | 0 => 2^(bl 0)
  | e+1 => mkC bl e ||| 2^(bl (e+1))

/-- a table of `n` rows and `m` columns -/
def tabOf (n m : Nat) (f : Nat → Nat → Nat) : Array Nat := Array.ofFn (n := n*m) fun i => f (i.1/m) (i.1%m)

structure Tabs where
  bl : Array Nat
  ls : Array Nat
  sc : Array Nat
  ms : Array Nat
def tabs (t : T) : Tabs := ⟨tabOf 5040 6 (blC t), tabOf 5040 6 (lsC t), tabOf 5040 5 (scC t), tabOf 5040 6 fun x => mkC (blC t x)⟩
def tF : Tabs := tabs trF
def tB : Tabs := tabs trB

def prC (PR c : Nat) : Nat := (PR >>> (9*c)) &&& 511
def psC (p : Array Nat) (bl : Nat → Nat) : Nat → Nat
  | 0 => p.getD (bl 0) 0
  | e+1 => psC p bl e + p.getD (bl (e+1)) 0
/-- sums of prices of all rows -/
def sums (t : Tabs) (PR : Nat) : Array Nat :=
  let p := tabOf 720 1 fun c _ => prC PR c
  tabOf 5040 6 fun x => psC p fun i => t.bl.getD (6*x+i) 0

/-- one search: tables, sums of prices, ups `A` and downs `D` of the counter by length, `s`, target `T`, price of a row, limit -/
structure Env where
  t : Tabs
  ps : Array Nat
  A : Array Nat
  D : Array Nat
  s : Nat
  T : Nat
  kap : Nat
  G : Nat

/-- the row of `e+1` blocks from the word `x` -/
def lane (E : Env) (f : Nat → Nat → Nat → Nat → Bool) (U u z x e : Nat) : Bool :=
  let q := z + E.ps.getD (6*x+e) 0
  if q ≤ E.kap then true else
  let a := u + E.A.getD e 0
  let d := E.D.getD e 0
  if a < d + E.s then true else
  let m := E.t.ms.getD (6*x+e) 0
  if U &&& m = 0 then f (U+m) (a-d) (q-E.kap) (E.t.ls.getD (6*x+e) 0) else true

def link (E : Env) (f : Nat → Nat → Nat → Nat → Bool) (U u z x : Nat) : Bool :=
  lane E f U u z x 5 && (lane E f U u z x 4 && (lane E f U u z x 3 && (lane E f U u z x 2 && (lane E f U u z x 1 && lane E f U u z x 0))))

def srch (E : Env) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, U, u, z, y => (decide (u < E.T) || decide (z ≤ E.G)) &&
      (link E (srch E n) U u z (E.t.sc.getD (5*y) 0) && (link E (srch E n) U u z (E.t.sc.getD (5*y+1) 0) &&
      (link E (srch E n) U u z (E.t.sc.getD (5*y+2) 0) && (link E (srch E n) U u z (E.t.sc.getD (5*y+3) 0) &&
       link E (srch E n) U u z (E.t.sc.getD (5*y+4) 0)))))

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allN f n

def six (v : Nat) : Array Nat := #[v,v,v,v,v,v]
def holes (b : Nat) : Array Nat := #[b*5,b*4,b*3,b*2,b*1,b*0]
def envN (PR kap G : Nat) : Env := ⟨tF,sums tF PR,six 0,six 0,0,0,kap,G⟩
def envR (b T PR kap G : Nat) : Env := ⟨tF,sums tF PR,six 50,holes b,1,T,kap,G⟩
def envL (b PR kap G : Nat) : Env := ⟨tB,sums tB PR,holes b,six 50,0,0,kap,G⟩

def riC (r : Nat) : Nat := getC rg r
def rwC (r j : Nat) : Nat := (riC r >>> (780 + 13*j)) &&& 8191
def rbC (r j : Nat) : Nat := (riC r >>> (720 + 10*j)) &&& 1023
def rmC (r : Nat) : Nat := riC r &&& (2^720-1)
def rPC (PR r : Nat) : Nat := prC PR (rbC r 0) + (prC PR (rbC r 1) + (prC PR (rbC r 2) + (prC PR (rbC r 3) + (prC PR (rbC r 4) + prC PR (rbC r 5)))))

/-- one ring: fair prices, and no stretch from there above the limit -/
def ring (E : Env) (PR kap U r : Nat) : Bool :=
  let t := rPC PR r
  allN (fun j => decide (t ≤ kap + prC PR (rbC r j))) 6 &&
    (decide (t ≤ kap) || (decide (U &&& rmC r ≠ 0) || allN (fun j => srch E 1000 (U + rmC r) 0 (t-kap) (rwC r j)) 6))
def gapF (PR kap G U : Nat) : Bool :=
  let E := envN PR kap G
  allN (ring E PR kap U) 840

def sumC (PR : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prC PR n + sumC PR n
def psN (PR : Nat) (bl : Nat → Nat) : Nat → Nat
  | 0 => prC PR (bl 0)
  | e+1 => psN PR bl e + prC PR (bl (e+1))

/-- the beginning `p`: its blocks have price zero, and it ends in the state `U' u' y'` -/
def pathF (b PR U' u' y' : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], U, u, y => Nat.beq U U' && (Nat.beq u u' && Nat.beq y y')
  | i::p, U, u, y =>
    let x := scC trF y (i/6)
    let e := i%6
    Nat.ble (i+1) 30 && (Nat.beq (psN PR (blC trF x) e) 0 &&
      pathF b PR U' u' y' p (U + mkC (blC trF x) e) (u + 50 - b*(5-e)) (lsC trF x e))
def startF (b PR U' u' y' : Nat) (p : List Nat) : Bool :=
  Nat.beq (psN PR (blC trF 0) 5) 0 && pathF b PR U' u' y' p (mkC (blC trF 0) 5) 50 (lsC trF 0 5)

/-- a certificate; `PR = 0` and `kap = 0`: the beginning dies out by itself -/
structure Crt where
  p : List Nat
  kap : Nat
  G : Nat
  L : Nat
  U : Nat
  u : Nat
  y : Nat
  W : Nat
  z : Nat
  PR : Nat

def headF (M b q : Nat) (more : Bool) (c : Crt) : Bool :=
  startF b c.PR c.U c.u c.y c.p && (Nat.beq (sumC c.PR 720) c.W && (Nat.ble c.kap 4000 && (Nat.ble c.G 4000 && (Nat.ble c.L c.G &&
    (Nat.ble (c.U+1) (2^720) && (Nat.ble 1 q && (Nat.ble (c.z+c.G) 8191 && ((!more || Nat.ble c.G c.kap) && (Nat.ble (c.u+1) (2^20) &&
    (Nat.ble (c.y+1) 5040 && Nat.ble (c.kap*M + c.L + (q-1)*c.G + c.G + 1) (c.W + c.kap*(q+(c.p.length+1)) + c.z)))))))))))
def deadF (b T : Nat) (c : Crt) : Bool :=
  startF b 0 c.U c.u c.y c.p && (Nat.ble (c.y+1) 5040 && srch (envR b T 0 0 0) 1000 c.U c.u 1 c.y)
def good (M b T q : Nat) (more : Bool) (c : Crt) : Bool :=
  if c.kap = 0 then deadF b T c else
    headF M b q more c && (gapF c.PR c.kap c.G c.U && (srch (envL b c.PR c.kap c.G) 1000 c.U 0 (c.G-c.L) 0 &&
      (Nat.beq c.z 0 || srch (envR b T c.PR c.kap c.G) 1000 c.U c.u c.z c.y)))

/-- Does some path of `L` begin every way to go on? Where the sum has reached the target, the list `E` must have the chain that ends there. -/
def covEC (b T : Nat) : Nat → List (List Nat) → List (List Nat) → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | n+1, L, E, U, u, y =>
    (L.any fun l => l.isEmpty) || ((Nat.ble (u+1) T || (E.any fun l => l.isEmpty)) && allN (fun i =>
      let x := scC trF y (i/6)
      let e := i%6
      let m := mkC (blC trF x) e
      (Nat.beq (U &&& m) 0).not || (Nat.ble (u+50) (b*(5-e)) ||
        covEC b T n (L.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none)
          (E.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none)
          (U+m) (u+50-b*(5-e)) (lsC trF x e))) 30)
def coverE (b T n : Nat) (L E : List (List Nat)) : Bool := covEC b T n L E (mkC (blC trF 0) 5) 50 (lsC trF 0 5)

/-! The same search, faster: 720 used blocks as twelve machine words, and the 30 next rows of every word sorted by their prices. -/

structure Bits where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  w8 : UInt64
  w9 : UInt64
  w10 : UInt64
  w11 : UInt64
def wd (n i : Nat) : UInt64 := (n >>> (64*i)).toUInt64
def bits (n : Nat) : Bits := ⟨wd n 0,wd n 1,wd n 2,wd n 3,wd n 4,wd n 5,wd n 6,wd n 7,wd n 8,wd n 9,wd n 10,wd n 11⟩
def dis (a b : Bits) : Bool :=
  ((a.w0 &&& b.w0) ||| (a.w1 &&& b.w1) ||| (a.w2 &&& b.w2) ||| (a.w3 &&& b.w3) ||| (a.w4 &&& b.w4) ||| (a.w5 &&& b.w5) |||
   (a.w6 &&& b.w6) ||| (a.w7 &&& b.w7) ||| (a.w8 &&& b.w8) ||| (a.w9 &&& b.w9) ||| (a.w10 &&& b.w10) ||| (a.w11 &&& b.w11)) == 0
def join (a b : Bits) : Bits :=
  ⟨a.w0 ||| b.w0,a.w1 ||| b.w1,a.w2 ||| b.w2,a.w3 ||| b.w3,a.w4 ||| b.w4,a.w5 ||| b.w5,
   a.w6 ||| b.w6,a.w7 ||| b.w7,a.w8 ||| b.w8,a.w9 ||| b.w9,a.w10 ||| b.w10,a.w11 ||| b.w11⟩

/-- a next row: price, blocks, last word, length minus one -/
structure Nxt where
  g : Nat
  m : Bits
  nx : Nat
  e : Nat
def mB : Array Bits := Array.ofFn (n := 5040*6) fun i => bits (tF.ms.getD i.1 0)
def row (ps : Array Nat) (x e : Nat) : Nxt := ⟨ps.getD (6*x+e) 0,mB.getD (6*x+e) (bits 0),tF.ls.getD (6*x+e) 0,e⟩
def rows (ps : Array Nat) (y : Nat) : List Nxt := (List.range 30).map fun i => row ps (tF.sc.getD (5*y+i/6) 0) (i%6)
/-- the next rows of every word that keep clear of `V`, best first -/
def sorted (V : Bits) (ps : Array Nat) : Array (List Nxt) :=
  Array.ofFn (n := 5040) fun y => ((rows ps y.1).filter fun c => dis V c.m).mergeSort fun a b => decide (b.g ≤ a.g)
def top : List Nxt → Nat
  | [] => 0
  | c::_ => c.g

/-- All rows of a sorted list that fit, each with everything after it. A row after which no other can follow is not entered. -/
def go (E : Env) (S : Array (List Nxt)) : Nat → Bits → Nat → Nat → List Nxt → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, _, [] => true
  | n+1, U, u, z, c::t =>
    let q := z + c.g
    if q ≤ E.kap then true else
    let a := u + E.A.getD c.e 0
    let d := E.D.getD c.e 0
    if a < d + E.s then go E S n U u z t else
    if dis U c.m then
      if (decide (a-d < E.T) || decide (q-E.kap ≤ E.G)) then
        let l := S.getD c.nx []
        if q - E.kap + top l ≤ E.kap then go E S n U u z t
        else if go E S n (join U c.m) (a-d) (q-E.kap) l then go E S n U u z t else false
      else false
    else go E S n U u z t
def srchB (E : Env) (S : Array (List Nxt)) (U : Bits) (u z y : Nat) : Bool :=
  (decide (u < E.T) || decide (z ≤ E.G)) && go E S 30000 U u z (S.getD y [])

def ringB (E : Env) (S : Array (List Nxt)) (PR kap U r : Nat) : Bool :=
  let t := rPC PR r
  allN (fun j => decide (t ≤ kap + prC PR (rbC r j))) 6 &&
    (decide (t ≤ kap) || (decide (U &&& rmC r ≠ 0) ||
      (let V := bits (U + rmC r); allN (fun j => srchB E S V 0 (t-kap) (rwC r j)) 6)))
def gapB (S : Array (List Nxt)) (ps : Array Nat) (PR kap G U : Nat) : Bool :=
  let E : Env := ⟨tF,ps,six 0,six 0,0,0,kap,G⟩
  allN (ringB E S PR kap U) 840

/-- `good` with the faster search; the walks to the left are few and stay as they are -/
def goodB (M b T q : Nat) (more : Bool) (c : Crt) : Bool :=
  if c.kap = 0 then deadF b T c else
    headF M b q more c &&
      (let ps := sums tF c.PR
       let S := sorted (bits c.U) ps
       gapB S ps c.PR c.kap c.G c.U && (srch (envL b c.PR c.kap c.G) 1000 c.U 0 (c.G-c.L) 0 &&
        (Nat.beq c.z 0 || srchB ⟨tF,ps,six 50,holes b,1,T,c.kap,c.G⟩ S (bits c.U) c.u c.z c.y)))
def goodEB (M b q : Nat) (more : Bool) (c : Crt) : Bool :=
  headF M b q more c && (Nat.ble c.z c.G &&
    (let ps := sums tF c.PR
     gapB (sorted (bits c.U) ps) ps c.PR c.kap c.G c.U && srch (envL b c.PR c.kap c.G) 1000 c.U 0 (c.G-c.L) 0))

/-! How a certificate is written down. Nothing is proved about these functions: they make the numbers that the check then tests. -/

/-- path, kap, G, L, z, and the prices of the blocks that the path does not use, two in three letters (6 bits each, lowest first) -/
structure Pck where
  p : List Nat
  kap : Nat
  G : Nat
  L : Nat
  z : Nat
  s : String

/-- digits, capitals, small letters, point, underscore: 0 to 63 -/
def letter (s : ByteArray) (j : Nat) : Nat :=
  let c := (s.data.getD j 48).toNat
  if c = 46 then 62 else if c < 58 then c - 48 else if c < 91 then c - 55 else if c = 95 then 63 else c - 61
def price (s : ByteArray) (k : Nat) : Nat :=
  let j := 3*(k/2)
  let v := letter s j + 64*letter s (j+1) + 4096*letter s (j+2)
  if k%2 = 0 then v%512 else v/512
def prices (U : Nat) (s : ByteArray) : Nat :=
  ((List.range 720).foldl (fun (q : Nat × Nat) i => if U.testBit i then q else (q.1+1, q.2 ||| (price s q.1 <<< (9*i)))) (0,0)).2
def ends (b : Nat) : List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], U, u, y => (U,u,y)
  | i::p, U, u, y => let x := scC trF y (i/6); ends b p (U ||| mkC (blC trF x) (i%6)) (u + 50 - b*(5-i%6)) (lsC trF x (i%6))
def crt (b : Nat) (c : Pck) : Crt :=
  let e := ends b c.p (mkC (blC trF 0) 5) 50 (lsC trF 0 5)
  let PR := prices e.1 c.s.toUTF8
  ⟨c.p,c.kap,c.G,c.L,e.1,e.2.1,e.2.2,sumC PR 720,c.z,PR⟩
def goodP (M b T q : Nat) (more : Bool) (c : Pck) : Bool := goodB M b T q more (crt b c)
def goodEP (M b q : Nat) (more : Bool) (c : Pck) : Bool := goodEB M b q more (crt b c)
end N7.Fast
