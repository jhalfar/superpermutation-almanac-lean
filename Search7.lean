import Fast

/-! Images of a few paths under renaming of the letters: can the sums of `n+1` disjoint chains reach `s`? -/
namespace N7.Fast
/-- the blocks on the path `l` after the word `y`, and from the row of six at the word `x` -/
def onPath : Nat → List Nat → Nat
  | _, [] => 0
  | y, i::p => let x := scC trF y (i/6); mkC (blC trF x) (i%6) ||| onPath (lsC trF x (i%6)) p
def image (x : Nat) (l : List Nat) : Nat := mkC (blC trF x) 5 ||| onPath (lsC trF x 5) l

/-- the plain sum along a path, and with the row of six in front -/
def along (b : Nat) (l : List Nat) : Int := (l.map fun i => 50 - ((b * (5 - i%6) : Nat) : Int)).sum
def weight (b : Nat) (l : List Nat) : Nat := (50 + along b l).toNat

/-- `k` chains with the sum `s`: one of them is an image with a sum of at least `s/k`. Each such image is taken out once, `a` has the lighter ones. -/
def eachW (f : Nat → List (Nat × Nat) → Bool) (k s : Nat) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [] => true
  | a, x::t => if Nat.blt (k*x.1) s then eachW f k s (x::a) t
    else f (s-x.1) ((a ++ t).filter fun y => Nat.beq (y.2 &&& x.2) 0) && eachW f k s a t
/-- no `k` chains, each with a sum below `T` or with one of the images (sum, blocks), are disjoint and reach the sum `s` -/
def noW (T : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, s, _ => Nat.blt 0 s
  | k+1, s, L => Nat.blt ((k+1)*(T-1)) s && eachW (noW T k) (k+1) s [] L

def images (b : Nat) (S : List (List Nat)) : List (Nat × Nat) := S.flatMap fun l => (List.range 5040).map fun x => (weight b l, image x l)
/-- the same for `n+1` chains; the heaviest one is an image at the word 0 -/
def few (b T n s : Nat) (S : List (List Nat)) : Bool :=
  let I := images b S
  Nat.blt ((n+1)*(T-1)) s && I.all (fun p => !(Nat.beq p.2 0)) && S.all fun l =>
    Nat.blt ((n+1) * weight b l) s || (let m := image 0 l; noW T n (s - weight b l) (I.filter fun p => Nat.beq (p.2 &&& m) 0))
end N7.Fast
