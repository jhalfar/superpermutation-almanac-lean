import Search
import TabC

/-! Checks of the tables, to be evaluated once by the kernel. -/
namespace N7

def all (f : Nat → Bool) (n : Nat) : Bool := @Nat.rec (fun _ => Bool) true (fun k ih => and (f k) ih) n

theorem all_ok {f : Nat → Bool} {n : Nat} (h : all f n = true) : ∀ x < n, f x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    have a : and (f n) (all f n) = true := h
    rw [Bool.and_eq_true] at a
    intro x hx
    by_cases e : x = n
    · subst e; exact a.1
    · exact ih a.2 x (by omega)

noncomputable section
def netOf (tr : T) : Net where
  bl x i := Nat.land (Nat.shiftRight (get tr x) (Nat.add 4614 (Nat.mul 10 i))) 1023
  ls x i := Nat.land (Nat.shiftRight (get tr x) (Nat.mul 769 i)) 8191
  sc x j := Nat.land (Nat.shiftRight (get tr x) (Nat.add 4674 (Nat.mul 13 j))) 8191

/-- the record is what its fields say -/
def chkR (tr : T) (x : Nat) : Bool :=
  and (Nat.beq (get tr x) (recOf ((netOf tr).bl x) ((netOf tr).ls x) ((netOf tr).sc x)))
    (and (all (fun i => and (Nat.ble (Nat.succ ((netOf tr).bl x i)) 720) (Nat.ble (Nat.succ ((netOf tr).ls x i)) 5040)) 6)
      (all (fun j => Nat.ble (Nat.succ ((netOf tr).sc x j)) 5040) 5))

abbrev NF : Net := netOf trF
abbrev NB : Net := netOf trB

/-- the word as an octal number -/
def cw (x : Nat) : Nat := Nat.land (get cd x) 2097151
def e7 (a b c d e f g : Nat) : Nat :=
  Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 a) b)) c)) d)) e)) f)) g
/-- its digits -/
def dg (x i : Nat) : Nat := Nat.mod (Nat.div (cw x) (Nat.pow 8 (Nat.sub 6 i))) 8
/-- the seven digits are evaluated first -/
def digs {α : Type} (x : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  ev (dg x 0) fun a => ev (dg x 1) fun b => ev (dg x 2) fun c => ev (dg x 3) fun d => ev (dg x 4) fun e => ev (dg x 5) fun f' =>
    ev (dg x 6) fun g => f a b c d e f' g

def bit7 (a b c d e f g : Nat) : Nat := 2^a ||| (2^b ||| (2^c ||| (2^d ||| (2^e ||| (2^f ||| 2^g)))))
def is (x : Nat) (a b c d e f g : Nat) : Bool := Nat.beq (cw x) (e7 a b c d e f g)

/-- a permutation, in increasing order -/
def chkP (x : Nat) : Bool := and (digs x fun a b c d e f g => Nat.beq (bit7 a b c d e f g) 254)
  (or (Nat.beq x 5039) (Nat.ble (Nat.succ (cw x)) (cw (Nat.succ x))))

/-- rows and links forwards; the block of a word is named by the word of its class that starts with 1 -/
def chkF (x : Nat) : Bool := digs x fun a b c d e f g =>
  and (and (is (NF.ls x 0) a b c d e f g) (and (is (NF.ls x 1) b c d e f a g) (and (is (NF.ls x 2) c d e f a b g)
    (and (is (NF.ls x 3) d e f a b c g) (and (is (NF.ls x 4) e f a b c d g) (is (NF.ls x 5) f a b c d e g))))))
  (and (and (is (NF.sc x 0) c d e f a g b) (and (is (NF.sc x 1) c d e f g b a) (and (is (NF.sc x 2) c d e f a b g)
    (and (is (NF.sc x 3) c d e f b g a) (is (NF.sc x 4) c d e f b a g)))))
  (and (all (fun i => Nat.beq (NF.bl x i) (NF.bl (NF.ls x i) 0)) 6)
    (ev (NF.bl x 0) fun k => or (and (Nat.beq a 1) (is k a b c d e f g)) (or (and (Nat.beq b 1) (is k b c d e f g a))
      (or (and (Nat.beq c 1) (is k c d e f g a b)) (or (and (Nat.beq d 1) (is k d e f g a b c)) (or (and (Nat.beq e 1) (is k e f g a b c d))
        (or (and (Nat.beq f 1) (is k f g a b c d e)) (and (Nat.beq g 1) (is k g a b c d e f))))))))))

/-- rows and links backwards -/
def chkB (x : Nat) : Bool := digs x fun a b c d e f g =>
  and (and (is (NB.ls x 0) a b c d e f g) (and (is (NB.ls x 1) f a b c d e g) (and (is (NB.ls x 2) e f a b c d g)
    (and (is (NB.ls x 3) d e f a b c g) (and (is (NB.ls x 4) c d e f a b g) (is (NB.ls x 5) b c d e f a g))))))
  (and (and (is (NB.sc x 0) e g a b c d f) (and (is (NB.sc x 1) g f a b c d e) (and (is (NB.sc x 2) e f a b c d g)
    (and (is (NB.sc x 3) g e a b c d f) (is (NB.sc x 4) f e a b c d g)))))
  (all (fun i => Nat.beq (NB.bl x i) (NF.bl (NB.ls x i) 0)) 6))

/-! Rings: the six rows of six blocks through the same blocks. -/
def ri (r : Nat) : Nat := get rg r
def rw' (r j : Nat) : Nat := Nat.land (Nat.shiftRight (ri r) (Nat.add 780 (Nat.mul 13 j))) 8191
def rb (r j : Nat) : Nat := Nat.land (Nat.shiftRight (ri r) (Nat.add 720 (Nat.mul 10 j))) 1023
def rm (r : Nat) : Nat := Nat.land (ri r) (2^720-1)
/-- ring of a word and its place there -/
def ror (x : Nat) : Nat := Nat.land (Nat.shiftRight (get cd x) 21) 1023
def pos (x : Nat) : Nat := Nat.shiftRight (get cd x) 31

def chkG (x : Nat) : Bool := ev (ror x) fun r => ev (pos x) fun p => and (and (Nat.ble (Nat.succ r) 840) (Nat.ble (Nat.succ p) 6))
  (and (Nat.beq (mk (NF.bl x) 5) (rm r))
    (and (all (fun i => Nat.beq (NF.bl x i) (rb r (Nat.mod (Nat.add p i) 6))) 6) (Nat.beq (NF.ls x 5) (rw' r (Nat.mod (Nat.add p 5) 6)))))
end
end N7
