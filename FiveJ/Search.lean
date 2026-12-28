import LowerBounds.J16Search

/- Pure search for the price-ordered variants of J16Search by Jakub Halfar. -/
namespace SuperpermLowerBounds.Seven.Balance
open J16
open PS (all marks0 capF)
open KS (tabA tab2 look2 maxLe maxLeN par minLe)
open J15 (mkMask walkJ scanJ walkG vOf compOk k3Ok k4Ok live negInf sval pval bestF bestStep
  tmax kdF loF hiF gateD earlyD digs gprod bestT gT fT)

def debit (k p u : Nat) := (k-2)*u + (k-1)*p

def ceiling (k p u : Nat) (P : Nat → Nat → Nat) :=
  segF P (k-1) (2*u) (2*(p+u)) (debit k p u)

def move (kb p u t r d : Nat) : Int :=
  (u : Int) * vOf kb t r d - (p : Int) * ((d + kb*t : Nat) : Int)

def segment (kb p u : Nat) (F : Nat → Nat → Int) (c i t r d : Nat) (b : Nat) : Int :=
  2 * (move kb p u t r d - (debit (kb+1) p u : Int) * c) +
    F (i - 1 - t - c) (b - (d+kb*t) - kb*c)

def pass (kb p u np : Nat) (kd : Nat → Nat) (F : Nat → Nat → Int)
    (c i t r d : Nat) (a : Int) (b : Nat) : Bool :=
  if i+1 = np then true else
    decide (2*((u : Int)*a - (p : Int)*b) ≤
      ((np - i : Nat) : Int) * segment kb p u F c (kd i) t r d b)

def close (kb p u np i t r d : Nat) (a : Int) (b : Nat) : Bool :=
  if i+1 = np then true else
    decide ((u : Int)*a - (p : Int)*b ≤ ((np - i : Nat) : Int) * move kb p u t r d)

def more (kb fee mul np : Nat) (kd : Nat → Nat) (F : Nat → Nat → Int)
    (xr : Nat → Nat → Nat → Nat → Nat → Int → Nat → Int → Int → Bool)
    (c i t r d : Nat) (a : Int) (b : Nat) (pm pM : Int) :=
  pass kb fee mul np kd F c i t r d a b && xr c i t r d a b pm pM

def endAt (kb fee mul np : Nat)
    (xc : Nat → Nat → Nat → Nat → Int → Nat → Int → Int → Bool)
    (i t r d : Nat) (a : Int) (b : Nat) (pm pM : Int) :=
  close kb fee mul np i t r d a b && xc i t r d a b pm pM

end SuperpermLowerBounds.Seven.Balance
