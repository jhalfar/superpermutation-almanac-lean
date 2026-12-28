import Seven.Base

/-! The table fallbacks are fields of one read-only argument.
The cut is unfolded before specialization. -/

namespace SuperpermLowerBounds.Seven

open KS (tabA tab2 look2 codeF)

structure RuleBook where
  A : Nat
  R : Nat
  W : Nat
  code : Array Nat
  maskFallback : Nat → Nat → Nat → Nat
  f₀ : Nat → Nat → Nat → Int
  f₁ : Nat → Nat → Nat → Int
  threshold : Nat → Nat → Nat → Int
  masks : Array Nat
  t₀ : Array Int
  t₁ : Array Int
  limit : Array Int

@[inline] def RuleBook.allow (U : RuleBook) (t r d : Nat) (m M : Int) : Bool :=
  decide (0 ≤ m) || decide (0 ≤ M + m) ||
    decide (lookup U.A (U.R+1) U.W U.limit U.threshold t r d ≤ m)

@[noinline] def flatWorker (k : Nat) (U : RuleBook) (js : Bool)
    (fuel ds nt pa pb : Nat) : Bool :=
  let jl := PS.permCodes k k
  let ciT := PS.ciTab k jl
  let nxtT := PS.nxtTab k jl
  let s3T := PS.sdTab k 3 jl
  let s4T := PS.sdTab k 4 jl
  KS.par (fun tp => K16.searchPart (fun i => ciT[i]!) (fun i => nxtT[i]!) (fun i => s3T[i]!)
    (fun i => s4T[i]!) (jl.idxOf (PS.idcF k)) (k-1) (KS.codeT U.A U.R U.W U.code)
    (lookup U.A (U.R+1) U.W U.masks U.maskFallback)
    (lookup U.A (U.R+1) U.W U.t₀ U.f₀) (lookup U.A (U.R+1) U.W U.t₁ U.f₁)
    U.allow js jl.length fuel (fuel-ds) nt tp) pa pb

def book (C : Scale) (k : Nat) (caps : List (List Nat)) (s lo hi : Nat) : RuleBook :=
  let A := s+1
  let W := hi+1
  let tP := tab2 A W (PS.capF caps)
  let P := look2 A W tP (PS.capF caps)
  let R := KS.maxLeN (P s) hi + 1
  let B := R+1
  let tc := tabA A B W (codeF P s lo hi)
  let cd := KS.codeT A R W tc
  let mk := fun t r d => KS.maskG cd t r d (k-1)
  let D := cached C ⟨P,s,lo,hi⟩
  let f0 := f C D 0
  let f1 := f C D 1
  ⟨A,R,W,tc,mk,f0,f1,D.next,tabA A B W mk,tabA A B W f0,tabA A B W f1,tabA A B W D.next⟩

def flat (C : Scale) (k : Nat) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (fuel ds nt pa pb : Nat) : Bool :=
  flatWorker k (book C k caps s lo hi) js fuel ds nt pa pb

end SuperpermLowerBounds.Seven
