import Auto.Mac
import Auto.Rule
import Auto.RingRule

/-!
# Tactics of the generated files

They only write proof terms from the statements of the lemmas they are given; the kernel checks the result.

* `lab s1 - s2 - - s3 | - s4 - - - -` proves that the state of a label is sound: the lemmas of the six labels behind a light
  link and, after `|`, of the six behind a heavy link; `-` where nothing can follow. A missing part: no link of this kind.
* `node t1 - t2 | - t3` proves `Yes! a q B` from the lemmas of the calls that the state makes, in their order, the heavy
  calls after `|`; `-`: this call is short and is evaluated here.
* `root t1 - …` the same for the first row.
-/

namespace SuperpermLowerBounds.Auto

namespace Tac

open Lean Meta Elab Tactic

def A (s : String) : Name := `SuperpermLowerBounds.Auto ++ s.toName
def nat := mkConst ``Nat
def bool := mkConst ``Bool
def lit (n : Nat) : Expr := mkRawNatLit n
def rflB (b : Name) : Expr := mkApp2 (mkConst ``Eq.refl [1]) bool (mkConst b)
def dead := mkConst (A "dead")
def pairT := mkApp2 (mkConst ``Prod [0, 0]) nat nat
def tripT := mkApp2 (mkConst ``Prod [0, 0]) nat pairT

/-- A part of a state: the function itself, the kind of its table (`T.ok : TOK leaf T mk`), the table, `mk`, the states. -/
structure StPart where
  (f : Expr) (leaf : Name) (T mask : Expr) (cs : Array Expr)
deriving Inhabited

def part (f : Expr) (body : Expr) : MetaM StPart := do
  let body := body.consumeMData
  let g := body.getAppArgs[2]!.consumeMData.bindingBody!.consumeMData
  let T := body.getAppArgs[3]!.consumeMData.appFn!.consumeMData
  let ty := (← getConstInfo (T.constName! ++ `ok)).type.getAppArgs
  return { f, leaf := ty[0]!.constName!, T, mask := ty[2]!, cs := g.getAppArgs[:6].toArray.map (·.consumeMData) }

/-- The parts of a state, from its definition. -/
def parts (a : Expr) : MetaM (Array StPart) := do
  if a.isConstOf (A "dead") then return #[]
  let v := (← getConstInfoDefn a.consumeMData.constName!).value.consumeMData
  let body := v.bindingBody!.consumeMData.bindingBody!.consumeMData
  let lam (b : Expr) := mkLambda `q .default nat (mkLambda `B .default nat b)
  if body.getAppFn.isConstOf ``Bool.rec then
    let x := body.getAppArgs
    return #[← part (lam x[3]!) x[3]!, ← part (lam x[2]!) x[2]!]
  return #[← part v body]

def okOf (p : StPart) : Expr := mkConst (p.T.constName! ++ `ok)

/-- The type of a lemma, split into head and arguments. -/
def lemArgs (n : Name) : MetaM (Array Expr) := return (← getConstInfo n).type.consumeMData.getAppArgs

syntax labE := ident <|> "-"

def entry (s : Syntax) : TacticM (Option Name) := do
  if s[0].isIdent then return some (← realizeGlobalConstNoOverload s[0])
  if s[0].isToken "-" || s[0][0].isToken "-" then return none
  throwError "a lemma or - expected"

/-- The six conditions behind a link of kind `kd`. `x`: the arguments `t r d m M` of the label. -/
def kids (ns : Name) (kd : Nat) (mk : Expr) (x : Array Expr) (cs : Array Expr) (es : Option (Array (Option Name))) : MetaM Expr := do
  let pre := #[lit kd, mk] ++ x
  let some es := es | return mkAppN (mkConst (ns ++ `kNo)) (pre ++ cs ++ #[rflB ``Bool.true])
  let prf := es.map fun e => match e with | some n => mkConst n | none => mkConst ``True.intro
  match es.findSome? id with
  | some n =>
    let y ← lemArgs n
    return mkAppN (mkConst (ns ++ `kids)) (pre ++ #[y[3]!, y[4]!] ++ cs ++ #[rflB ``Bool.true] ++ prf)
  | none => return mkAppN (mkConst (ns ++ `kNow)) (pre ++ cs ++ prf)

def lab (g : MVarId) (l h : Option (Array (Option Name))) : MetaM Unit := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let ns := ty.getAppFn.constName!.getPrefix
  let x := ty.getAppArgs
  let c := x.back!.consumeMData
  let x := x.pop
  let ps ← parts c
  let d6 := Array.replicate 6 dead
  let e ← if x.size == 2 then do -- a ring: `S r d c`
      let (mk, cs) := match ps[0]? with | some p => (p.mask, p.cs) | none => (lit 0, d6)
      let k := match l with
        | none => mkAppN (mkConst (ns ++ `kNo)) (#[mk] ++ x ++ cs ++ #[rflB ``Bool.false])
        | some es => mkAppN (mkConst (ns ++ `kids)) (#[mk] ++ x ++ cs ++
            es.map fun e => match e with | some n => mkConst n | none => mkConst ``True.intro)
      pure <| match ps[0]? with
        | some p => mkAppN (mkConst (ns ++ `stepR)) (x ++ #[mk, p.T, okOf p] ++ cs ++ #[rflB ``Bool.true, k])
        | none => mkAppN (mkConst (ns ++ `deadR)) (x ++ #[rflB ``Bool.false, k])
    else do
      let pL := ps.find? (·.leaf == A "leafL")
      let pH := ps.find? (·.leaf == A "leafH")
      let kk (kd : Nat) (p : Option StPart) es := match p with
        | some p => kids ns kd p.mask x p.cs es
        | none => kids ns kd (lit 0) x d6 es
      let kL ← kk 0 pL l
      let kH ← kk 1 pH h
      let nb := rflB ``Bool.false
      pure <| match pL, pH with
        | some p, some q => mkAppN (mkConst (ns ++ `stepB)) (x ++ #[p.mask, q.mask, p.T, q.T, okOf p, okOf q] ++ p.cs ++ q.cs ++ #[nb, kL, kH])
        | some p, none => mkAppN (mkConst (ns ++ `stepL)) (x ++ #[p.mask, p.T, okOf p] ++ p.cs ++ #[nb, kL, kH])
        | none, some q => mkAppN (mkConst (ns ++ `stepH)) (x ++ #[q.mask, q.T, okOf q] ++ q.cs ++ #[nb, kL, kH])
        | none, none => mkAppN (mkConst (ns ++ `deadG)) (x ++ #[nb, kL, kH])
  g.assign e

syntax labP := ppSpace labE ppSpace labE ppSpace labE ppSpace labE ppSpace labE ppSpace labE
syntax labH := " |" labP
elab "lab" l:(labP)? h:(labH)? : tactic => do
  let six (s : Syntax) : TacticM (Array (Option Name)) := s.getArgs.mapM entry
  let l' ← l.mapM fun s => six s.raw
  let h' ← match h with | some s => (some <$> six s.raw[1]) | none => pure none
  let g ← getMainGoal
  lab g l' h'
  setGoals (← getGoals).tail

/-- The calls `j, word, marks` of one row: `x` holds its blocks, `mk` is the mask (as `rowK`; the kernel compares). -/
def rowCalls (B mk x : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut M := 0
  for j in [0:6] do
    if mk >>> j == 0 then break
    let b := x >>> (23 * j)
    let c := b % 1024
    M := M ||| 1 <<< (if c < 720 then (287 * c + 100) % 720 else c)
    if (mk >>> j) % 2 == 1 then
      if B &&& M != 0 then break
      out := out.push (j, b / 1024 % 8192, B ||| M)
  return out

/-- The value of a constant that is a numeral. -/
def numeral (n : Name) : MetaM Nat := do
  let v := (← getConstInfoDefn n).value.consumeMData
  let some k := v.nat? <|> v.rawNatLit? | throwError "{n} is not a numeral"
  return k

/-- The calls of a state at the word `q` (as `succK`). -/
def stateCalls (p : StPart) (q B : Nat) : MetaM (Array (Nat × Nat × Nat)) := do
  let some mk := p.mask.nat? <|> p.mask.rawNatLit? | throwError "no mask"
  let rec' ← numeral (`SuperpermLowerBounds.Cert ++ Name.mkSimple s!"wrecTC{q / 16}")
  let r := (rec' >>> (4150 * (q % 16))) % (1 <<< 4150)
  let ring := p.leaf == A "leafR"
  let (x, n) := if p.leaf == A "leafH" then (r >>> 838, 24) else (r >>> 10, 6)
  let mut out := #[]
  for i in [0:n] do
    let y := (x >>> (138 * i)) % (1 <<< 138)
    out := out ++ rowCalls B (if ring then mk % 64 else if y % 1024 == r % 1024 then mk % 2 else mk) y
  return out

/-- The calls as a list and the proof of `AllK`. Nothing is compared here: a wrong list is refused by the kernel. -/
def calls (cs : Array Expr) (ks : Array (Nat × Nat × Nat)) (es : Array (Option Name)) : Expr × Expr := Id.run do
  let mut L := mkApp (mkConst ``List.nil [0]) tripT
  let mut p := mkConst ``True.intro
  for ((j, q, B), e) in (ks.zip es).reverse do
    let (q, B) := (lit q, lit B)
    -- `Eq.refl (c q B)`, not `Eq.refl true`: the kernel evaluates at once only if `true` is on the right
    let here := mkApp2 (mkConst ``Eq.refl [1]) bool (mkApp2 cs[j]! q B)
    p := mkAppN (mkConst (A s!"kc{j}")) (cs ++ #[q, B, L, match e with | some n => mkConst n | none => here, p])
    L := mkApp3 (mkConst ``List.cons [0]) tripT
      (mkApp4 (mkConst ``Prod.mk [0, 0]) nat pairT (lit j) (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat q B)) L
  return (L, p)

def reflL (L : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) tripT) L

def nodeP (p : StPart) (f q B : Expr) (es : Array (Option Name)) : MetaM Expr := do
  let some q' := q.rawNatLit? | throwError "node: the word is not a numeral"
  let some B' := B.rawNatLit? | throwError "node: the marks are not a numeral"
  let (L, pr) := calls p.cs (← stateCalls p q' B') es
  let hf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst (A "N")) f
  let tr := rflB ``Bool.true
  let (nm, x) := if p.leaf == A "leafL" then ("nodeS", #[tr]) else if p.leaf == A "leafH" then ("nodeH", #[tr])
    else ("nodeR", #[tr, rflB ``Bool.false])
  return mkAppN (mkConst (A nm)) (#[f, p.T, p.mask, okOf p] ++ p.cs ++ #[hf, q, B, L] ++ x ++ #[reflL L, pr])

syntax nodeH := " |" (ppSpace labE)*
elab "node" l:(ppSpace labE)* h:(nodeH)? : tactic => do
  let l' ← l.mapM fun s => entry s.raw
  let h' ← match h with | some s => s.raw[1].getArgs.mapM fun s => entry s | none => pure #[]
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "node: no equation"
  let f := a.appFn!.appFn!
  let q := a.appFn!.appArg!
  let B := a.appArg!
  let ps ← parts f
  let e ← if ps.size == 2 then do
      let x ← nodeP ps[0]! ps[0]!.f q B l'
      let y ← nodeP ps[1]! ps[1]!.f q B h'
      pure (mkAppN (mkConst (A "nodeB")) #[f, ps[0]!.f, ps[1]!.f, mkApp2 (mkConst ``Eq.refl [1]) (mkConst (A "N")) f, q, B, x, y])
    else nodeP ps[0]! f q B (l' ++ h')
  g.assign e
  setGoals (← getGoals).tail

elab "root" l:(ppSpace labE)* : tactic => do
  let l' ← l.mapM fun s => entry s.raw
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "root: no equation"
  let cs := a.getAppArgs[0]!.consumeMData.getAppArgs[:6].toArray
  let (L, p) := calls cs (rowCalls 0 63 (← numeral `SuperpermLowerBounds.Cert.wsT)) l'
  g.assign (mkAppN (mkConst (A "rootS")) (cs ++ #[L, reflL L, p]))
  setGoals (← getGoals).tail

end Tac
end SuperpermLowerBounds.Auto
