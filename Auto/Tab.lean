import Lean
import Auto.Ring

/-!
# The tables

`auto_rows` defines the marks of the rows from every word, `auto_table light 63` the table `T63` of the light successors for
the mask 63 and proves `T63.ok : TOK leafL T63 63` (`heavy`: `H63`, `leafH`; `ring`: `R127`, `leafR`). The entries are
computed here from the word records `wrecT`; nothing has to be believed about them, because `ok` is the specification and
every declaration goes through the kernel.
-/

open Lean Meta Elab Command

namespace SuperpermLowerBounds.Auto.Tab

def A (s : String) : Name := `SuperpermLowerBounds.Auto ++ s.toName
def nat := mkConst ``Nat
def bool := mkConst ``Bool
def tt := mkConst ``Bool.true
def nT := mkConst (A "N")
def l6 := mkConst (A "L6")
def w6 := mkApp (mkConst (A "W")) l6
def lit (n : Nat) : Expr := mkRawNatLit n
def ite' (c a b : Expr) : Expr := mkApp4 (mkConst ``Bool.rec [1]) (mkLambda `x .default bool bool) b a c
def and' (a b : Expr) : Expr := ite' a b (mkConst ``Bool.false)

def put (d : Declaration) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 100000 d none with
  | .ok e => setEnv e
  | .error e => throwError "kernel: {e.toMessageData (← getOptions)}"
def defn (n : Name) (ty v : Expr) : CoreM Unit :=
  put (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
def thm (n : Name) (ty v : Expr) : CoreM Unit :=
  put (.thmDecl { name := n, levelParams := [], type := ty, value := v })

/-- For every word: the class of its next block, then 30 slots (6 light, 24 heavy) of 6 blocks `class, word`. -/
def words : CoreM (Array (Array Nat)) := do
  let env ← getEnv
  let mut out := #[]
  for i in [0:315] do
    let some c := env.find? (`SuperpermLowerBounds.Cert ++ Name.mkSimple s!"wrecTC{i}") | throwError "no word record {i}"
    let some v := c.value!.nat? <|> c.value!.rawNatLit? | throwError "word record {i} is not a numeral"
    for k in [0:16] do
      let mut x := v >>> (4150 * k) &&& (1 <<< 4150 - 1)
      let mut a := #[x % 1024]
      x := x / 1024
      for _ in [0:180] do
        a := (a.push (x % 1024)).push (x / 1024 % 8192)
        x := x / 8388608
      out := out.push a
  return out

def bitOf (c : Nat) : Nat := (287 * c + 100) % 720
def rowName (v j : Nat) : Name := A s!"m{v}_{j}"

def rows : CoreM Unit := do
  let ws ← words
  let mut done : Array Bool := Array.replicate 5040 false
  for a in ws do
    for i in [0:30] do
      let v := a[1 + 12 * i + 1]!
      if !done[v]! then
        done := done.set! v true
        let mut acc := 0
        for j in [0:6] do
          acc := acc ||| (1 <<< bitOf a[1 + 12 * i + 2 * j]!)
          defn (rowName v j) nat (lit acc)

/-- The entry of the word `a`, slots `i0` to `i1 - 1`, mask `mk`; `js`: the slot of the class `a[0]` keeps only the bit 0. -/
def leaf (a : Array Nat) (js : Bool) (mk i0 i1 : Nat) : Expr := Id.run do
  let mut body := tt
  for i' in [0:i1 - i0] do
    let o := 1 + 12 * (i1 - 1 - i')
    let mk' := if js && a[o]! == a[0]! then mk % 2 else mk
    if mk' == 0 then continue
    let v := a[o + 1]!
    let mut e : Option Expr := none
    for j' in [0:6] do
      let j := 5 - j'
      if mk'.testBit j then
        let M := mkConst (rowName v j)
        let call := mkApp2 (mkBVar (6 - j)) (lit a[o + 2 * j + 1]!) (mkApp2 (mkConst ``Nat.lor) (mkBVar 0) M)
        let c := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.land) (mkBVar 0) M) (lit 0)
        e := some (ite' c (match e with | none => call | some r => and' call r) tt)
    body := and' (e.getD tt) body
  return body

def lam7 (body : Expr) : Expr := Id.run do
  let mut r := mkLambda `B .default nat body
  for j in [0:6] do r := mkLambda (Name.mkSimple s!"c{5 - j}") .default nT r
  return r

/-- A binary tree over the words; every 630 entries are a constant of their own. -/
partial def tree (pre : Name) (leaves : Array Expr) (lo hi depth : Nat) : CoreM Expr := do
  if hi - lo == 1 then return leaves[lo]!
  if depth == 3 then
    let e ← tree pre leaves lo hi 0
    let n := pre ++ Name.mkSimple s!"n{lo}_{hi}"
    defn n (mkForall `q .default nat w6) (mkLambda `q .default nat e)
    return mkApp (mkConst n) (mkBVar 0)
  let mid := (lo + hi) / 2
  let a ← tree pre leaves lo mid (depth + 1)
  let b ← tree pre leaves mid hi (depth + 1)
  return mkApp4 (mkConst ``Bool.rec [1]) (mkLambda `x .default bool w6) a b (mkApp2 (mkConst ``Nat.ble) (lit mid) (mkBVar 0))

def table (kind : String) (mk : Nat) : CoreM Unit := do
  let ws ← words
  let (T, lf, entry) ← match kind with
    | "light" => pure (A s!"T{mk}", "leafL", fun (a : Array Nat) => leaf a true mk 0 6)
    | "heavy" => pure (A s!"H{mk}", "leafH", fun a => leaf a true mk 6 30)
    | "ring" => pure (A s!"R{mk}", "leafR", fun a =>
        if mk ≥ 64 && (List.range 6).any (fun i => a[12 * i + 2]! == 0) then mkConst ``Bool.false else leaf a false (mk % 64) 0 6)
    | _ => throwError "light, heavy or ring"
  let lf := mkConst (A lf)
  let e ← tree T (ws.map fun a => mkApp2 (mkConst (A "W.mk")) l6 (lam7 (entry a))) 0 5040 0
  defn T (mkForall `q .default nat w6) (mkLambda `q .default nat e)
  let eqAt (q : Expr) := mkApp3 (mkConst ``Eq [1]) w6 (mkApp (mkConst T) q) (mkApp2 (mkConst (A "W.mk")) l6 (mkApp2 lf (lit mk) q))
  let P := mkLambda `q .default nat (eqAt (mkBVar 0))
  let mut cs := #[]
  for k in [0:20] do
    let mut p := mkConst ``True.intro
    for i in [0:252] do
      let q := lit (252 * k + i)
      p := mkApp4 (mkConst ``And.intro) (eqAt q) (mkApp3 (mkConst (A "AllN")) P (lit (252 * k)) (lit i))
        (mkApp2 (mkConst ``Eq.refl [1]) w6 (mkApp (mkConst T) q)) p
    let n := T ++ Name.mkSimple s!"c{k}"
    thm n (mkApp4 (mkConst (A "Chunk")) lf (mkConst T) (lit mk) (lit (252 * k))) p
    cs := cs.push (mkConst n)
  thm (T ++ `ok) (mkApp3 (mkConst (A "TOK")) lf (mkConst T) (lit mk)) (mkAppN (mkConst (A "tok20")) (#[lf, mkConst T, lit mk] ++ cs))

elab "auto_rows" : command => liftCoreM rows
elab "auto_table " k:ident m:num : command => liftCoreM (table k.getId.toString m.getNat)

end SuperpermLowerBounds.Auto.Tab
