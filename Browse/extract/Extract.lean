/-
Statement-browser extractor. `build.py` prepends `import <Library>` to this file and runs it with
`lake env lean`. It writes one JSON object per line to `$SB_OUT`, one line per declaration of the
library (modules under the prefixes in `$SB_LIBS`, comma separated), plus a header line.

Per declaration: name, kind, module, line ranges, docstring, pretty-printed type, the constants of
the type (statement dependencies), the constants of the value only (proof dependencies: library names only for
theorems; for definitions the whole body, Mathlib instances left out), and the axioms it depends on. Auxiliary constants (`foo.proof_1`, `foo.match_1`, ...)
are folded into the declaration they belong to.
-/
import Lean
open Lean Meta

namespace StmtBrowser

/-- `eq_1`, `match_2`, `proof_3`, `omega_1`: digits and underscores after the prefix. -/
def auxPattern (s : String) : Bool :=
  ["eq_", "match_", "proof_", "omega_"].any fun pre =>
    (s.dropPrefix? pre).any (·.all fun c => c.isDigit || c == '_')

/-- Whether a component of `n` is generated: starts with `_`, is a number, or is `eq_1`-like under a
definition or theorem (so that a user lemma such as `EpGroupoid.eq_9_11` under a structure stays). -/
partial def anyInternal (env : Environment) : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s =>
    s.startsWith "_" || anyInternal env p ||
      (auxPattern s && match env.find? p with
        | some (.defnInfo _) | some (.thmInfo _) | some (.opaqueInfo _) => true
        | _ => false)

/-- The user-facing constant an auxiliary constant belongs to: strip generated components. -/
partial def canon (env : Environment) (n : Name) : Name :=
  if n.isAnonymous then n
  else
    let u := if isPrivateName n then privateToUserName n else n
    if anyInternal env u then canon env n.getPrefix
    else if isAuxRecursor env n || isNoConfusion env n then canon env n.getPrefix
    else n

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if env.isProjectionFn n then "field" else
  if Meta.isInstanceCore env n then "instance" else
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ =>
      if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
      if Meta.isInstanceCore env n then "instance"
      else if getReducibilityStatusCore env n == .reducible then "abbrev"
      else "def"

/-- Constants whose axioms we read: type, value, and for inductive types their constructors. -/
def children (ci : ConstantInfo) : Array Name :=
  let a := ci.type.getUsedConstants
  let a := match ci.value? (allowOpaque := true) with
    | some v => a ++ v.getUsedConstants
    | none => a
  match ci with
  | .inductInfo v => a ++ v.ctors.toArray
  | .ctorInfo v => a.push v.induct
  | .recInfo v => a ++ v.all.toArray
  | _ => a

/-- Axioms of every constant reachable from `root`, memoized in `memo` (iterative, no deep recursion). -/
def axiomsOf (env : Environment) (memo : IO.Ref (Std.HashMap Name (Array Name))) (root : Name) :
    IO (Array Name) := do
  if let some r := (← memo.get).get? root then return r
  -- iterative post-order DFS
  let mut stack : Array (Name × Bool) := #[(root, false)]
  let mut onStack : Std.HashSet Name := {}
  while h : stack.size > 0 do
    let (n, done) := stack.back
    stack := stack.pop
    let m ← memo.get
    if m.contains n then continue
    match env.find? n with
    | none => memo.modify (·.insert n #[])
    | some ci =>
      if done then
        let mut acc : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
        let m ← memo.get
        for c in children ci do
          for a in m.getD c #[] do
            unless acc.contains a do acc := acc.push a
        memo.modify (·.insert n acc)
        onStack := onStack.erase n
      else
        if onStack.contains n then continue  -- mutual block: treated when its first member finishes
        onStack := onStack.insert n
        stack := stack.push (n, true)
        for c in children ci do
          unless m.contains c || onStack.contains c do stack := stack.push (c, false)
  return (← memo.get).getD root #[]

def nameJson (n : Name) : Json := Json.str n.toString

def run : CoreM Unit := do
  let env ← getEnv
  let libs := ((← IO.getEnv "SB_LIBS").getD "Polyfold").splitOn "," |>.map String.toName
  let out := (← IO.getEnv "SB_OUT").getD "decls.jsonl"
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let inLib (n : Name) : Bool := match modOf n with
    | some m => libs.any (·.isPrefixOf m)
    | none => false
  -- library declarations
  let mut decls : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if !inLib n then continue
    if canon env n != n then continue
    if ci matches .recInfo _ then continue
    decls := decls.push (n, ci)
  decls := decls.qsort (fun a b => a.1.toString < b.1.toString)
  let h ← IO.FS.Handle.mk out .write
  let t0 ← IO.monoMsNow
  h.putStrLn (Json.compress <| Json.mkObj [("header", Json.mkObj [
    ("libs", Json.arr (libs.toArray.map nameJson)),
    ("modules", Json.arr ((env.header.moduleNames.filter fun m => libs.any (·.isPrefixOf m)).map nameJson)),
    ("count", Json.num decls.size)])])
  let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let mut i := 0
  for (n, ci) in decls do
    i := i + 1
    if i % 2000 == 0 then
      IO.eprintln s!"{i}/{decls.size} {(← IO.monoMsNow) - t0} ms"
    let typeConsts := ci.type.getUsedConstants.map (canon env) |>.filter (· != n)
    let typeSet : NameSet := typeConsts.foldl (·.insert ·) {}
    let typeUniq := typeSet.toArray.qsort (·.toString < ·.toString)
    let valConsts := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.map (canon env)
      | none => #[]
    let mut proofSet : NameSet := {}
    for c in valConsts do
      -- theorems: library constants only; definitions etc.: the whole body (its meaning)
      if c != n && !typeSet.contains c && (inLib c || !(ci matches .thmInfo _)) &&
          !(Meta.isInstanceCore env c && !inLib c) then proofSet := proofSet.insert c
    -- structures: field types count as statement dependencies
    let mut fieldDeps : NameSet := {}
    if let .inductInfo v := ci then
      for c in v.ctors do
        if let some cci := env.find? c then
          for d in cci.type.getUsedConstants do
            let d := canon env d
            if d != n && !typeSet.contains d then fieldDeps := fieldDeps.insert d
    let ranges ← findDeclarationRanges? n
    let doc ← findDocString? env n
    let ty ← try
        let f ← (MetaM.run' (ppExpr ci.type))
        pure (toString f)
      catch e => pure s!"<pp error: {← e.toMessageData.toString}>"
    let axs ← axiomsOf env memo n
    let rng : Json := match ranges with
      | some r => Json.arr #[r.range.pos.line, r.range.endPos.line, r.selectionRange.pos.line,
          r.selectionRange.pos.column, r.selectionRange.endPos.column]
      | none => Json.null
    let obj := Json.mkObj [
      ("n", nameJson n),
      ("u", if isPrivateName n then nameJson (privateToUserName n) else Json.null),
      ("k", Json.str (kindOf env n ci)),
      ("m", match modOf n with | some m => nameJson m | none => Json.null),
      ("r", rng),
      ("doc", match doc with | some d => Json.str d | none => Json.null),
      ("ty", Json.str ty),
      ("sd", Json.arr ((typeUniq ++ fieldDeps.toArray.qsort (·.toString < ·.toString)).map nameJson)),
      ("si", Json.arr ((typeUniq ++ fieldDeps.toArray).filter (Meta.isInstanceCore env ·) |>.map nameJson)),
      ("pd", Json.arr ((proofSet.toArray.qsort (·.toString < ·.toString)).map nameJson)),
      ("ax", Json.arr ((axs.qsort (·.toString < ·.toString)).map nameJson))]
    h.putStrLn obj.compress
  h.flush
  IO.eprintln s!"done {decls.size} decls in {(← IO.monoMsNow) - t0} ms"

end StmtBrowser

set_option maxHeartbeats 0 in
#eval StmtBrowser.run
