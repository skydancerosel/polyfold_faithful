import GWMemoir.P1Fin11
import GWMemoir.P1Wt2

/-!
# The construction for every sequence of weights: the translation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.7 (p. 5: any
strictly increasing sequence `0 < δ₀ < δ₁ < … < 2π`) and Theorem 1.12 (p. 9).

The library builds the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the weights `nodeWeights`
(`δ_m = π − 1/(m + 2)`).  The declarations of the chain use this sequence only through
`nodeWeights_spec` (`0 < δ₀`, strictly increasing, `δ_m < 2π`) and through
`p1ndtWt_nodeWeights : P1ndtWt nodeWeights 1 π`, and the latter only through the adjusted target
change `p1ndtXi` and its four properties, which `GWMemoir.P1Wt2` gives for every sequence.

The command `p1wt_translate c₁ … cₙ` produces, for a declaration `GWMemoir.c` of the chain and for
all the declarations of the chain it uses, the declaration `GWMemoir.p1wtT.c` in which

* `P1ndtWt`, `p1ndtXi`, `p1ndt_isScSmooth_Xi`, `p1ndt_Xi_zero`, `p1ndt_Xi_Cv`, `p1ndt_glue_Xi` are
  replaced by `P1wtWt`, `p1wtXi`, `p1wt_isScSmooth_Xi`, `p1wt_Xi_zero`, `p1wt_Xi_Cv`,
  `p1wt_glue_Xi`;
* `nodeWeights` is replaced by a variable `δ : ℕ → ℝ`, and `nodeWeights_spec` by a variable
  `hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * π`; the variants of the declarations which mention
  the weights have the two leading arguments `δ`, `hδ`.

Each produced declaration is checked by the kernel; nothing is assumed.  A declaration whose
statement does not mention the weights, directly or through definitions, is used as it stands.
-/

open Lean Meta Elab Command

noncomputable section

namespace GWMemoir

/-- The condition of `GWMemoir.P1Wt2` for a sequence of weights. -/
theorem p1wt_wt (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi) :
    P1wtWt δ 1 Real.pi := ⟨hδ.1⟩

namespace P1wtTr

/-- The replacements that do not involve the variables `δ`, `hδ`. -/
def tabW : List (Name × Name) :=
  [(`GWMemoir.P1ndtWt, `GWMemoir.P1wtWt), (`GWMemoir.p1ndtXi, `GWMemoir.p1wtXi),
   (`GWMemoir.p1ndt_isScSmooth_Xi, `GWMemoir.p1wt_isScSmooth_Xi),
   (`GWMemoir.p1ndt_Xi_zero, `GWMemoir.p1wt_Xi_zero),
   (`GWMemoir.p1ndt_Xi_Cv, `GWMemoir.p1wt_Xi_Cv),
   (`GWMemoir.p1ndt_glue_Xi, `GWMemoir.p1wt_glue_Xi)]

/-- The replacements by declarations with the leading arguments `δ`, `hδ`.  The entries after the
first are used from the point on where the new declaration exists. -/
def tabN : List (Name × Name) :=
  [(`GWMemoir.p1ndtWt_nodeWeights, `GWMemoir.p1wt_wt),
   (`GWMemoir.p1mob8CT, `GWMemoir.p1wtCT), (`GWMemoir.p1mob8CN, `GWMemoir.p1wtCN),
   (`GWMemoir.p1mob8CC, `GWMemoir.p1wtCC), (`GWMemoir.P1faFit, `GWMemoir.P1wtFit),
   (`GWMemoir.P1faSmall, `GWMemoir.P1wtSmall)]

/-- The dependence of a declaration on the weights: none, on `P1ndtWt` only, on `nodeWeights`. -/
inductive Dep | no | wt | node
  deriving BEq, Inhabited

/-- The larger of two dependences. -/
def Dep.sup : Dep → Dep → Dep
  | .node, _ | _, .node => .node
  | .wt, _ | _, .wt => .wt
  | _, _ => .no

/-- The dependence of a declaration, through its type and, for definitions and structures, through
its value and constructors. -/
partial def dep (env : Environment) (n : Name) : StateM (Std.HashMap Name Dep) Dep := do
  if let some b := (← get)[n]? then return b
  if n == `GWMemoir.nodeWeights then
    modify (·.insert n .node)
    return .node
  if n == `GWMemoir.P1ndtWt then
    modify (·.insert n .wt)
    return .wt
  modify (·.insert n .no)
  let some ci := env.find? n | return .no
  let ofExpr (e : Expr) : StateM (Std.HashMap Name Dep) Dep :=
    e.getUsedConstants.foldlM (fun r c => return r.sup (← dep env c)) .no
  let mut r ← ofExpr ci.type
  match ci with
  | .defnInfo d => r := r.sup (← ofExpr d.value)
  | .opaqueInfo d => r := r.sup (← ofExpr d.value)
  | .inductInfo iv =>
    for c in iv.ctors do r := r.sup (← ofExpr ((env.find? c).get!).type)
  | .ctorInfo c => r := r.sup (← dep env c.induct)
  | .recInfo c => r := r.sup (← dep env c.getMajorInduct)
  | _ => pure ()
  modify (·.insert n r)
  return r

/-- The state of the translation: the dependences found so far. -/
abbrev TrM := StateRefT (Std.HashMap Name Dep) MetaM

/-- The dependence of a declaration. -/
def getDep (n : Name) : TrM Dep := do
  let (d, s) := (dep (← getEnv) n).run (← get)
  set s
  return d

/-- The name of a variant: `GWMemoir.c ↦ GWMemoir.p1wtT.c`. -/
def tgtName (n : Name) : Name :=
  if (`GWMemoir).isPrefixOf n then n.replacePrefix `GWMemoir `GWMemoir.p1wtT
  else `GWMemoir.p1wtT ++ n

/-- Look up a declaration, or one in its namespace, in a table. -/
def look (env : Environment) (tab : List (Name × Name)) (n : Name) : Option Name :=
  tab.findSome? fun (a, b) =>
    if a.isPrefixOf n && env.contains (n.replacePrefix a b) then some (n.replacePrefix a b)
    else none

/-- The variant of a declaration, and whether it takes the arguments `δ`, `hδ`. -/
def target (n : Name) : TrM (Option (Name × Bool)) := do
  let env ← getEnv
  if let some m := look env tabW n then return some (m, false)
  if let some m := look env tabN n then return some (m, true)
  match ← getDep n with
  | .no => return none
  | .wt => return some (tgtName n, false)
  | .node => return some (tgtName n, true)

/-- Replace the weights by the variables `δ`, `hδ` in `e`. -/
def rep (δ hδ : Expr) (e : Expr) : TrM Expr := do
  let mut m : Std.HashMap Name (Name × Bool) := {}
  for c in e.getUsedConstants do
    if let some t ← target c then m := m.insert c t
  let rec go (e : Expr) : Expr := e.replace fun
    | .const n us =>
      if n == `GWMemoir.nodeWeights then some δ
      else if n == `GWMemoir.nodeWeights_spec then some hδ
      else match m[n]? with
        | some (t, b) =>
          let c := Expr.const t us
          some (if b then mkApp2 c δ hδ else c)
        | none => none
    | _ => none
  if (e.find? fun e => e.isProj).isSome then
    let e ← Core.transform e (pre := fun e => (do
      match e with
      | .proj s i b =>
        match ← target s with
        | some (t, _) => return .continue (some (.proj t i b))
        | none => return .continue
      | _ => return .continue : TrM TransformStep))
    return go e
  return go e

/-- The type `0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 π` of `hδ`. -/
def specTy (δ : Expr) : MetaM Expr := do
  let some ci := (← getEnv).find? `GWMemoir.nodeWeights_spec | throwError "nodeWeights_spec"
  return (ci.type.replace fun
    | .const n _ => if n == `GWMemoir.nodeWeights then some δ else none
    | _ => none)

/-- Replace the weights in a list of expressions and abstract the variables, if they are asked
for. -/
def trans (vars : Bool) (tys : List Expr) (vals : List Expr) : TrM (List Expr × List Expr) := do
  let δty := mkForall `m .default (mkConst ``Nat) (mkConst ``Real)
  withLocalDeclD `δ δty fun δ => do
    withLocalDeclD `hδ (← specTy δ) fun hδ => do
      let tys' ← tys.mapM fun e => do
        let e ← rep δ hδ e
        if vars then mkForallFVars #[δ, hδ] e else pure e
      let vals' ← vals.mapM fun e => do
        let e ← rep δ hδ e
        if vars then mkLambdaFVars #[δ, hδ] e else pure e
      return (tys', vals')

/-- The docstring of a variant. -/
def docOf (n : Name) : String :=
  s!"The variant of `{n}` for every sequence of weights `δ` (`GWMemoir.P1Wt3`)."

/-- Add the variant of `n` and of the declarations of the chain it uses. -/
partial def ensure (n : Name) : TrM Unit := do
  if n == `GWMemoir.nodeWeights || n == `GWMemoir.nodeWeights_spec then return
  let some (t, vars) ← target n | return
  if (← getEnv).contains t then return
  let some ci := (← getEnv).find? n | throwError "unknown declaration {n}"
  let deps (e : Expr) : TrM Unit := for c in e.getUsedConstants do
    unless c == n do ensure c
  match ci with
  | .ctorInfo c => ensure c.induct
  | .recInfo r => ensure r.getMajorInduct
  | .inductInfo iv =>
    unless iv.all.length == 1 && iv.numIndices == 0 do throwError "unsupported inductive {n}"
    deps iv.type
    let env ← getEnv
    let ctys := iv.ctors.map fun c => ((env.find? c).get!).type
    for e in ctys do
      for c in e.getUsedConstants do
        unless c == n || iv.ctors.contains c do ensure c
    let (tys, _) ← trans vars (iv.type :: ctys) []
    let ctors := (iv.ctors.zip tys.tail!).map fun (c, ty) =>
      { name := tgtName c, type := ty : Constructor }
    addDecl (.inductDecl iv.levelParams (iv.numParams + if vars then 2 else 0)
      [{ name := t, type := tys.head!, ctors := ctors }] false)
    addDocStringCore t (docOf n)
  | .defnInfo d =>
    deps d.type; deps d.value
    let (tys, vals) ← trans vars [d.type] [d.value]
    addDecl (.defnDecl (mkDefinitionValEx t d.levelParams tys.head! vals.head! d.hints d.safety
      [t]))
    modifyEnv (addNoncomputable · t)
    setReducibilityStatus t (← getReducibilityStatus n)
    addDocStringCore t (docOf n)
  | .thmInfo d =>
    deps d.type; deps d.value
    let (tys, vals) ← trans vars [d.type] [d.value]
    addDecl (.thmDecl (mkTheoremValEx t d.levelParams tys.head! vals.head! [t]))
    addDocStringCore t (docOf n)
  | _ => throwError "unsupported declaration {n}"

/-- `p1wt_translate c₁ … cₙ` adds the variants `p1wtT.cᵢ` for every sequence of weights, together
with those of the declarations of the chain they use. -/
elab "p1wt_translate " ids:ident* : command => do
  liftTermElabM do
    let _ ← (ids.toList.forM fun i => do
      unless (← getEnv).contains i.getId do throwError "unknown declaration {i.getId}"
      ensure i.getId).run {}

end P1wtTr

/-! ## The three tree charts -/

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1nb_D123 GWMemoir.p1gb10_chart GWMemoir.p1corner_exists_chart

end GWMemoir
