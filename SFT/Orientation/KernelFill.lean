import SFT.Orientation.KernelTerm

/-!
# Theorems with many arguments, applied without unification

A theorem on the operators of a chart may have some hundred arguments, most of them spaces and their norms. The tactics of this file find them by comparing the statements symbol by symbol, without unfolding a definition; the comparison up to definitions is made once, by the kernel, when the theorem is added. They introduce no axioms.
-/

set_option autoImplicit false

namespace SFT

open Lean Meta Elab Tactic in
/-- `kernel_rw h := t with e`: `t` is a proof of `P`, and `e` of `u = w`; `h` is the statement `P` with `w` in place of `u`. -/
elab "kernel_rw " h:ident " := " t:term:max " with " e:term : tactic => withMainContext do
  let t ← instantiateMVars (← elabTerm t none)
  let e ← instantiateMVars (← elabTerm e none)
  let P ← Core.betaReduce (← instantiateMVars (← inferType t))
  let some (α, u, w) := (← instantiateMVars (← inferType e)).consumeMData.eq? | throwError "no equation"
  let u ← Core.betaReduce u
  let m ← withLocalDeclD `z α fun z => do
    let P' := P.replace fun s => if s == u then some z else none
    if P' == P then throwError "the term does not occur"
    mkLambdaFVars #[z] P'
  let pf := mkApp4 (mkConst ``Eq.mp [.zero]) (m.beta #[u]) (m.beta #[w]) (← mkCongrArg m e) t
  let (_, g) ← (← (← getMainGoal).assert h.getId (m.beta #[w]) pf).intro1P
  replaceMainGoal [g]

open Lean Meta in
/-- Structural matching of the pattern `p` with `t`: metavariables of `p` are assigned; nothing is unfolded, and terms with bound variables are left out. The pairs which are done are kept. -/
partial def smatch (outer : LocalContext) (p t : Expr) : StateRefT (Std.HashSet (Expr × Expr)) MetaM Unit := do
  let p := (← instantiateMVars p).consumeMData.headBeta
  let t := (← instantiateMVars t).consumeMData.headBeta
  if p == t || (← get).contains (p, t) then return
  modify fun s => s.insert (p, t)
  if let .mvar m := p then
    if !(← m.isAssigned) && (t.find? fun s => s.isFVar && !(outer.contains s.fvarId!)).isNone && (t.find? fun s => s.isMVar).isNone then
      m.assign t
      smatch outer (← m.getType) (← inferType t)
    return
  match p, t with
  | .lam n d b bi, .lam _ d' b' _ => do
      smatch outer d d'
      withLocalDecl n bi d' fun x => smatch outer (b.instantiate1 x) (b'.instantiate1 x)
  | .forallE n d b bi, .forallE _ d' b' _ => do
      smatch outer d d'
      withLocalDecl n bi d' fun x => smatch outer (b.instantiate1 x) (b'.instantiate1 x)
  | .proj _ i a, .proj _ j b => if i == j then smatch outer a b
  | .sort u, .sort v => discard <| isLevelDefEq u v
  | _, _ =>
    if p.isApp && t.isApp && p.getAppNumArgs == t.getAppNumArgs && !p.getAppFn.isMVar then
      match p.getAppFn, t.getAppFn with
      | .const c us, .const c' vs =>
        if c == c' then
          for (u, v) in us.zip vs do discard <| isLevelDefEq u v
          for (x, y) in p.getAppArgs.toList.zip t.getAppArgs.toList do smatch outer x y
      | f, f' => if f == f' then for (x, y) in p.getAppArgs.toList.zip t.getAppArgs.toList do smatch outer x y

open Lean Meta Elab Tactic in
/-- `kernel_fill f with (x := a) …`: the goal is proved by `f`, with the named arguments; the others are found by structural matching. The arguments which are not found are new goals, with the names of the arguments. If a name occurs twice, the last one is meant. Nothing is unfolded; the whole term is compared with the goal by the kernel. -/
elab "kernel_fill " f:ident " with " args:(ppSpace colGt "(" ident " := " term ")")* : tactic => withMainContext do
  let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload f)
  let outer ← getLCtx
  let g ← getMainGoal
  let ty ← inferType e
  let mut names : Array Name := #[]
  let mut t := ty
  while t.isForall do
    names := names.push t.bindingName!
    t := t.bindingBody!
  let (ms, bis, concl) ← forallMetaTelescope ty
  for a in args do
    let n := a.raw[1].getId
    let some i := (names.size.fold (fun i _ r => if names[i]! == n then some i else r) none) | throwError "no argument {n}"
    let x ← elabTerm a.raw[3] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let x ← instantiateMVars x
    let m := ms[i]!.mvarId!
    unless ← m.isAssigned do m.assign x
    discard <| (smatch outer (← m.getType) (← inferType x)).run {}
  discard <| (smatch outer concl (← instantiateMVars (← g.getType))).run {}
  for a in args do
    let n := a.raw[1].getId
    let some i := (names.size.fold (fun i _ r => if names[i]! == n then some i else r) none) | throwError "no argument {n}"
    discard <| (smatch outer (← ms[i]!.mvarId!.getType) (← inferType (← instantiateMVars ms[i]!))).run {}
  for m in ms, b in bis do
    if b.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let T ← instantiateMVars (← m.mvarId!.getType)
      unless T.hasExprMVar do
        if let some i ← synthInstance? T then m.mvarId!.assign i
  let mut new : Array MVarId := #[]
  for m in ms, n in names do
    unless ← m.mvarId!.isAssigned do
      m.mvarId!.setUserName n
      new := new.push m.mvarId!
  g.assign (← instantiateMVars (mkAppN e ms))
  replaceMainGoal new.toList

open Lean Meta Elab Tactic in
/-- `kernel_rfl`: an equation which holds by definition, compared by the kernel only. -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, _, r) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "no equation"
  g.assign (← mkEqRefl r)
  replaceMainGoal []

end SFT
