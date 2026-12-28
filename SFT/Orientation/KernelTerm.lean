import Mathlib.Tactic

/-!
# Proof terms which are compared with the goal by the kernel

The spaces of the charts of buildings are products which are written in two ways (as a level of an sc-Banach space, and as a product), and the statements on the operators in these charts contain the two forms. The tactics of this file write down a proof term from given terms without comparing the types; the comparison is made once, by the kernel, when the theorem is added. They introduce no axioms.
-/

set_option autoImplicit false

namespace SFT

open Lean Meta Elab Tactic in
/-- The proof term `f a₁ … aₙ`, with the terms elaborated one by one; the types of the arguments are compared by the kernel only. -/
def appTerms (f : Term) (args : Array Term) : TacticM Expr := do
  let as ← args.mapM fun a => elabTerm a none
  instantiateMVars (mkAppN (← elabTerm f none) as)

open Lean Meta Elab Tactic in
/-- `kernel_app f a₁ … aₙ`: the goal is proved by `f a₁ … aₙ`; its type is compared with the goal by the kernel only. -/
elab "kernel_app " f:term:max args:(ppSpace colGt term:max)* : tactic => withMainContext do
  (← getMainGoal).assign (← appTerms f args)
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- `kernel_have h := f a₁ … aₙ`: the same as a hypothesis. -/
elab "kernel_have " h:ident " := " f:term:max args:(ppSpace colGt term:max)* : tactic => withMainContext do
  let e ← appTerms f args
  let ty := (← instantiateMVars (← inferType e)).headBeta
  let g ← getMainGoal
  let (_, g') ← (← g.assert h.getId ty e).intro1P
  replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- `ex_intro H with x₁ … xₙ`: the elimination of the outer `n` quantifiers `∃` of the hypothesis `H`, written down without unification. The last name is the one of the remaining statement. -/
elab "ex_intro " h:ident " with" xs:(ppSpace colGt ident)+ : tactic => do
  let n := xs.size - 1
  let mut hid ← withMainContext (getFVarId h)
  for k in [0:n] do
    let g ← getMainGoal
    let (g', r) ← g.withContext do
      let ty := (← instantiateMVars (← hid.getType)).consumeMData.headBeta
      unless ty.isAppOfArity ``Exists 2 do throwError "no quantifier in {ty}"
      let G ← g.getType
      let α := ty.getAppArgs[0]!
      let p := ty.getAppArgs[1]!
      let T ← withLocalDeclD xs[k]!.getId α fun w =>
        withLocalDeclD (if k + 1 = n then xs[n]!.getId else `h) (p.beta #[w]) fun hw => mkForallFVars #[w, hw] G
      let m ← mkFreshExprSyntheticOpaqueMVar T
      g.assign (mkAppN (mkConst ``Exists.elim ty.getAppFn.constLevels!) #[α, p, G, mkFVar hid, m])
      let (fs, g') ← m.mvarId!.introNP 2
      return (g', fs[1]!)
    hid := r
    replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- `kernel_trans h := h₁ h₂`: the transitivity of `=`; the two middle terms are compared by the kernel only. -/
elab "kernel_trans " h:ident " := " h₁:ident ppSpace h₂:ident : tactic => withMainContext do
  let e₁ ← elabTerm h₁ none
  let e₂ ← elabTerm h₂ none
  let some (α, a, b) := (← instantiateMVars (← inferType e₁)).consumeMData.eq? | throwError "no equation"
  let some (_, _, c) := (← instantiateMVars (← inferType e₂)).consumeMData.eq? | throwError "no equation"
  let g ← (← getMainGoal).assert h.getId (← mkEq a c) (mkApp6 (mkConst ``Eq.trans [← getLevel α]) α a b c e₁ e₂)
  let (_, g') ← g.intro1P
  replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- `ex_use a₁ … aₙ`: the values for the outer `n` quantifiers `∃` of the goal; their types are compared by the kernel only. -/
elab "ex_use" args:(ppSpace colGt term:max)+ : tactic => do
  for a in args do
    let g ← getMainGoal
    let g' ← g.withContext do
      let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
      unless ty.isAppOfArity ``Exists 2 do throwError "no quantifier in {ty}"
      let p := ty.getAppArgs[1]!
      let w ← instantiateMVars (← elabTerm a none)
      let m ← mkFreshExprSyntheticOpaqueMVar (p.beta #[w])
      g.assign (mkApp4 (mkConst ``Exists.intro ty.getAppFn.constLevels!) ty.getAppArgs[0]! p w m)
      return m.mvarId!
    replaceMainGoal [g']

end SFT
