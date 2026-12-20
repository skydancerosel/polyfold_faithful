import GWMemoir.P1Inp26
import GWMemoir.P1Prop13

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the bundle transitions as data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.39 (p. 98,
the strong bundle from the transitions of the charts), Theorem 1.11 = Theorem 4.6 (p. 101) and
Theorem 1.12 (p. 9: three marked points, degree `1`, orientation).

The strong bundle `W → Z` of `GWMemoir.P1BunG1` is built from `hT : P1GBTrans D In h322 B g`, a
proposition (`∃ T, MBTrans T … ∧ T g = g`), through its chosen witness `hT.choose`.  The
orientation input `P1OriModel` of `memoir_theorem_1_12_p1_main` asks for an orientation of the
model functor invariant under the morphisms, whose fibre parts are the maps `T_{ij}(x, y)` of
`hT.choose`.  Two admissible cocycles can differ by a fibrewise automorphism of odd parity on a
part of the overlaps (`GWMemoir.p1orc_conj_reverses`), and then the invariance of the
orientation holds for one and not for the other; nothing is known about `hT.choose` beyond its
specification.  To make the natural orientation (complex linear algebra,
`GWMemoir.P1Ori12`) available, the transitions enter here as data.

## The variants with explicit transitions

Every declaration of the chain from `GWMemoir.P1BunG1` to `memoir_theorem_1_12_p1_main` uses
`hT` only through `hT.choose` and `hT.choose_spec`.  The command `p1ord_translate` produces, for
each such declaration `GWMemoir.c` (definitions, theorems and the structures `P1InvNodal`,
`P1InsNodal`, … of the chain), the declaration `GWMemoir.p1ordT.c` in which the binder
`hT : P1GBTrans D In h322 B g` is replaced by the two binders

  `T : MBCocycle (p1gbΨ D In h322) B`,  `hTr : P1ordTrans D In h322 B g T`,

`hT.choose` by `T`, `hT.choose_spec` by `hTr`, and every use of a declaration `c'` of the chain
at `hT` by `p1ordT.c'` at `T, hTr`.  Each produced declaration is checked by the kernel; nothing
is assumed.  So `p1ordT.p1gbFb D In h322 T hTr = mbFb … T … hTr.1` is the strong bundle of
the cocycle `T`, and `p1ordT.memoir_theorem_1_12_p1_main` is Theorem 1.12 for it.

## Main results

* `P1ordTrans`: the specification of the transitions (`MBTrans` and `T g_i = g_j`), with
  `P1GBTrans ↔ ∃ T, P1ordTrans T` (`p1ord_trans_iff`);
* `p1ordT.p1gbFb`, `p1ordT.p1gbCover`, `p1ordT.p1gbFibRep`, `p1ordT.p1gb_crProps`,
  `p1ordT.P1OriModel`, `p1ordT.p1oriRep`, `p1ordT.P1InvNodal`, … and the theorems
  `p1ordT.memoir_theorem_1_12_p1_main`, `p1ordT.memoir_theorem_1_12_p1_main_inv`,
  `p1ordT.memoir_theorem_1_12_p1_p12`, `p1ordT.p1oriModel_nil`;
* the old declarations are the case `T := hT.choose`: `p1ord_fb_choose`, `p1ord_cover_choose`,
  `p1ord_oriModel_choose`, `p1ord_oriRep_choose` (by `rfl`), `p1ord_invNodal_choose`, and
  **`p1ord_main_of_choose`**: `memoir_theorem_1_12_p1_main` from
  `p1ordT.memoir_theorem_1_12_p1_main` at `T := hT.choose`;
* **`P1TransCx`**: complex structures `J_i(x)` on the fibres `L_i(x)` with every
  `T_{ij}(x, y)` complex linear at isomorphic objects;
* **`memoir_theorem_1_12_p1_main3`**: Theorem 1.12 with the value `1` on every covering family
  `F : P1FinFam`, with `(T, hTr, hCx)` in place of `hT`, the other inputs those of
  `memoir_theorem_1_12_p1_main` for the bundle of `T`.

The satisfiability of `P1TransCx` together with `P1ordTrans` (the family with the smooth chart
alone, `T` the identity) is `GWMemoir.P1Ori14`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The specification of the transitions -/

section Spec

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  (B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i))
  (g : ∀ i x, (B i).rep.L x)

/-- **The specification of the bundle transitions** (memoir Proposition 3.39, p. 98) for a
given cocycle `T`: on every transition set `(φ, k) ↦ lift_{t φ}(T(ι k))` is a strong bundle map
covering `t` and a local strong bundle isomorphism (`MBTrans`), and `T` carries `g_i` to `g_j`.
`P1GBTrans` is `∃ T, P1ordTrans T` (`p1ord_trans_iff`). -/
def P1ordTrans (T : MBCocycle (p1gbΨ D In h322) B) : Prop :=
  MBTrans T (p1g2SZ D In h322) (p1gb_memS D In h322) ∧
    ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y → T.T i j x y (g i x) = g j y

theorem p1ord_trans_iff :
    P1GBTrans D In h322 B g ↔ ∃ T, P1ordTrans D In h322 B g T := Iff.rfl

end Spec

/-! ## 2. The translation of the chain -/

namespace P1ordTr

open Lean Meta Elab Command

/-- The proposition whose proofs are replaced by data. -/
def srcName : Name := `GWMemoir.P1GBTrans

/-- The specification of the data. -/
def specName : Name := `GWMemoir.P1ordTrans

/-- The name of the variant of a declaration: `GWMemoir.c ↦ GWMemoir.p1ordT.c`. -/
def tgtName (n : Name) : Name := n.replacePrefix `GWMemoir `GWMemoir.p1ordT

/-- A declaration belongs to the chain when its type mentions `P1GBTrans`. -/
def isRel (env : Environment) (n : Name) : Bool :=
  n != srcName && match env.find? n with
  | some ci => ci.type.getUsedConstants.contains srcName
  | none => false

/-- The position of the first top-level binder whose type is an instance of `P1GBTrans`. -/
partial def hTPos (ty : Expr) (i : Nat := 0) : Option Nat :=
  match ty with
  | .forallE _ d b _ => if d.getAppFn.isConstOf srcName then some i else hTPos b (i + 1)
  | .mdata _ e => hTPos e i
  | _ => none

/-- The names of the choice function and of its specification. -/
def chooseNames : List Name := [``Exists.choose, ``Classical.choose]
def specNames : List Name := [``Exists.choose_spec, ``Classical.choose_spec]

/-- Replace the variable `hT` by `(T, hP)` in `e`: `hT.choose ↦ T`, `hT.choose_spec ↦ hP`,
`c … hT … ↦ p1ordT.c … T hP …` for the declarations `c` of the chain, the structures of the chain
in projections by their variants, and any other occurrence of `hT` by `⟨T, hP⟩`. -/
def rep (env : Environment) (hT T hP intro : Expr) (e : Expr) : CoreM Expr := do
  let pre (e : Expr) : CoreM TransformStep := do
    match e with
    | .proj s i b =>
      if isRel env s then return .visit (.proj (tgtName s) i b) else return .continue
    | .fvar _ => if e == hT then return .done intro else return .continue
    | .const n _ =>
      if isRel env n then throwError "unapplied declaration {n}" else return .continue
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      match f with
      | .const n ls =>
        if chooseNames.contains n && args.size ≥ 3 && args[2]! == hT then
          return .visit (mkAppN T args[3:])
        if specNames.contains n && args.size ≥ 3 && args[2]! == hT then
          return .visit (mkAppN hP args[3:])
        if isRel env n then
          let some ci := env.find? n | throwError "unknown declaration {n}"
          let some k := hTPos ci.type | throwError "no binder `hT` in {n}"
          if args.size ≤ k then throwError "partial application of {n}"
          if args[k]! != hT then throwError "the argument `hT` of {n} is not the variable"
          return .visit (mkAppN (.const (tgtName n) ls) (args[:k] ++ #[T, hP] ++ args[k+1:]))
        return .continue
      | _ => return .continue
    | _ => return .continue
  Core.transform e (pre := pre)

/-- The type and value of the variant of a declaration with the binder `hT` at position `k`. -/
def trTV (k : Nat) (ty : Expr) (val? : Option Expr) : MetaM (Expr × Option Expr) := do
  let env ← getEnv
  forallBoundedTelescope ty (some (k + 1)) fun xs body => do
    unless xs.size == k + 1 do throwError "the telescope is too short"
    let hT := xs[k]!
    let ldecl ← hT.fvarId!.getDecl
    let hTty ← inferType hT
    let .const _ us := hTty.getAppFn | throwError "unexpected binder type {hTty}"
    let some e ← unfoldDefinition? hTty | throwError "cannot unfold {hTty}"
    let e ← whnfCore e
    let_expr Exists X P := e | throwError "not an existential: {e}"
    let .const _ [u] := e.getAppFn | throwError "unexpected universe of {e}"
    withLocalDecl `T ldecl.binderInfo X fun T => do
      let hPty := mkAppN (.const specName us) (hTty.getAppArgs.push T)
      unless ← isDefEq hPty (P.beta #[T]) do throwError "unexpected specification {hPty}"
      withLocalDecl `hTr ldecl.binderInfo hPty fun hP => do
        let intro := mkApp4 (.const ``Exists.intro [u]) X P T hP
        let body2 ← rep env hT T hP intro body
        let val2 ← val?.mapM fun v => rep env hT T hP intro (v.beta xs)
        let pre := xs[:k].toArray ++ #[T, hP]
        return (← mkForallFVars pre body2, ← val2.mapM (mkLambdaFVars pre))

/-- The declarations of the chain used in `e`. -/
def relDeps (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (isRel env)

/-- The docstring of a variant. -/
def docOf (n : Name) : String :=
  s!"The variant of `{n}` with the bundle transitions `T` as data and " ++
    "`hTr : P1ordTrans … T` in place of `hT : P1GBTrans …` (`GWMemoir.P1Ori13`)."

/-- Add the variant of `n` and of the declarations of the chain it uses. -/
partial def ensure (n : Name) : MetaM Unit := do
  let env ← getEnv
  if env.contains (tgtName n) then return
  let some ci := env.find? n | throwError "unknown declaration {n}"
  match ci with
  | .ctorInfo c => ensure c.induct
  | .recInfo r => ensure r.getMajorInduct
  | .inductInfo iv =>
    unless iv.all.length == 1 && iv.numIndices == 0 do throwError "unsupported inductive {n}"
    let mut deps := relDeps env iv.type
    for c in iv.ctors do
      deps := deps ++ relDeps env ((env.find? c).get!).type
    for d in deps do
      unless d == n || iv.ctors.contains d do ensure d
    let some k := hTPos iv.type | throwError "no binder `hT` in {n}"
    let (ty2, _) ← trTV k iv.type none
    let mut ctors := []
    for c in iv.ctors do
      let (cty2, _) ← trTV k ((env.find? c).get!).type none
      ctors := ctors ++ [{ name := tgtName c, type := cty2 : Constructor }]
    addDecl (.inductDecl iv.levelParams (iv.numParams + 1)
      [{ name := tgtName n, type := ty2, ctors := ctors }] false)
    addDocStringCore (tgtName n) (docOf n)
  | .defnInfo d =>
    for x in relDeps env d.type ++ relDeps env d.value do ensure x
    let some k := hTPos d.type | throwError "no binder `hT` in {n}"
    let (ty2, v2) ← trTV k d.type d.value
    addDecl (.defnDecl (mkDefinitionValEx (tgtName n) d.levelParams ty2 v2.get! d.hints d.safety
      [tgtName n]))
    modifyEnv (addNoncomputable · (tgtName n))
    setReducibilityStatus (tgtName n) (← getReducibilityStatus n)
    addDocStringCore (tgtName n) (docOf n)
  | .thmInfo t =>
    for x in relDeps env t.type ++ relDeps env t.value do ensure x
    let some k := hTPos t.type | throwError "no binder `hT` in {n}"
    let (ty2, v2) ← trTV k t.type t.value
    addDecl (.thmDecl (mkTheoremValEx (tgtName n) t.levelParams ty2 v2.get! [tgtName n]))
    addDocStringCore (tgtName n) (docOf n)
  | _ => throwError "unsupported declaration {n}"

/-- `p1ord_translate c₁ … cₙ` adds the variants `p1ordT.cᵢ` with explicit transitions, together
with those of the declarations of the chain they use. -/
elab "p1ord_translate " ids:ident* : command => do
  for i in ids do
    liftTermElabM (ensure i.getId)

end P1ordTr

set_option maxHeartbeats 0 in -- the variants of the whole chain are checked in one command
p1ord_translate GWMemoir.memoir_theorem_1_12_p1_main GWMemoir.memoir_theorem_1_12_p1_main_inv
  GWMemoir.memoir_theorem_1_12_p1_p12 GWMemoir.p1oriModel_nil GWMemoir.p1inv_nodal_of
  GWMemoir.p1inx_nodal_of GWMemoir.memoir_theorem_1_12_p1_of_bun

namespace P1ordTr

open Lean Meta Elab Tactic

/-- Close a goal `a = b`, `HEq a b` or `a ↔ b` by reflexivity at `a`, leaving the definitional
equality of `a` and `b` to the kernel (the elaborator's unifier unfolds the variants slowly). -/
elab "p1ord_kernel_rfl" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  match_expr ty with
  | Eq _ a _ => g.assign (← mkEqRefl a)
  | HEq _ a _ _ => g.assign (← mkHEqRefl a)
  | Iff a _ => g.assign (mkApp (.const ``Iff.refl []) a)
  | _ => throwError "p1ord_kernel_rfl: unexpected goal {ty}"
  replaceMainGoal []

/-- Close a goal `A ↔ B` between two structures with one constructor and the same fields up to
definitional equality, by `⟨fun h => ⟨h.1, …⟩, fun h => ⟨h.1, …⟩⟩`; the kernel checks the
fields. -/
elab "p1ord_kernel_struct_iff" : tactic => do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Iff a b := ty | throwError "p1ord_kernel_struct_iff: not an iff"
  let env ← getEnv
  let half (a b : Expr) : MetaM Expr := do
    let .const sa _ := a.getAppFn | throwError "not a structure: {a}"
    let .const sb lb := b.getAppFn | throwError "not a structure: {b}"
    unless (env.find? sa).any (·.isInductive) do throwError "not an inductive: {sa}"
    let some (.inductInfo ib) := env.find? sb | throwError "not an inductive: {sb}"
    let [cb] := ib.ctors | throwError "more than one constructor"
    let some (.ctorInfo ci) := env.find? cb | throwError "unknown constructor"
    let pb := b.getAppArgs[:ib.numParams].toArray
    withLocalDeclD `h a fun h => do
      let fields := (List.range ci.numFields).toArray.map fun k => Expr.proj sa k h
      mkLambdaFVars #[h] (mkAppN (.const cb lb) (pb ++ fields))
  g.assign (mkApp4 (.const ``Iff.intro []) a b (← half a b) (← half b a))
  replaceMainGoal []

/-- `p1ord_exact_app f a₁ … aₙ` closes the goal by `f a₁ … aₙ`, with `f` and the `aᵢ` elaborated
separately (all arguments explicit); the kernel checks the application and its type. -/
elab "p1ord_exact_app " f:term:max args:term:max* : tactic => withMainContext do
  let g ← getMainGoal
  let fe ← Term.elabTerm f none
  let as ← args.mapM fun a => Term.elabTerm a none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (mkAppN fe as)
  if e.hasMVar then throwError "p1ord_exact_app: unassigned metavariables in {e}"
  g.assign e
  replaceMainGoal []

end P1ordTr

/-! ## 3. The old declarations are the case `T := hT.choose` -/

section Choose

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

/-- The strong bundle of `hT` is that of `hT.choose`. -/
theorem p1ord_fb_choose :
    p1gbFb D In h322 hT = p1ordT.p1gbFb D In h322 hT.choose hT.choose_spec := by
  p1ord_kernel_rfl

/-- The covering family of `hT` is that of `hT.choose`. -/
theorem p1ord_cover_choose :
    p1gbCover D In h322 hT = p1ordT.p1gbCover D In h322 hT.choose hT.choose_spec := by
  p1ord_kernel_rfl

/-- The orientation input of `hT` is that of `hT.choose`. -/
theorem p1ord_oriModel_choose :
    P1OriModel D In h322 N hT k' δ' =
      p1ordT.P1OriModel D In h322 N hT.choose hT.choose_spec k' δ' := by
  p1ord_kernel_rfl

/-- The orientation of `∂̄_J` from `P1OriModel` for `hT` is that for `hT.choose`. -/
theorem p1ord_oriRep_choose (hor : P1OriModel D In h322 N hT k' δ') :
    HEq (p1oriRep D In h322 N hT k' δ' hor)
      (p1ordT.p1oriRep D In h322 N hT.choose hT.choose_spec k' δ' hor) := by
  p1ord_kernel_rfl

/-- The nodal compactness input of `hT` is that of `hT.choose`. -/
theorem p1ord_invNodal_choose :
    P1InvNodal D In h322 N hT k' δ' ↔
      p1ordT.P1InvNodal D In h322 N hT.choose hT.choose_spec k' δ' := by
  p1ord_kernel_struct_iff

end Choose

/-! ## 4. Complex structures on the fibres -/

section Cx

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}

/-- **The transitions are complex linear** (the hypothesis of the natural orientation, memoir
Theorem 1.11 = Theorem 4.6): there are complex structures `J_i(x)` (`J_i(x)² = -1`) on the
fibres `L_i(x)` such that `T_{ij}(x, y) ∘ J_i(x) = J_j(y) ∘ T_{ij}(x, y)` whenever
`Ψ_i(x) ≅ Ψ_j(y)`.

For the charts of HWZ the fibre `L_i(x)` is the space of `(0,1)`-forms `ξ` along the stable map
`Ψ_i(x)` (anti-linear: `J(u) ξ = -ξ j`), with `J_i(x) ξ = J(u) ξ = -ξ ∘ j`; the natural
cocycle is the pull-back of forms along the isomorphism `φ` of stable maps `Ψ_i(x) ≅ Ψ_j(y)`,
`ξ ↦ ξ ∘ Tφ⁻¹`, read through the coordinates `e_i(x)` of `P1GBCoords`.  Composition on the right
with `Tφ⁻¹` commutes with composition on the left with `J(u)`, and `φ` is holomorphic, so the
natural cocycle is complex linear.  An automorphism of odd parity, as complex conjugation on a
complex line of the fibres (`p1orc_conj_reverses`), is not complex linear.  On the family with
the smooth chart alone the identity cocycle satisfies it (`GWMemoir.P1Ori14`). -/
def P1TransCx (T : MBCocycle (p1gbΨ D In h322) B) : Prop :=
  ∃ J : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x,
    (∀ i x v, J i x (J i x v) = -v) ∧
      ∀ i j x y, MBRel (p1gbΨ D In h322) i x j y →
        ∀ v, T.T i j x y (J i x v) = J j y (T.T i j x y v)

end Cx

/-! ## 5. Theorem 1.12 with the transitions as data -/

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi F.D i).O, o ∉ p1g2V F.D i →
    ∃ U : Set (p1g2Psi F.D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi F.D i) (p1g2Psi F.D i') (p1g2V F.D i') U)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC nodal
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC nodal

section Old

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC nodal)))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`memoir_theorem_1_12_p1_main` is the case `T := hT.choose` of
`p1ordT.memoir_theorem_1_12_p1_main`**: nothing proved for `hT` is lost by passing to explicit
transitions. -/
theorem p1ord_main_of_choose (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InvNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app p1ordT.memoir_theorem_1_12_p1_main F hNN hNC hTT hTC hCC nodal hT.choose
    hT.choose_spec k' δ' τD hor ((p1ord_invNodal_choose F.D (IN) (H322) (NN) hT k' δ').1 hN)

end Old

variable (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal)) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal)))
  (hTr : P1ordTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC nodal) (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC nodal))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC nodal)) T)
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (NN)
local notation "FB" => p1ordT.p1gbFb F.D (IN) (H322) T hTr
local notation "H39" => p1ordT.p1gb_proposition_3_39 F.D (IN) (H322) T hTr
local notation "CV" => p1ordT.p1gbCover F.D (IN) (H322) T hTr
local notation "CR" => p1ordT.p1gb_crProps F.D (IN) (H322) T hTr (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
set_option linter.unusedVariables false in -- `hCx` is the hypothesis of the orientation `hor`
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, with the bundle transitions as data: the cocycle `T`,
its specification `hTr : P1ordTrans` (strong bundle maps and local strong bundle isomorphisms
on the transition sets, `T g_i = g_j`) and its complex linearity `hCx : P1TransCx`.  The strong
bundle `W → Z` is that of `T` (`p1ordT.p1gbFb`), and the other inputs are those of
`memoir_theorem_1_12_p1_main` for it: the five nodal parts of the transitions, the field
`nodal` of `P1G2Proper`, the orientation `hor : p1ordT.P1OriModel` and the nodal compactness
input `hN : p1ordT.P1InvNodal`.

`hCx` is not used by the deduction from these inputs: it is the hypothesis under which the
orientation `hor` is the natural complex orientation of HWZ (complex linear algebra,
`GWMemoir.P1Ori12`, `GWMemoir.P1Ori15`), invariant under the transitions of `T`. -/
theorem memoir_theorem_1_12_p1_main3 (τD : P1DiscData)
    (hCx : P1TransCx F.D (IN) (H322) T)
    (hor : p1ordT.P1OriModel F.D (IN) (H322) (NN) T hTr k' δ')
    (hN : p1ordT.P1InvNodal F.D (IN) (H322) (NN) T hTr k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1ordT.p1oriRep F.D (IN) (H322) (NN) T hTr k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 := by
  p1ord_exact_app p1ordT.memoir_theorem_1_12_p1_main F hNN hNC hTT hTC hCC nodal T hTr k' δ' τD
    hor hN

end Fam

end GWMemoir
