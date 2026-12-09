import GWMemoir.Torus4ZI5

/-!
# `ev^*τ` on tuples tangent to a submanifold; applications checked by the kernel

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); read
through the 2021 book, Theorem 16.2.6 (p. 721) and Definition 9.3.5 (p. 426).

* `t4zl_ev_form`: `ev^*τ'` on a tuple tangent to a smooth submanifold is the value of the family
  `Φ^*τ`, for `ev = [(F, [Φ])]` and `τ'` the class of `τ`, read on a strong polyfold bundle
  structure whose polyfold structure is the one of `ev`.
* `t4zl_kapply`: an application whose terms are elaborated one by one, the agreement of their
  types being left to the kernel (as for `t4zi_kexact` of `GWMemoir.Torus4ZI5`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

universe u

/-! ## 1. `ev^*τ` on a tuple tangent to a submanifold -/

section Pullback

open Polyfold.PolyfoldClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {Z : Type u} [TopologicalSpace Z] {p : PolyfoldStructure Z}

/-- **`ev^*τ'` on a tuple tangent to a smooth submanifold is `(Φ^*τ)(α)`**
(`t4zi_ev_pullback_toScForm`), for an sc-smooth map `ev` equal to `[(F, [Φ])]`, a form `τ'` of
degree `j + 2` equal to the class of `τ`, read on a strong polyfold bundle structure `S` whose
polyfold structure is the one of `ev`. -/
theorem t4zl_ev_form {Y : Type u} [TopologicalSpace Y] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
    (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c) {d : PolyfoldClass X}
    (ev : ScMap c d) {j : ℕ} (τ' : ScForm d (j + 2))
    (hd : d = ⟦trivialStructure (manifoldMPolyfold I M h)⟧)
    {f : p.X.Obj → X} {hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f}
    {hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)} (Gm : Z → X)
    {hGm : ∀ x, Gm (p.β (p.X.X.π x)) = f x} {hp : (⟦p⟧ : PolyfoldClass Z) = c}
    (hev : HEq ev (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hGm hp))
    {τ : ManifoldForm I M (j + 1 + 1)} {hτ : ManifoldForm.ContMDiffForm I ∞ τ}
    (hτ' : HEq τ' (toScForm I M h τ hτ)) (hpS : p = S.toPolyfoldStructure) :
    ∀ (f' : S.A.Obj → X) (hf' : S.A.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f'),
      HEq f f' → ∀ (N : Set S.A.Obj), S.A.X.PObj.IsSmoothSubmanifold N → ∀ (y : S.A.Obj), y ∈ N →
      ∀ (α : Fin (j + 1 + 1) → S.A.X.PObj.TangentSpace),
        (∀ i, α i ∈ S.A.X.PObj.submanifoldTangent N y) →
        (S.A.baseEP.epFormsInftyEval (j + 1 + 1)).ev (t4ziForm S hS ev j τ') α =
          MPolyfold.evalFamily (MPolyfold.formPullback hf' (formFamily h τ)) α := by
  subst hd
  obtain rfl := eq_of_heq hev
  obtain rfl := eq_of_heq hτ'
  subst hpS
  intro f' hf' hff N hN y hy α hα
  obtain rfl := eq_of_heq hff
  exact t4zi_ev_pullback_toScForm h _ hf hinv hGm hp τ hτ hN hy hα

end Pullback

/-! ## 2. Applications checked by the kernel -/

open Lean Elab Tactic Meta in
/-- **`t4zl_kapply f a₁ … aₙ`**: closes the goal with the application `f a₁ … aₙ`, each term
being elaborated on its own; the agreement of the types of the `aᵢ` with the types expected by
`f`, and of the result with the goal, is left to the kernel, which checks the whole term when
the declaration is added (as for `t4zi_kexact`). -/
elab "t4zl_kapply " f:term:max args:(ppSpace colGt term:max)* : tactic => withMainContext do
  let g ← getMainGoal
  let mut e ← Tactic.elabTerm f none
  for a in args do
    let v ← Tactic.elabTerm a none
    e := mkApp e v
  g.assign (← instantiateMVars e)
  replaceMainGoal []

end GWMemoir
