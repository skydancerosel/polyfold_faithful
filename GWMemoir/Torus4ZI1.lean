import GWMemoir.TorusIntegralGlue
import GWMemoir.TorusIntegralSheets
import GWMemoir.TorusUnitForm

/-!
# The integral over an oriented regular perturbation from local values given by a parametrization

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 9.5.4 (p. 438), Definition 9.5.6
(p. 439) and the integrals of §9.5; for the use in Memoir Theorem 1.12 (p. 9) on
`Z_{0,4}(T^{2n})`.  Generic results, for an oriented regular perturbation `P` of any strong
ep-bundle model `A`:

* **`t4zi_integral_eq_of_param`**: let `Φ : α → |supp Θ|` be a Borel-measurable map from a
  measure space and `g ∈ L¹(α)`.  If near every point of `|supp Θ|` there is an oriented tame
  structure describing `T̂`, with sheets in the integration class, whose local measure (9.21) of
  every Borel `K` near the point is `∫_{Φ⁻¹(K)} g`, then `∫_{(Θ, T̂)} ω = ∫_α g`.  This is
  `EpLocal.tameBranchedIntegral_eq_of_local` with `ν(K) = ∫_{Φ⁻¹(K)} g`.
* `t4zi_exists_tame_subset`: inside every open neighbourhood of a point of `supp Θ` there is an
  oriented tame structure describing `T̂` with sheets in the integration class
  (`EpLocal.exists_restrict_mem_sheets_subset`).
* **`t4zi_localMeasure_eq_zero`**: the local measure of a structure on whose sheets `ω`
  vanishes is `0` (`integ_eq_zero_of_ev_eq_zero`).
* **`t4zi_ev_pullback_toScForm`**: for `f̂ = [(F, [Φ])]` into the polyfold of a manifold and a
  form `τ` on the manifold, `(f̂^*τ)(α)` on a tuple tangent to a smooth submanifold is
  `(Φ^*τ)(α)` (2021 Theorem 16.2.6); **`t4zi_evalFamily_eq_zero`**: it is `0` when `τ` vanishes
  at the image of the base point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization Polyfold.EpGroupoid

universe u

section Generic

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ}

/-- **The integral of an oriented regular perturbation from a parametrization of its support**
(Theorem 9.5.4, 2021 p. 438; Definition 9.5.6, p. 439): with `ν(K) = ∫_{Φ⁻¹(K)} g` for a
Borel-measurable `Φ : α → |supp Θ|` and an integrable `g`, the local values `ν` near every point
give `∫_{(Θ, T̂)} ω = ∫_α g`. -/
theorem t4zi_integral_eq_of_param (P : OrientedRegularPerturbation A f m)
    (w : A.baseEP.epFormsInfty (m + 1)) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : α → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hΦ : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (g : α → ℝ) (hg : Integrable g μ)
    (hl : ∀ s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)),
      ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ s ∈ O ∧
      ∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
        (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        Subtype.val '' O ⊆ A.X.π '' C.U ∧
        ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K → K ⊆ O →
          C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
            (Nat.succ_pos m)) w (Subtype.val '' K) = ∫ p in Φ ⁻¹' K, g p ∂μ) :
    P.integral w = ∫ p, g p ∂μ := by
  unfold OrientedRegularPerturbation.integral
  have key := EpLocal.tameBranchedIntegral_eq_of_local (A.baseEP.epFormsInftyEval (m + 1))
    (Nat.succ_pos m) P.isBranched P.isCompact P.isOrientation P.loc w
    (fun K => ∫ p in Φ ⁻¹' K, g p ∂μ) (by simp)
    (fun K₁ K₂ hK₁ hK₂ hdis => by
      rw [preimage_union]
      exact setIntegral_union (hdis.preimage Φ) (hΦ K₂ hK₂) hg.integrableOn hg.integrableOn) hl
  rw [key, preimage_univ, Measure.restrict_univ]

/-- **Oriented tame structures inside every open neighbourhood** (Definition 9.3.5, 2021
p. 426): at a point of `supp Θ`, a structure describing `T̂` with sheets in the integration
class and open set inside `W'`. -/
theorem t4zi_exists_tame_subset (P : OrientedRegularPerturbation A f m) {x : A.Obj}
    (hx : x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ))) {W' : Set A.Obj} (hW' : IsOpen W')
    (hxW : x ∈ W') :
    ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
      (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        C.U ⊆ W' := by
  obtain ⟨C₀, hC₀⟩ := P.loc x hx
  obtain ⟨C, hS, hCT, hCW, -⟩ := EpLocal.exists_restrict_mem_sheets_subset
    (A.baseEP.epFormsInftyEval (m + 1)) (EpGroupoid.FormEval.tameOpen _) C₀ hC₀ hW' hxW
  exact ⟨C, hS, hCT, hCW⟩

end Generic

section Zero

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}

/-- **The local measure vanishes where the form vanishes on the sheets** ((9.21), 2021 p. 441):
if `ω(α) = 0` for every tuple `α` tangent to a sheet `Mᵢ` at a point of `Mᵢ`, then
`μ_ω^{U(x)}(K) = 0` for every `K`. -/
theorem t4zi_localMeasure_eq_zero (F : X.FormEval n Ω) (hn : 0 < n) {x : Obj}
    (C : X.OrientedTameStructure n Θ x) (w : Ω)
    (h : ∀ i, ∀ y ∈ C.M i, ∀ α : Fin n → X.PObj.TangentSpace,
      (∀ j, α j ∈ X.PObj.submanifoldTangent (C.M i) y) → F.ev w α = 0)
    (K : Set X.OrbitSpace) : C.localMeasure (F.sheetIntegration hn) w K = 0 := by
  unfold OrientedTameStructure.localMeasure OrientedTameStructure.sheetSum
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
  exact F.integ_eq_zero_of_ev_eq_zero w _ _ fun y hy α hα => h i y hy.2 α hα

end Zero

section Pullback

open Polyfold.PolyfoldClass EPLocalization EPLocalization.EPLoc CategoryTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) {k : ℕ}

/-- **`Φ^*τ` vanishes on tuples over points where `τ` vanishes**: `(Φ^*τ)(α) = τ_{Φ y}(TΦ α)`. -/
theorem t4zi_evalFamily_eq_zero {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    {P : MPolyfold Y} {f : Y → X} (hf : P.IsScSmoothMap (manifoldMPolyfold I M h) f)
    (τ : ManifoldForm I M k) (α : Fin k → P.TangentSpace)
    (hτ : ∀ i, τ (h (f (P.levelVal 1 (P.tangentProj (α i))))) = 0) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf (formFamily h τ)) α = 0 := by
  unfold MPolyfold.evalFamily
  split_ifs with hn hα
  · rw [MPolyfold.formPullback_apply, formFamily_apply, MPolyfold.levelVal_liftLevelOneMap,
      hτ ⟨0, hn⟩]
    rfl
  · rfl
  · rfl

variable {Z : Type u} [TopologicalSpace Z] (p : PolyfoldStructure Z)

/-- **`f̂^*τ` on a tuple tangent to a smooth submanifold** (2021 Theorem 16.2.6, p. 721): for
`f̂ = [(F, [Φ])]` into the polyfold of a manifold `M` and a `C^∞` form `τ` on `M`, read on the
structure `p`, the value is `(Φ^*τ)(α)`. -/
theorem t4zi_ev_pullback_toScForm {f : p.X.Obj → X}
    (hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f)
    (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {G : Z → X}
    (hG : ∀ x, G (p.β (p.X.X.π x)) = f x) {c : PolyfoldClass Z}
    (hp : (⟦p⟧ : PolyfoldClass Z) = c) (τ : ManifoldForm I M k)
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) {N : Set p.X.Obj}
    (hN : p.X.X.PObj.IsSmoothSubmanifold N) {y : p.X.Obj} (hy : y ∈ N)
    {α : Fin k → p.X.X.PObj.TangentSpace} (hα : ∀ i, α i ∈ p.X.X.PObj.submanifoldTangent N y) :
    (p.X.epFormsInftyEval k).ev (ScForm.toStructure p hp
      (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hG hp) k
        (toScForm I M h τ hτ))) α =
      MPolyfold.evalFamily (MPolyfold.formPullback hf (formFamily h τ)) α := by
  have h1 := toStructure_pullback_toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hG hp k
    ((manifoldStructure I M h).X.epFormsInftyOf k 0 ⟨formFamily h τ, formFamily_mem_epForms h hτ⟩)
  have h2 := h1.trans (EP.epFormsInftyPullback_of _ _ _ _)
  refine (congrArg (fun w => (p.X.epFormsInftyEval k).ev w α) h2).trans ?_
  exact (p.X.epFormsInftyEval_of_zero k _ hN hy hα)

end Pullback

end GWMemoir
