import SFT.SpecialCoordinates
import SFT.Invariance.SheetRegular
import Polyfold.Chapter9.AllStructures
import GWMemoir.P1Frm1
import GWMemoir.General.ConstantIntegralProduct

/-!
# Forms pulled back from a vector space

HWZ, *Polyfold and Fredholm Theory*, pp. 197, 372 and Theorem 11.2.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

Let `ψ : X → W` be an sc-smooth map from the objects of an ep-groupoid into a vector space, with the same values at isomorphic objects, and `η` a smooth form on `W`.

* `EP.pulledForm`: the form `ψ^*η` in `Ω_{ep,∞}(X)`;
* `EP.pulledForm_ev`: its value on tangent vectors of a finite-dimensional submanifold is `η(ψ(y))(Tψ v₁, …, Tψ v_k)`;
* `EP.epFormsInftyD_pulledForm`: `d(ψ^*η) = ψ^*(dη)`;
* `cylForm h g c`: the form `h(t) g(v) c` on `ℝ × V`, for a form `c` of top degree on `V`; `extDeriv_cylForm_eq_zero`: `d` of it is zero at the points `(t, v)` where `h` is constant near `t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. The pull-back -/

section Pull

variable {A : EP.{1}} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}

variable (W) in
/-- The vector space `W` as an ep-groupoid without other morphisms than the identities. -/
abbrev vecEP : EP.{1} := (manifoldStructure 𝓘(ℝ, W) W Homeomorph.ulift.{1}).X

/-- The functor of an invariant sc-smooth map into a vector space. -/
def vecFunctor {ψ : A.Obj → ULift.{1} W} (hψ : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{1}) ψ) (hinv : ∀ φ : A.Mor, ψ (A.X.src φ) = ψ (A.X.tgt φ)) :
    EpFunctor A.X (vecEP W).X where
  obj := ψ
  mor φ := ψ (A.X.src φ)
  src_mor _ := rfl
  tgt_mor φ := hinv φ
  mor_comp φ χ h := by
    change ψ (A.X.src (A.X.comp φ χ)) = ψ (A.X.src φ)
    rw [A.X.src_comp φ χ h, h, hinv χ]
  mor_unit x := by
    change ψ (A.X.src (A.X.unit x)) = ψ x
    rw [A.X.src_unit]
  isScSmoothMap_obj := hψ
  isScSmoothMap_mor := hψ.comp A.X.isScSmoothMap_src

/-- A smooth form on a vector space is smooth as a form on a manifold. -/
theorem contMDiffForm_of_contDiff {η : W → W [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) : ManifoldForm.ContMDiffForm (M := W) 𝓘(ℝ, W) ∞ η := fun x => by
  rw [chartForm_self]
  exact hη.contDiffOn

/-- `d` on the manifold `W` is the exterior derivative of the vector space. -/
theorem extDeriv_eq_extDeriv (η : W → W [⋀^Fin k]→L[ℝ] ℝ) : ManifoldForm.extDeriv (I := 𝓘(ℝ, W)) (M := W) η = _root_.extDeriv η := by
  funext x
  refine (extDeriv_eq_chart (I := 𝓘(ℝ, W)) (M := W) η x).trans ?_
  rw [chartForm_self]
  rfl

theorem contDiff_extDeriv {η : W → W [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (_root_.extDeriv η) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ).contDiff.comp (hη.fderiv_right (by simp))

variable {ψ : A.Obj → ULift.{1} W} (hψ : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{1}) ψ) (hinv : ∀ φ : A.Mor, ψ (A.X.src φ) = ψ (A.X.tgt φ))

/-- **The form `ψ^*η`.** -/
def pulledForm {η : W → W [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) : A.epFormsInfty k :=
  EP.epFormsInftyPullback (vecFunctor hψ hinv) k ((vecEP W).epFormsInftyOf k 0 ⟨formFamily Homeomorph.ulift.{1} (I := 𝓘(ℝ, W)) (M := W) η, formFamily_mem_epForms Homeomorph.ulift.{1} (contMDiffForm_of_contDiff hη)⟩)

/-- **`d(ψ^*η) = ψ^*(dη)`.** -/
theorem epFormsInftyD_pulledForm {η : W → W [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) : A.epFormsInftyD k (pulledForm hψ hinv hη) = pulledForm hψ hinv (contDiff_extDeriv hη) := by
  have h1 := LinearMap.congr_fun (EP.epFormsInftyD_comp_epFormsInftyPullback (vecFunctor hψ hinv) k) ((vecEP W).epFormsInftyOf k 0 ⟨formFamily Homeomorph.ulift.{1} (I := 𝓘(ℝ, W)) (M := W) η, formFamily_mem_epForms Homeomorph.ulift.{1} (contMDiffForm_of_contDiff hη)⟩)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  refine h1.trans (congrArg _ ?_)
  rw [EP.epFormsInftyD_of, ← EP.epFormsInftyOf_epFormsMap (A := vecEP W) (k + 1) (Nat.zero_le 1), EP.epFormsMap_succ _ _ le_rfl, EP.epFormsMap_self]
  congr 1
  refine Subtype.ext ((p1fm_extD_formFamily Homeomorph.ulift.{1} (I := 𝓘(ℝ, W)) (M := W) (contMDiffForm_of_contDiff hη)).trans ?_)
  rw [extDeriv_eq_extDeriv]
  rfl

/-- **The value of `ψ^*η`** on tangent vectors of a finite-dimensional submanifold at `y`. -/
theorem pulledForm_ev (hk : 0 < k) {η : W → W [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) {N : Set A.Obj} (hN : A.X.PObj.IsSmoothSubmanifold N) {y : A.Obj} (hy : y ∈ N) {v : Fin k → A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ A.X.PObj.submanifoldTangent N y) :
    (A.epFormsInftyEval k).ev (pulledForm hψ hinv hη) v = η (ψ y).down fun i => imageVec Homeomorph.ulift.{1} hψ (v i) := by
  unfold pulledForm
  rw [EP.epFormsInftyPullback_of, A.epFormsInftyEval_of_zero k _ hN hy hv]
  have hx : y ∈ A.X.PObj.levelSet 1 := by
    have := (hv ⟨0, hk⟩).1
    rw [← this]
    exact levelVal_mem _
  obtain ⟨x, rfl⟩ : ∃ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x = y := ⟨A.X.PObj.levelMk 1 y hx, A.X.PObj.levelVal_levelMk 1 y hx⟩
  have h1 : ∀ i, v i ∈ A.X.PObj.tangentFiber x := fun i => A.X.PObj.levelVal_injective 1 (hv i).1
  refine (EpGroupoid.epFormEval_ev_eq A.X hk _ fun i => ⟨v i, h1 i⟩).trans ?_
  rw [EP.coe_epFormsPullback]
  refine (congrArg (fun f => f fun i => (⟨v i, h1 i⟩ : A.X.PObj.tangentFiber x)) (formPullback_formFamily Homeomorph.ulift.{1} (I := 𝓘(ℝ, W)) (M := W) hψ η x)).trans ?_
  exact congrArg (η _) (funext fun i => imageLin_apply Homeomorph.ulift.{1} hψ _)

end Pull

/-! ## 2. The form `h(t) g(v) c` -/

section Cyl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

/-- The form `h(t) g(v) c` on `ℝ × V`. -/
def cylForm (h : ℝ → ℝ) (g : V → ℝ) (c : V [⋀^Fin m]→L[ℝ] ℝ) : ℝ × V → (ℝ × V) [⋀^Fin m]→L[ℝ] ℝ := fun p => (h p.1 * g p.2) • c.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ V)

@[simp] lemma cylForm_apply (h : ℝ → ℝ) (g : V → ℝ) (c : V [⋀^Fin m]→L[ℝ] ℝ) (p : ℝ × V) (v : Fin m → ℝ × V) : cylForm h g c p v = h p.1 * g p.2 * c fun i => (v i).2 := rfl

theorem contDiff_cylForm {h : ℝ → ℝ} {g : V → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (c : V [⋀^Fin m]→L[ℝ] ℝ) : ContDiff ℝ ∞ (cylForm h g c) :=
  ((hh.comp contDiff_fst).mul (hg.comp contDiff_snd)).smul contDiff_const

/-- A form of degree above the dimension is zero. -/
theorem eq_zero_of_finrank_lt (hm : finrank ℝ V < m) (c : V [⋀^Fin m]→L[ℝ] ℝ) : c = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine AlternatingMap.map_linearDependent (K := ℝ) c.toAlternatingMap v fun h => ?_
  have h1 := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  omega

/-- **`d(h(t) g(v) c) = 0`** where `h` is locally constant, for `c` of top degree. -/
theorem extDeriv_cylForm_eq_zero (hm : m = finrank ℝ V) {h : ℝ → ℝ} {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (c : V [⋀^Fin m]→L[ℝ] ℝ) {p : ℝ × V} {a : ℝ} (hp : ∀ᶠ t in 𝓝 p.1, h t = a) : _root_.extDeriv (cylForm h g c) p = 0 := by
  let β : V → V [⋀^Fin m]→L[ℝ] ℝ := fun v => (a * g v) • c
  have h1 : cylForm h g c =ᶠ[𝓝 p] fun x => (β x.2).compContinuousLinearMap (fderiv ℝ (Prod.snd : ℝ × V → V) x) := by
    filter_upwards [continuous_fst.continuousAt.eventually hp] with x hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [fderiv_snd]
    simp only [cylForm_apply, hx]
    rfl
  have hβ : ContDiff ℝ ∞ β := (contDiff_const.mul hg).smul contDiff_const
  rw [h1.extDeriv_eq, extDeriv_pullback (r := ∞) (hβ.differentiable (by simp)).differentiableAt contDiff_snd.contDiffAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)), eq_zero_of_finrank_lt (by omega) (_root_.extDeriv β p.2)]
  rfl

end Cyl

end SFT
