import GWMemoir.G3E3
import GWMemoir.G1WF5
import GWMemoir.G3C2

/-!
# Integrals over the perturbed solution sets, and the forms `ev^*α`

2021 book, Theorem 16.6.6 and Proposition 9.5.13; memoir, Theorem 1.12, for the space `Z` of the
null-homotopic stable maps of genus `1` with one marked point into `E / Λ`.

* `g3e_isEffective`: the model of `Z` is effective; `g3e_integralEff_eq`: `∮ = ∫` over an effective
  ep-groupoid.
* **`g3e_integral_eq_of_pairs`**: for closed forms the integrals over two canonically oriented
  perturbed solution sets of `∂̄_{J₀}` agree, for any two pairs `(n, U)`, `(n', U')` which control
  compactness.
* **`g3eForm`**: the form `ev^*α` on `Z`; `g3eForm_closed`: it is closed for closed `α`;
  `g3e_extDeriv_eq_zero`, `g3eForm_closed_two`: for `dim E = 2` every `2`-form is.
* `g3eRep`: `ev^*α` on the model; **`g3eRep_ev`**: its value on the frame of a sheet
  `s : E / Λ → X` with `ev ∘ s = id` at `s(π e)` is `α_{π e}(b₁, …, bₙ)`.
* `g3e_exists_basis`: the orthonormal bases `(e, J₀ e)` of `E` for `dim E = 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

/-! ## 1. Effectiveness -/

section Eff

universe u

/-- **`∮ = ∫` over an effective ep-groupoid** (Proposition 9.5.13 (1)). -/
theorem g3e_integralEff_eq {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
    {X : EpGroupoid Obj Mor} {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
    {T : Obj → X.PObj.OrTangent →₀ ℚ} (hX : X.IsEffective) (F : X.FormEval n Ω) (hn : 0 < n)
    (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ EpGroupoid.supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T)
    (hlocL : ∀ x ∈ EpGroupoid.supp Θ, ∃ C : X.OrientedTameStructure n Θ x,
      C.Represents T ∧ C.rep.HasLUC) (w : Ω) :
    F.tameBranchedIntegralEff hn hΘ hcpt hT hlocL w = F.tameBranchedIntegral hn hΘ hcpt hT hloc w :=
  ((EpGroupoid.proposition_9_5_13_1 (F.sheetIntegration hn) hX hΘ hcpt hT _ _).2 w).symm

/-- **`d ∘ f̂^* = f̂^* ∘ d` on closed forms** (2021 p. 721), in all universes. -/
theorem g3e_d_pullback {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {c : PolyfoldClass Z} {d : PolyfoldClass W} (ev : ScMap c d) {k : ℕ} {τ : ScForm d k}
    (hτ : ScForm.d τ = 0) : ScForm.d (ScMap.pullback ev k τ) = 0 := by
  have h := LinearMap.congr_fun (ScMap.d_comp_pullback ev k) τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hτ, map_zero] at h
  exact h

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : TorusLattice E} [Fact L.Cocompact] {Z : Type 1}
  [TopologicalSpace Z] {c : PolyfoldClass Z}
  (ev : ScMap c (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})) {k : ℕ}
  (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) k) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α)

/-- The pull-back `ev^*α` of a form of a torus by an sc-smooth map. -/
def g3ePull : ScForm c k :=
  ScMap.pullback ev k (toScForm 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1} α hα)

/-- **The pull-back of a closed form of a torus is closed.** -/
theorem g3ePull_closed (h : ManifoldForm.extDeriv α = 0) : ScForm.d (g3ePull ev α hα) = 0 :=
  g3e_d_pullback ev (d_toScForm_eq_zero Homeomorph.ulift.{1} hα
    (extD_formFamily_eq_zero Homeomorph.ulift.{1} hα h))

end Pull

section Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {L : TorusLattice E} [Fact L.Cocompact] {q : ℕ} {s : TorusQ L → Obj} {r : Obj → TorusQ L}

/-- **The pull-back of a form by a left inverse of the sheet, on the frame of the sheet**: for `f`
with `f(s(m)) = m`, `(f^*τ)(fr b e) = τ_{π e}(b₁, …, bₙ)`. -/
theorem G3eSec.evalFamily_fr (S : G3eSec X L q s r) {f : Obj → ULift.{1} (TorusQ L)}
    (hf : X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) f)
    (hfs : f ∘ s = ULift.up) {n : ℕ} (hn : 0 < n) (τ : ManifoldForm 𝓘(ℝ, E) (TorusQ L) n)
    (b : OrthonormalBasis (Fin n) ℝ E) (e : E) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf (formFamily Homeomorph.ulift.{1} τ))
      (S.fr b e) = τ (torusPi L e) (fun j => b j) := by
  have h0 : f (s (torusPi L e)) = ULift.up (torusPi L e) := congrFun hfs _
  have key := t4zl_evalFamily_pullback (h := Homeomorph.ulift.{1}) hf τ hn (S.levelVal_fr b e)
    (w := fun j => b j) fun j y' hy' => by
      rw [h0] at hy'
      rw [show MPolyfold.tangentMap hf (S.fr b e j) = MPolyfold.tangentMap (hf.comp S.smooth)
        (g1wTVec L (torusPi L e) (b j)) from
          (congrFun (MPolyfold.tangentMap_comp hf S.smooth) _).symm]
      have hm : (torusPi L e) ∈ (g1wTCh L ((Homeomorph.ulift.{1} : _ ≃ₜ TorusQ L)
          ((manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}).levelVal 1 y'))).source := by
        rw [hy']; exact mem_g1wTCh L _
      refine (t4zl_tangentChartMap_of_hasFDerivAt (P := g1wTP L) (hf.comp S.smooth)
        (isChart_g1wTCh L (torusPi L e)) (isOpen_g1wTCh_O L _) (isRelOpen_g1wTCh L _)
        (isChart_baseChart Homeomorph.ulift.{1} y') (levelVal_g1wTVec L _ _) (mem_g1wTCh L _)
        (by
          change f (s (torusPi L e)) ∈ _
          rw [h0]; exact hm) (D := ContinuousLinearMap.id ℝ E) ?_).trans
        (chartVec_g1wTVec L (mem_g1wTCh L _) (b j))
      rw [hfs]
      exact hasFDerivAt_g1wTCh L (mem_g1wTCh L _) hm
  rw [key, h0]
  rfl


/-- **The value of `ev^*α` on the frame of a sheet**, for an evaluation given by a map `f` on the
objects of a representative `p`. -/
theorem g3ePull_ev {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : TorusLattice E} [Fact L.Cocompact] {Z : Type 1}
  [TopologicalSpace Z] {c : PolyfoldClass Z} (p : PolyfoldStructure Z)
  (hp : (⟦p⟧ : PolyfoldClass Z) = c)
  {ev : ScMap c (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})}
  {f : p.X.Obj → ULift.{1} (TorusQ L)}
  (hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) f)
  (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {G : Z → ULift.{1} (TorusQ L)}
  (hG : ∀ x, G (p.β (p.X.X.π x)) = f x)
  (hev : ev = toTrivialScMap p (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})
    hf hinv hG hp)
  {q : ℕ} {s : TorusQ L → p.X.Obj} {r : p.X.Obj → TorusQ L} (S : G3eSec p.X.X L q s r)
  (hfs : f ∘ s = ULift.up) {k : ℕ} (hk : 0 < k)
  (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) k) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α)
  (b : OrthonormalBasis (Fin k) ℝ E) (e : E) :
  (p.X.epFormsInftyEval k).ev (ScForm.toStructure p hp (g3ePull ev α hα)) (S.fr b e) =
    α (torusPi L e) (fun j => b j) := by
  subst hev
  have h := t4zi_ev_pullback_toScForm (h := Homeomorph.ulift.{1}) p hf hinv hG hp α hα
    (S.submanifold isOpen_univ) (mem_image_of_mem s (mem_univ (torusPi L e)))
    (α := S.fr b e) fun j => S.fr_mem b isOpen_univ (mem_univ _) j
  have h2 := S.evalFamily_fr hf hfs hk α b e
  have h3 := h.trans h2
  exact h3


end Frame

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)

/-- **The model of the family is effective.** -/
theorem g3e_isEffective : (g2fMX hH).X.IsEffective :=
  (g2cS_isEffective hH.base).model (g2cBdlC hH).base

end Eff

/-! ## 2. Forms on a two-dimensional torus -/

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 2) (L : TorusLattice E)

include hE in
/-- **Every `2`-form on `E / Λ`, `dim E = 2`, is closed.** -/
theorem g3e_extDeriv_eq_zero (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2) :
    ManifoldForm.extDeriv α = 0 := by
  have h3 : ∀ v : Fin 3 → E, ¬ LinearIndependent ℝ v := fun v h => by
    have h1 := h.fintype_card_le_finrank
    rw [hE, Fintype.card_fin] at h1
    omega
  funext x
  ext v
  exact AlternatingMap.map_linearDependent (K := ℝ) (M := E)
    (ManifoldForm.extDeriv α x).toAlternatingMap v (h3 v)

include hE in
/-- **The bases `(e, J₀ e)`** of a two-dimensional `E` with a compatible `J₀`. -/
theorem g3e_exists_basis {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) {e : E} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E, b 0 = e ∧ b 1 = J₀ e := by
  have h2 : ∀ v, J₀ (J₀ v) = -v := fun v => by
    have := congrArg (fun A : E →L[ℝ] E => A v) hsq
    exact this
  have h3 : inner ℝ e (J₀ e) = 0 := by
    have h := hskew e e
    rw [real_inner_comm] at h
    linarith
  have h4 : ‖J₀ e‖ = 1 := by
    have h := hskew e (J₀ e)
    rw [h2, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he] at h
    nlinarith [norm_nonneg (J₀ e)]
  have ho : Orthonormal ℝ ![e, J₀ e] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact he
      · exact h4
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h3
      · exact (real_inner_comm _ _).trans h3
      · exact absurd rfl hij
  let b₀ := basisOfOrthonormalOfCardEqFinrank ho (by rw [Fintype.card_fin, hE])
  have hb : (b₀ : Fin 2 → E) = ![e, J₀ e] :=
    coe_basisOfOrthonormalOfCardEqFinrank ho _
  refine ⟨b₀.toOrthonormalBasis (by rw [hb]; exact ho), ?_, ?_⟩
  · rw [Module.Basis.coe_toOrthonormalBasis, hb]; rfl
  · rw [Module.Basis.coe_toOrthonormalBasis, hb]; rfl

end Two

open Neck

/-! ## 3. The independence of the perturbation -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ) [Fact L.Cocompact]

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
  X.hc0 X.hc1 X.hsl
local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "MM" => g2fMX (G2gAux.data L hsq hskew hδ0 hδ X)
local notation "DB" => G2gAux.dbar L hsq hskew hδ0 hδ X k' δ'
local notation "OR" => g2fOr L hsq hskew hδ0 hδ X k' δ'

/-- The input of Theorem 16.6.6 for the natural orientation: tame germs and the index `2`. -/
theorem g3e_germ : CanonicalGermInput (OR) (1 + 1) :=
  ⟨(g2gMain L hsq hskew hδ0 hδ X k' δ').fredholm, (g2fMain L hsq hskew hδ0 hδ X k' δ').index⟩

/-- **The integral of a closed form does not depend on the perturbation and on the pair**
(Theorem 16.6.6): `P` admissible for `(n, U)` and `P'` for `(n', U')`, both with the canonical
orientation of the natural orientation of `∂̄_{J₀}`. -/
theorem g3e_integral_eq_of_pairs
    {n n' : (g2cBdl (HH)).groupoid.OrbitSpace → ℝ}
    {U U' : Set (g2cGCT (G2gAux.data L hsq hskew hδ0 hδ X).base).toGroupoidStr.OrbitSpace}
    (hcc : (DB).1.ControlsCompactness n U) (hcc' : (DB).1.ControlsCompactness n' U')
    {P P' : OrientedPerturbation (DB).1 1}
    (a : P.IsAdmissible n U) (c : IsCanonicalSolutionSet (OR) P)
    (a' : P'.IsAdmissible n' U') (c' : IsCanonicalSolutionSet (OR) P')
    (τ : ScForm (X.bundle L hsq hskew hδ0 hδ).polyfold (1 + 1)) (hτ : ScForm.d τ = 0) :
    P.integral τ = P'.integral τ ∧ P.integralEff τ = P'.integralEff τ :=
  integral_eq_of_pairs (g2gMain L hsq hskew hδ0 hδ X k' δ').bump
    (g2gMain L hsq hskew hδ0 hδ X k' δ').boundary (g2gMain L hsq hskew hδ0 hδ X k' δ').compact
    hcc hcc' (g3e_germ L hsq hskew hδ0 hδ X k' δ') a c a' c' τ hτ

/-! ## 4. The forms `ev^*α` -/

variable {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) k)
  (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α)

/-- The evaluation `X.ev`, with source the polyfold of `X.bundle`. -/
def g3eEv : ScMap (X.bundle L hsq hskew hδ0 hδ).polyfold
    (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) := X.ev L hsq hskew hδ0 hδ

/-- **The form `ev^*α` on `Z`** (Theorem 16.2.6). -/
def g3eForm : ScForm (X.bundle L hsq hskew hδ0 hδ).polyfold k :=
  g3ePull (g3eEv L hsq hskew hδ0 hδ X) α hα

/-- **`ev^*α` is closed if `α` is.** -/
theorem g3eForm_closed (h : ManifoldForm.extDeriv α = 0) :
    ScForm.d (g3eForm L hsq hskew hδ0 hδ X α hα) = 0 :=
  g3ePull_closed (g3eEv L hsq hskew hδ0 hδ X) α hα h

/-- `ev^*α`, read on the model, as a family of forms. -/
def g3eRep : (g3cStr HH).toPolyfoldStructure.X.epFormsInfty k :=
  ScForm.toStructure (g3cStr HH).toPolyfoldStructure (toPolyfoldStructure_mem rfl)
    (g3eForm L hsq hskew hδ0 hδ X α hα)

theorem g3eForm_eq_mk : g3eForm L hsq hskew hδ0 hδ X α hα =
    ScForm.mk (c := (X.bundle L hsq hskew hδ0 hδ).polyfold) (g3cStr HH).toPolyfoldStructure
      (toPolyfoldStructure_mem rfl) (g3eRep L hsq hskew hδ0 hδ X α hα) :=
  (ScForm.mk_toStructure _ _ _).symm

theorem g3eEv_ret (x : (MM).Obj) : g2eEvObj (g3eObj HH x) =
    ULift.up (g3eRet L hsq hskew hδ0 hδ X x) := rfl

/-- The value at the marked point, as a map to the lifted torus, is sc-smooth. -/
theorem g3eEv_smooth : (MM).X.PObj.IsScSmoothMap
      (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})
      (fun x => ULift.up (g3eRet L hsq hskew hδ0 hδ X x)) :=
    (MPolyfold.isScSmoothMap_sigma_iff
      (P := fun i : ULift.{1} (G2cIx (CH)) => ((CH) i.down.1).P)).2 fun i =>
        g1yfCharts_ev L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1
          X.hsl i.down.1

theorem g3eEv_inv (φ : (MM).Mor) : ULift.up.{1} (g3eRet L hsq hskew hδ0 hδ X ((MM).X.src φ)) =
    ULift.up.{1} (g3eRet L hsq hskew hδ0 hδ X ((MM).X.tgt φ)) :=
  congrArg ULift.up (g3eRet_inv L hsq hskew hδ0 hδ X φ)

theorem g3eEv_β (x : (MM).Obj) : (g3eEv L hsq hskew hδ0 hδ X).toFun
    ((g3cStr HH).toPolyfoldStructure.β ((MM).X.π x)) = ULift.up (g3eRet L hsq hskew hδ0 hδ X x) :=
  rfl

/-- **`ev` is the map given by `g3eRet`** on the objects of the model. -/
theorem g3eEv_eq : g3eEv L hsq hskew hδ0 hδ X = toTrivialScMap (g3cStr HH).toPolyfoldStructure
    (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})
    (g3eEv_smooth L hsq hskew hδ0 hδ X) (g3eEv_inv L hsq hskew hδ0 hδ X)
    (F := (g3eEv L hsq hskew hδ0 hδ X).toFun) (g3eEv_β L hsq hskew hδ0 hδ X)
    (toPolyfoldStructure_mem rfl) := rfl

/-- **The value of `ev^*α` on the frame of the sheet**: `(ev^*α)(fr b e) = α_{π e}(b₁, …, bₙ)`. -/
theorem g3eRep_ev {q : ℕ} {s : TorusQ L → (MM).Obj}
    (S : G3eSec (MM).X L q s (g3eRet L hsq hskew hδ0 hδ X)) (hk : 0 < k)
    (b : OrthonormalBasis (Fin k) ℝ E) (e : E) :
    ((g3cStr HH).toPolyfoldStructure.X.epFormsInftyEval k).ev (g3eRep L hsq hskew hδ0 hδ X α hα)
      (S.fr b e) = α (torusPi L e) (fun j => b j) :=
  g3ePull_ev (g3cStr HH).toPolyfoldStructure (toPolyfoldStructure_mem rfl)
    (g3eEv_smooth L hsq hskew hδ0 hδ X) (g3eEv_inv L hsq hskew hδ0 hδ X)
    (g3eEv_β L hsq hskew hδ0 hδ X) (g3eEv_eq L hsq hskew hδ0 hδ X) S
    (funext fun m => congrArg ULift.up (S.left m)) hk α hα b e

/-- **`ev^*α` is closed for every `2`-form `α`** if `dim E = 2`. -/
theorem g3eForm_closed_two (hE : Module.finrank ℝ E = 2)
    (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) :
    ScForm.d (g3eForm L hsq hskew hδ0 hδ X α hα) = 0 :=
  g3eForm_closed L hsq hskew hδ0 hδ X α hα (g3e_extDeriv_eq_zero hE L α)

end Main

end GWMemoir
