import GWMemoir.TorusSheetInvariant

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the unit form on `Q³` and its pull-back by `ev`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, the sc-forms of a manifold (2021 p. 720) and the pull-back (Theorem 16.2.6, p. 721).

* `torusUnitForm b`: the translation-invariant `2n`-form `pr₁^*ω` on `Q³ = (E/Λ)³`,
  `ω(v₁, …, vₙ) = det_b(v₁, …, vₙ)`; in every chart of `Q³` it reads the constant `unitAlt b`
  (`chartForm_torusUnitForm`: the chart changes are translations), so it is `C^∞`
  (`contMDiffForm_torusUnitForm`) and closed (`extDeriv_torusUnitForm`); its sc-form is
  `torusUnitScForm b`, closed by `d_torusUnitScForm`.
* `isSubTuple_torusFrame`: a coordinate frame `α e` lies in the tangent space of a sheet of a
  structure described by kernels at `[ξ_e]`, so the forms of `Ω_{ep,∞}` are evaluated on it.
* **`torusEv_tangentChartMap`**: in the chart of `Q³`, the tangent map of `ev` sends a vector at
  `[ξ_e]` which reads `ξ_v` in the model chart to `(v, v, v)` (near `[ξ_e]`, `ev` reads the affine
  map `ξ ↦ (ξ(z_i) + c_i)_i`).
* **`evalFamily_pullback_torusUnitForm`**: `ev^*ω` takes the value `det_b(b) = 1` on the frames.

The unit form and the value of the invariant are in `GWMemoir.TorusUnitForm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

section Form

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E)

/-- The determinant of a basis as a continuous alternating map. -/
def basisDetC {k : ℕ} (b : Module.Basis (Fin k) ℝ E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  { b.det with
    cont := by
      have h : (fun v => b.det v) = fun v => (b.toMatrix v).det := funext fun v => b.det_apply v
      change Continuous fun v => b.det v
      rw [h]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Module.Basis.toMatrix_apply]
      exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j)) }

@[simp] lemma basisDetC_apply {k : ℕ} (b : Module.Basis (Fin k) ℝ E) (v : Fin k → E) :
    basisDetC b v = b.det v := rfl

/-- The constant form `v ↦ det_b(v₀)` on `(Fin 3 → E)`. -/
def unitAlt {k : ℕ} (b : Module.Basis (Fin k) ℝ E) : (Fin 3 → E) [⋀^Fin k]→L[ℝ] ℝ :=
  (basisDetC b).compContinuousLinearMap (ContinuousLinearMap.proj 0)

@[simp] lemma unitAlt_apply {k : ℕ} (b : Module.Basis (Fin k) ℝ E) (v : Fin k → Fin 3 → E) :
    unitAlt b v = b.det fun j => v j 0 := rfl

variable {L} in
/-- **The translation-invariant form `pr₁^*ω` on `Q³`**, `ω(b₁, …, bₙ) = 1`. -/
def torusUnitForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ManifoldForm (powModel E 3) (Fin 3 → TorusQ L) k := fun _ => unitAlt b

/-- **The chart changes of `Q³` are translations near each point.** -/
theorem torusPow_extendCoordChange_eventuallyEq (x y z : Fin 3 → TorusQ L)
    (hx : z ∈ (chartAt (ModelPi fun _ : Fin 3 => E) x).source)
    (hy : z ∈ (chartAt (ModelPi fun _ : Fin 3 => E) y).source) :
    ∃ c : Fin 3 → E, (powModel E 3).extendCoordChange (chartAt (ModelPi fun _ : Fin 3 => E) x)
        (chartAt (ModelPi fun _ : Fin 3 => E) y) =ᶠ[𝓝 ((chartAt (ModelPi fun _ : Fin 3 => E) x).extend
          (powModel E 3) z)] fun u => u + c := by
  have key : ∀ i, ∃ c : E, ∀ᶠ u in 𝓝 ((chartAt (ModelPi fun _ : Fin 3 => E) x).extend
      (powModel E 3) z), torusChart L (y i) (torusPi L (u i)) = u i + c := by
    intro i
    obtain ⟨c, hc⟩ := torus_trans_eq L (x i) (y i)
    have hxi : z i ∈ (torusChart L (x i)).source := hx i (mem_univ i)
    have hyi : z i ∈ (torusChart L (y i)).source := hy i (mem_univ i)
    have hmem : torusChart L (x i) (z i) ∈ ((torusChart L (x i)).symm ≫ₕ torusChart L (y i)).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨(torusChart L (x i)).map_source hxi, ?_⟩
      rw [mem_preimage, (torusChart L (x i)).left_inv hxi]
      exact hyi
    refine ⟨c, ?_⟩
    have hcont : Continuous fun u : Fin 3 → E => u i := continuous_apply i
    have := (hcont.continuousAt (x := (chartAt (ModelPi fun _ : Fin 3 => E) x).extend
      (powModel E 3) z)).preimage_mem_nhds
      ((((torusChart L (x i)).symm ≫ₕ torusChart L (y i)).open_source.mem_nhds hmem))
    filter_upwards [this] with u hu
    exact hc (u i) hu
  choose c hc using key
  refine ⟨c, ?_⟩
  filter_upwards [eventually_all.2 hc] with u hu
  funext i
  exact hu i

/-- **The tangent coordinate changes of `Q³` are the identity.** -/
theorem torusPow_chartChangeDeriv (x y z : Fin 3 → TorusQ L)
    (hx : z ∈ (chartAt (ModelPi fun _ : Fin 3 => E) x).source)
    (hy : z ∈ (chartAt (ModelPi fun _ : Fin 3 => E) y).source) :
    chartChangeDeriv (powModel E 3) (chartAt (ModelPi fun _ : Fin 3 => E) x)
      (chartAt (ModelPi fun _ : Fin 3 => E) y) z = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨c, hc⟩ := torusPow_extendCoordChange_eventuallyEq L x y z hx hy
  rw [chartChangeDeriv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  exact ((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq hc |>.fderiv

/-- In the chart at `x`, the chart expression of `torusUnitForm b` is the constant `unitAlt b`. -/
theorem chartForm_torusUnitForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) (x : Fin 3 → TorusQ L)
    {y : Fin 3 → E} (hy : y ∈ (extChartAt (powModel E 3) x).target) :
    ManifoldForm.chartForm (powModel E 3) (chartAt (ModelPi fun _ : Fin 3 => E) x)
      (torusUnitForm b) y = unitAlt b := by
  have hs : ((chartAt (ModelPi fun _ : Fin 3 => E) x).extend (powModel E 3)).symm y ∈
      (chartAt (ModelPi fun _ : Fin 3 => E) x).source := by
    rw [← (chartAt (ModelPi fun _ : Fin 3 => E) x).extend_source (I := powModel E 3)]
    exact ((chartAt (ModelPi fun _ : Fin 3 => E) x).extend (powModel E 3)).map_target hy
  ext v
  rw [ManifoldForm.chartForm_apply, torusPow_chartChangeDeriv L _ _ _ hs (mem_chart_source _ _)]
  rfl

/-- `torusUnitForm b` is `C^∞`. -/
theorem contMDiffForm_torusUnitForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ManifoldForm.ContMDiffForm (powModel E 3) ∞ (torusUnitForm (L := L) b) := fun x =>
  contDiffOn_const.congr fun _ hy => chartForm_torusUnitForm L b x hy

/-- `torusUnitForm b` is closed. -/
theorem extDeriv_torusUnitForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ManifoldForm.extDeriv (torusUnitForm (L := L) b) = 0 := by
  funext x
  rw [ManifoldForm.extDeriv_apply, ModelWithCorners.Boundaryless.range_eq_univ,
    extDerivWithin_univ]
  have hev : ManifoldForm.chartForm (powModel E 3) (chartAt (ModelPi fun _ : Fin 3 => E) x)
      (torusUnitForm b) =ᶠ[𝓝 (extChartAt (powModel E 3) x x)] fun _ => unitAlt b := by
    filter_upwards [(isOpen_extChartAt_target (I := powModel E 3) x).mem_nhds
      (mem_extChartAt_target x)] with y hy
    exact chartForm_torusUnitForm L b x hy
  rw [extDeriv, hev.fderiv_eq, fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)

end Form

section Torus

open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d
local notation "RT" => torusR L hsq hskew A G δ h0 hmono d k' δ' hδ

open TorusModelOrient MPolyfold AffOrient StrongBundle StrongRetr

include G k' δ' hδ in
/-- **The coordinate frames are tuples of tangent spaces of smooth submanifolds**: `α e` lies in
`T_{[ξ_e]}Mᵢ` for a sheet `Mᵢ` of a structure described by kernels at `[ξ_e]`. -/
theorem isSubTuple_torusFrame {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    {α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (e : E) :
    MPolyfold.IsSubTuple (SEPT).X.PObj (α e) := by
  obtain ⟨⟨n, U', hcc⟩, -, -⟩ :=
    torusIntegralFormula_hyps L hsq hskew A G δ h0 hmono d k' δ' hδ (Fact.out : L.Cocompact) hm
  obtain ⟨K, -, -, -⟩ :=
    torus_exists_kernelBranching L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm e
  have hΘ := torus_theta_eq L hsq hskew A G δ h0 hmono d k' δ' hδ
  obtain ⟨-, hσ⟩ := EpLocal.M_eq_of_indicator hΘ K.toLocalBranchingStructure (mem_range_self e)
  have hne : Nonempty K.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i₀⟩ := hne
  have hy : cstT e ∈ K.M i₀ := K.mem_M i₀
  set a₀ := lift L hsq hskew A δ h0 hmono d (cstT e) with ha₀
  have hyc : cstT e ∈ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter
      K.isOpen_O).φ.source := ⟨mem_lift L hsq hskew A δ h0 hmono d (cstT e), K.U_subset K.mem_U⟩
  refine ⟨K.M i₀, cstT e, (K.isSubmanifoldOfDim i₀).1, hy, fun j => ?_⟩
  have hT := torus_chartVec_tangent L hsq hskew A G δ h0 hmono d k' δ' hδ K hy a₀ hyc
  have hyc' : (⟨PUnit.unit, torusP L A δ h0 hmono a₀⟩ : (SEPT).Obj) ∈
      ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter K.isOpen_O).φ.source := by
    rw [ha₀, torusP_lift]; exact hyc
  have hαe : (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj (α e j)) =
      ⟨PUnit.unit, torusP L A δ h0 hmono a₀⟩ := by
    rw [ha₀, torusP_lift]; exact (hα e j).1
  have h1 := chartVec_restrictInter L hsq hskew A G δ h0 hmono d k' δ' PUnit.unit a₀ a₀
    K.isOpen_O hyc' hαe
  have hmem : chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter
      K.isOpen_O).isChart (α e j) ∈ (KT : Set ((E₀) 0)) := by
    have h2 := (hα e j).2
    change chartVec (mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).isChart (α e j) = _ at h2
    exact Eq.mpr (congrArg (· ∈ (KT : Set ((E₀) 0))) (h1.trans h2)) (crSc_cstSc0 J' G δ h0 hmono _)
  rw [← hT] at hmem
  obtain ⟨v, hv, hveq⟩ := hmem
  have := chartVec_injOn ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter
    K.isOpen_O).isChart hyc hv.1 (hα e j).1 hveq
  exact this ▸ hv

local notation "LT" => torusLabel L hsq hskew A δ h0 hmono d
local notation "GR" => gwRep (hTF := hTFT) (cT)

/-- The evaluation on the objects of the model. -/
abbrev torusEvObj (x : (SEPT).Obj) : ULift.{1} (Fin 3 → TorusQ L) :=
  evOrbit LT ((GR).β ((GR).X.X.π x))

theorem torusEvObj_mk (w : (E₀) 0) :
    torusEvObj L hsq hskew A δ h0 hmono d ⟨PUnit.unit, ULift.up (QuotientAddGroup.mk w)⟩ =
      ULift.up fun i => torusPi L (etaEv A δ h0 hmono (sphere3.marked i) w) := rfl

theorem mChart_symm_eq (a : TorusE A δ h0 hmono) (u : (E₀) 0) :
    (mChart L hsq hskew A δ h0 hmono d PUnit.unit a).φ.symm u =
      ⟨PUnit.unit, ULift.up (QuotientAddGroup.mk u)⟩ := by
  change (⟨PUnit.unit, (tChart L A δ h0 hmono a 0 hz0).symm u⟩ : (SEPT).Obj) = _
  rw [tChart_symm, add_zero]

/-- The evaluations at the marked points, `E₀ → E³`. -/
abbrev torusEvLin : (E₀) 0 →L[ℝ] (Fin 3 → E) :=
  ContinuousLinearMap.pi fun i => etaEv A δ h0 hmono (sphere3.marked i)

set_option maxHeartbeats 1000000 in
/-- **The tangent map of the evaluation at a constant map, in the chart of `Q³`**: a vector of
`X_Ψ` at `[ξ_e]` which reads `ξ_v` in the model chart is sent to `(v, v, v)`. -/
theorem torusEv_tangentChartMap
    (hf : (SEPT).X.PObj.IsScSmoothMap (powMPolyfold E (TorusQ L) 3)
      (torusEvObj L hsq hskew A δ h0 hmono d)) (e : E) {α : (SEPT).X.PObj.TangentSpace}
    (hαb : (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj α) = cstT e) {v : E}
    (hαv : MPolyfold.chartVec (cstChart L hsq hskew A δ h0 hmono d e).isChart α =
      cstSc0 (A := A) δ h0 hmono v)
    (y' : (powMPolyfold E (TorusQ L) 3).Level 1)
    (hy' : (powMPolyfold E (TorusQ L) 3).levelVal 1 y' = torusEvObj L hsq hskew A δ h0 hmono d (cstT e)) :
    (tangentChartMap (isChart_baseChart (I := powModel E 3) (M := Fin 3 → TorusQ L)
      Homeomorph.ulift y') (tangentMap hf α)).2 = fun _ => v := by
  set a := lift L hsq hskew A δ h0 hmono d (cstT e) with ha
  set φ := (mChart L hsq hskew A δ h0 hmono d PUnit.unit a).φ with hφdef
  have hφ : (SEPT).X.PObj.IsChart φ := (cstChart L hsq hskew A δ h0 hmono d e).isChart
  set ψ := baseChart (I := powModel E 3) (M := Fin 3 → TorusQ L) Homeomorph.ulift y' with hψdef
  have hψ := isChart_baseChart (I := powModel E 3) (M := Fin 3 → TorusQ L) Homeomorph.ulift y'
  set f := torusEvObj L hsq hskew A δ h0 hmono d with hfdef
  have hx : cstT e ∈ φ.source := mem_lift L hsq hskew A δ h0 hmono d (cstT e)
  have hα : α ∈ tangentChartSet φ := by
    change (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj α) ∈ φ.source
    rw [hαb]; exact hx
  have hfx : f (cstT e) ∈ ψ.source := by
    have := mem_baseChart_source (I := powModel E 3) (M := Fin 3 → TorusQ L) Homeomorph.ulift y'
    rw [hy'] at this; exact this
  have hfα : f ((SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj α)) ∈ ψ.source := by
    rw [hαb]; exact hfx
  rw [tangentChartMap_tangentMap hf hφ hψ hα hfα]
  set s := TangentPre.fdom φ f ψ with hsdef
  have hso : IsOpen s := TangentPre.isOpen_fdom hf φ ψ
  obtain ⟨W, hW, hWs⟩ := φ.exists_isOpen_image_eq (s := s) inter_subset_left hso
  have hO : IsOpen φ.model.O := tChart_isOpen_O L a 0 hz0
  have hUo : IsOpen (φ '' s) := hWs ▸ hO.inter hW
  have hrel : IsRelOpenInQuadrant φ.model.E φ.model.C (φ '' s) :=
    hWs ▸ (tRelOpen L A δ h0 hmono a).inter_isOpen hW
  have hsm := TangentPre.isScSmoothRetractMap_coord hf hφ hψ subset_rfl hso
  have hbase : φ.model.E.toBase 1 (tangentChartMap hφ α).1 = φ (cstT e) := by
    rw [tangentChartMap_fst hφ hα, (SEPT).X.PObj.toBase_levelLift hφ hα (levelVal_mem _), hαb]
  have hxs : φ (cstT e) ∈ φ '' s := ⟨_, ⟨hx, hfx⟩, rfl⟩
  have hp : tangentChartMap hφ α ∈ retractTangent φ.model.E φ.model.C (φ '' s) :=
    (TangentPre.mem_retractTangent_image_iff inter_subset_left hso (by rw [hbase]; exact hxs)).2
      (tangentChartMap_mem hφ hα)
  rw [retractTangentMap_apply hsm (ScRetraction.id hrel) (image_id _) hp]
  set u₀ := φ (cstT e) with hu₀
  set T := torusEvLin L A δ h0 hmono with hTdef
  set c : Fin 3 → E := fun i => torusLift L (torusPi L (T u₀ i)) - T u₀ i with hc
  have hpt : Homeomorph.ulift ((powMPolyfold E (TorusQ L) 3).levelVal 1 y') =
      fun i => torusPi L (T u₀ i) := by
    rw [hy']
    have h1 : cstT e = φ.symm u₀ := (φ.symm_apply_apply hx).symm
    have e2 : φ.symm u₀ = ⟨PUnit.unit, ULift.up (QuotientAddGroup.mk (u₀ : (E₀) 0))⟩ :=
      mChart_symm_eq L hsq hskew A δ h0 hmono d a u₀
    rw [h1, e2]
    rfl
  have hloc : ∀ u ∈ φ.model.O, (∀ i, ‖T u i - T u₀ i‖ < 1 / 4) →
      (ψ ∘ f ∘ φ.symm) u = T u + c := by
    intro u _ hn
    have e3 : φ.symm u = ⟨PUnit.unit, ULift.up (QuotientAddGroup.mk (u : (E₀) 0))⟩ :=
      mChart_symm_eq L hsq hskew A δ h0 hmono d a u
    simp only [Function.comp_apply]
    rw [e3]
    change (chartAt (ModelPi fun _ : Fin 3 => E)
      (Homeomorph.ulift ((powMPolyfold E (TorusQ L) 3).levelVal 1 y'))).extend (powModel E 3)
        (fun i => torusPi L (T u i)) = _
    rw [hpt]
    exact (torus_pow_chart_near L (w := fun i => T u₀ i) (v := fun i => T u i) hn).2
  have hD : scDeriv (ScRetraction.id hrel).U ((ψ ∘ f ∘ φ.symm) ∘ ScRetraction.id hrel)
      (tangentChartMap hφ α).1 = T := by
    have hx1 : (tangentChartMap hφ α).1 ∈ φ.model.E.lvlSet (φ '' s) 1 := by
      change φ.model.E.toBase 1 (tangentChartMap hφ α).1 ∈ φ '' s
      rw [hbase]; exact hxs
    have hU1 : IsOpen (φ.model.E.lvlSet (φ '' s) 1) := hUo.preimage (φ.model.E.toBase 1).continuous
    refine IsSc1.scDeriv_eq_of_hasFDerivWithinAt
      (hsm.comp_isScSmooth (ScRetraction.id hrel) (image_id _)).isSc1 hx1
      (hU1.uniqueDiffWithinAt hx1) ?_
    have hT : HasFDerivAt (fun z => T (φ.model.E.toBase 1 z) + c) (T.comp (φ.model.E.toBase 1))
        (tangentChartMap hφ α).1 := ((T.comp (φ.model.E.toBase 1)).hasFDerivAt).add_const c
    have hNo : IsOpen {z : φ.model.E 1 | ∀ i, ‖T (φ.model.E.toBase 1 z) i - T u₀ i‖ < 1 / 4} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_norm.comp
        (((continuous_apply i).comp (T.comp (φ.model.E.toBase 1)).continuous).sub
          continuous_const)) continuous_const
    have hp1 : (tangentChartMap hφ α).1 ∈
        {z : φ.model.E 1 | ∀ i, ‖T (φ.model.E.toBase 1 z) i - T u₀ i‖ < 1 / 4} := by
      intro i
      rw [hbase, sub_self, norm_zero]; norm_num
    have hOs : φ '' s ⊆ φ.model.O := by rw [hWs]; exact inter_subset_left
    refine hT.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hp1)]
        with z hz hzN
      exact hloc _ (hOs hz) hzN
    · show (ψ ∘ f ∘ φ.symm) (φ.model.E.toBase 1 (tangentChartMap hφ α).1) = _
      exact hloc _ (hOs (by rw [hbase]; exact hxs)) hp1
  change scDeriv (ScRetraction.id hrel).U ((ψ ∘ f ∘ φ.symm) ∘ ScRetraction.id hrel)
      (tangentChartMap hφ α).1 (tangentChartMap hφ α).2 = _
  rw [hD]
  change T (MPolyfold.chartVec hφ α) = _
  rw [show MPolyfold.chartVec hφ α = cstSc0 (A := A) δ h0 hmono v from hαv]
  funext i
  change torusEta (cstSc0 (A := A) δ h0 hmono v) (sphere3.marked i) = v
  rw [torusEta_cst]


local notation "PQ" => powMPolyfold E (TorusQ L) 3
local notation "GM" => gwRep_mem (hTF := hTFT) (hLF := hLFT) (cT)

/-- The representative on `Q³` of the sc-form of `torusUnitForm b`. -/
abbrev torusUnitRep {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    (trivialStructure (powMPolyfold E (TorusQ L) 3)).X.epFormsInfty k :=
  (trivialStructure (powMPolyfold E (TorusQ L) 3)).X.epFormsInftyOf k 0
    ⟨formFamily Homeomorph.ulift (torusUnitForm (L := L) b),
      formFamily_mem_epForms Homeomorph.ulift (contMDiffForm_torusUnitForm L b)⟩

/-- **The unit form on `Q³`** as an sc-differential form on the polyfold `Q³` (2021 p. 720). -/
abbrev torusUnitScForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ScForm (powClass E (TorusQ L) 3) k :=
  ScForm.mk (trivialStructure (powMPolyfold E (TorusQ L) 3)) rfl (torusUnitRep L b)

/-- The unit form is closed. -/
theorem d_torusUnitScForm {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ScForm.d (torusUnitScForm L b) = 0 :=
  d_toScForm_eq_zero Homeomorph.ulift (contMDiffForm_torusUnitForm L b)
    (extD_formFamily_eq_zero Homeomorph.ulift (contMDiffForm_torusUnitForm L b)
      (extDeriv_torusUnitForm L b))

/-- The evaluation on the objects of the model is constant along the morphisms. -/
theorem torusEvObj_inv (φ : (GR).X.Mor) :
    torusEvObj L hsq hskew A δ h0 hmono d ((GR).X.X.src φ) =
      torusEvObj L hsq hskew A δ h0 hmono d ((GR).X.X.tgt φ) :=
  congrArg (fun z => evOrbit LT ((GR).β z)) (GroupoidStr.π_src_eq_π_tgt _ φ)

/-- The evaluation on the objects of the model is sc-smooth. -/
theorem torusEvObj_isScSmoothMap :
    (GR).X.X.PObj.IsScSmoothMap PQ (torusEvObj L hsq hskew A δ h0 hmono d) :=
  (MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ =>
    torus_evaluation_scSmooth L hsq hskew A δ h0 hmono d _

/-- `ev` as the class of `(ev, [Φ])`, `Φ` the functor of the evaluation on the objects. -/
theorem torusEv_eq_mk :
    torusEv L hsq hskew A δ h0 hmono d = ScMap.mk (GR) (GM) (trivialStructure (PQ)) rfl
      (toTrivialPSHom (GR) (PQ) (torusEvObj_isScSmoothMap L hsq hskew A δ h0 hmono d)
        (torusEvObj_inv L hsq hskew A δ h0 hmono d) (F := evOrbit LT) (fun _ => rfl)) := rfl

/-- **`ev^*ω` on a coordinate frame**: `det_b(v ↦ (Tev v)₁)` at `α e`, which is `det_b(b) = 1`. -/
theorem evalFamily_pullback_torusUnitForm {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)
    (hf : (SEPT).X.PObj.IsScSmoothMap PQ (torusEvObj L hsq hskew A δ h0 hmono d))
    {α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (e : E) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf
      (formFamily Homeomorph.ulift (torusUnitForm (L := L) (torusBasis hm)))) (α e) = 1 := by
  have hn : 0 < m' + 1 := Nat.succ_pos m'
  have hfib : ∀ j, α e j ∈ (SEPT).X.PObj.tangentFiber
      ((SEPT).X.PObj.tangentProj (α e ⟨0, hn⟩)) := fun j =>
    MPolyfold.level_ext ((hα e j).1.trans (hα e ⟨0, hn⟩).1.symm)
  rw [MPolyfold.evalFamily, dif_pos hn, dif_pos hfib, MPolyfold.formPullback_apply,
    formFamily_apply]
  change (torusBasis hm).det _ = 1
  have hK : ∀ j, (tangentChartMap (isChart_baseChart (I := powModel E 3)
      (M := Fin 3 → TorusQ L) Homeomorph.ulift (MPolyfold.liftLevelOneMap hf
        ((SEPT).X.PObj.tangentProj (α e ⟨0, hn⟩))))
      (MPolyfold.tangentFiberMap hf ((SEPT).X.PObj.tangentProj (α e ⟨0, hn⟩))
        ⟨α e j, hfib j⟩).1).2 = fun _ => torusBasis hm j := by
    intro j
    rw [show ((MPolyfold.tangentFiberMap hf ((SEPT).X.PObj.tangentProj (α e ⟨0, hn⟩))
      ⟨α e j, hfib j⟩).1 : (powMPolyfold E (TorusQ L) 3).TangentSpace) = MPolyfold.tangentMap hf (α e j) from
      MPolyfold.coe_tangentFiberMap_apply hf _]
    exact torusEv_tangentChartMap L hsq hskew A δ h0 hmono d hf e (hα e j).1 (hα e j).2 _
      (by
        rw [MPolyfold.levelVal_liftLevelOneMap, (hα e ⟨0, hn⟩).1])
  simp only [hK]
  exact (torusBasis hm).det_self

end Torus

end GWMemoir
