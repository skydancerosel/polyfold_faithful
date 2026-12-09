import GWMemoir.Torus4ZL2
import GWMemoir.Torus4ZL4
import GWMemoir.Torus4ZS3

/-!
# The tangent map of `ev = (ev₁, γ)` at the constant maps of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Theorem 2.3.16 (the tangent map), §4.4 and
Theorem 16.2.6 (p. 721), in the model `X_Ψ = Σ_i O_i` with the model charts
`T4zOrient.zmChart κ a`.

* `T4zOrient.zEvF`: `(ev₁, γ)` on the objects of the model; `zEvF_mk`: on the smooth summand it
  is `(κ, [ξ]) ↦ (π ξ(z₁), χ⁻¹ κ)`.
* `z_tangentChartMap_ev`: at `(κ, [ξ_e])` a tangent vector reading `(c, ξ_v)` in a model chart is
  sent to the vector reading `(v, D(c_w ∘ χ̂⁻¹)(R c))` in the chart of `T^{2n} × S²` at
  `(π e, w)`, `w = χ⁻¹ κ`.
* `zEvF_isScSmoothMap`, `zObj_mem_source`.
* **`z_evalFamily_ev`**: `((ev₁, γ)^*τ)(α) = b(κ)` on a tuple over `(κ, [ξ_e])` whose chart
  vectors are `(c_j, ξ_{v_j})`, `(v_j, c_j) = ψ₀⁻¹ e_j` (`t4zlPsi`): the images under
  `1 × Dχ̂` are the vectors of the basis `B`, and `det_B B = 1`.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
local notation "FZ" => dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ)
local notation "hfZ" => memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
  k' δ' hδs
local notation "SEPZ" => t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "JT" => torusJ L J₀ hsq
local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => fibSc (torusJ L J₀ hsq) As δs h0s hmonos
local notation "T₀" => t4Op (torusJ L J₀ hsq) Gs δs h0s hmonos
local notation "Λs" => torus4ΛStd

namespace T4zOrient

open StrongBundle StrongRetr AffOrient TorusModelOrient MPolyfold

/-- **`(ev₁, γ)` on the objects of the model `X_Ψ`** (the map `Φ` of `zsEv`). -/
abbrev zEvF (x : (SEPZ).Obj) : ULift.{1} (TorusQ L × S2) :=
  ULift.up
    (t4γEv1Obj L hsq hskew As δs h0s hmonos c
      ((gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed
        t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)).modelObjMap
        (CZ).base.Ψ x),
     t4γObj L hsq hskew As δs h0s hmonos c
      ((gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed
        t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)).modelObjMap
        (CZ).base.Ψ x))

/-- **On the smooth summand `(ev₁, γ)(κ, [ξ]) = (π ξ(z₁), χ⁻¹ κ)`.** -/
theorem zEvF_mk (κ' : Λs) (b : TorusE As δs h0s hmonos) :
    zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT ⟨ULift.up none, (κ', torusP L As δs h0s hmonos b)⟩ =
      ULift.up (torusPi L (etaEv As δs h0s hmonos (pt 0) b.down.1),
        nodeU_chart.symm (κ' : ℂ)) :=
  congrArg ULift.up (Prod.ext rfl (t4γ_sm _))

/-- The second factor of the derivative: `D(c_w ∘ χ̂⁻¹)(R κ) ∘ R`, `w = χ⁻¹ κ`. -/
abbrev zD2 (κ : ℂ) : ℂ →L[ℝ] E2 :=
  (chartChangeDeriv 𝓘(ℝ, E2) t4fChi (chartAt E2 (nodeU_chart.symm κ)) (nodeU_chart.symm κ)).comp
    (t4zlR : ℂ →L[ℝ] E2)

theorem nodeU_symm_mem (κ : ℂ) : nodeU_chart.symm κ ∈ t4fChi.source :=
  nodeU_chart.map_target (by
    change κ ∈ (holChart (-1) (by norm_num)).target
    exact mem_univ κ)

theorem nodeU_right_inv (κ : ℂ) : nodeU_chart (nodeU_chart.symm κ) = κ :=
  nodeU_chart.right_inv (by
    change κ ∈ (holChart (-1) (by norm_num)).target
    exact mem_univ κ)

/-- `κ' ↦ c_w(χ⁻¹ κ')` has the derivative `zD2 κ` at `κ`. -/
theorem hasFDerivAt_zD2 (κ : ℂ) :
    HasFDerivAt (fun κ' : ℂ => chartAt E2 (nodeU_chart.symm κ) (nodeU_chart.symm κ'))
      (zD2 κ) κ := by
  have h := hasFDerivWithinAt_chartChangeDeriv (I := 𝓘(ℝ, E2)) (n := ∞) (by simp) t4fChi_mem
    (IsManifold.chart_mem_maximalAtlas (n := ∞) (nodeU_chart.symm κ)) (nodeU_symm_mem κ)
    (mem_chart_source E2 (nodeU_chart.symm κ))
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hpt : t4fChi.extend 𝓘(ℝ, E2) (nodeU_chart.symm κ) = t4zlR κ := by
    change Complex.orthonormalBasisOneI.repr (nodeU_chart (nodeU_chart.symm κ)) = _
    rw [nodeU_right_inv]; rfl
  rw [hpt] at h
  have h2 := h.comp κ (t4zlR : ℂ →L[ℝ] E2).hasFDerivAt
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun κ' => ?_)
  change _ = chartAt E2 (nodeU_chart.symm κ)
    (nodeU_chart.symm (Complex.orthonormalBasisOneI.repr.symm (t4zlR κ')))
  rw [show Complex.orthonormalBasisOneI.repr.symm (t4zlR κ') = κ' from
    Complex.orthonormalBasisOneI.repr.symm_apply_apply κ']

/-- `Dχ̂(w) ∘ D(c_w ∘ χ̂⁻¹)(R κ) ∘ R = R`. -/
theorem ccd_zD2 (κ c' : ℂ) :
    chartChangeDeriv 𝓘(ℝ, E2) (chartAt E2 (nodeU_chart.symm κ)) t4fChi (nodeU_chart.symm κ)
      (zD2 κ c') = t4zlR c' :=
  congrFun (congrArg DFunLike.coe (chartChangeDeriv_comp_self (I := 𝓘(ℝ, E2)) (n := ∞) (by simp)
    t4fChi_mem (IsManifold.chart_mem_maximalAtlas (n := ∞) (nodeU_chart.symm κ))
    (nodeU_symm_mem κ) (mem_chart_source E2 (nodeU_chart.symm κ)))) (t4zlR c')

variable (κ₀ : Λs) (a : TorusE As δs h0s hmonos)
  {V : Set (t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT).Obj} (hV : IsOpen V)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The tangent map of `(ev₁, γ)` at `(κ, [ξ_e])`**: a tangent vector reading `(c, ξ_v)` in a
model chart is sent to the vector reading `(v, D(c_w ∘ χ̂⁻¹)(R c))` in the chart of
`T^{2n} × S²` at `(π e, w)`, `w = χ⁻¹ κ`. -/
theorem z_tangentChartMap_ev
    (hf : (SEPZ).X.PObj.IsScSmoothMap (zsTargetPoly L) (zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT))
    (κ : Λs) (e : E) (he : cstPt L As δs h0s hmonos e ∈ tV L As δs h0s hmonos a)
    (hys : zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e ∈ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ.source)
    {α : (SEPZ).X.PObj.TangentSpace}
    (hαb : (SEPZ).X.PObj.levelVal 1 ((SEPZ).X.PObj.tangentProj α) = zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)
    {p : E × ℂ}
    (hαv : chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).isChart α = zL L As δs h0s hmonos p)
    (y' : (zsTargetPoly L).Level 1)
    (hy' : (zsTargetPoly L).levelVal 1 y' = zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)) :
    (tangentChartMap (isChart_baseChart (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift y')
      (tangentMap hf α)).2 = (p.1, zD2 (κ : ℂ) p.2) := by
  set φ := ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ with hφdef
  have hφ : (SEPZ).X.PObj.IsChart φ := ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).isChart
  set ψ := baseChart (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift y' with hψdef
  have hψ := isChart_baseChart (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift y'
  set T : (E₀) 0 →L[ℝ] E := etaEv As δs h0s hmonos (pt 0) with hTdef
  have hobj : zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e =
      ⟨ULift.up none, (κ, torusP L As δs h0s hmonos (cstPt L As δs h0s hmonos e))⟩ := rfl
  have hTe : T (cstSc0 (A := As) δs h0s hmonos e) = e := etaEv_cstSc0 L As δs h0s hmonos e
  have hfy : zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) = ULift.up (torusPi L e, nodeU_chart.symm (κ : ℂ)) := by
    rw [hobj, zEvF_mk]
    exact congrArg (fun v => ULift.up (torusPi L v, nodeU_chart.symm (κ : ℂ))) hTe
  have hpt : Homeomorph.ulift ((zsTargetPoly L).levelVal 1 y') =
      (torusPi L e, nodeU_chart.symm (κ : ℂ)) := by rw [hy', hfy]; rfl
  have hφy : φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) = ((κ : ℂ), cstSc0 (A := As) δs h0s hmonos e) := by
    rw [hobj]
    exact zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a κ _ he
  have hfx : zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) ∈ ψ.source := by
    have := mem_baseChart_source (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift y'
    rw [hy'] at this; exact this
  -- the open model
  have hOeq : φ.model.O = (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ '' ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.source ∩ V) := rfl
  have hO : IsOpen φ.model.O := by
    obtain ⟨W, hW, hWs⟩ := (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.exists_isOpen_image_eq
      (s := (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.source ∩ V) inter_subset_left
      ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.isOpen_source.inter hV)
    rw [hOeq, hWs]
    exact (t4Chart_isOpen_O L κ₀ a).inter hW
  have hrel : IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O := by
    have hC : φ.model.C = univ := t4Chart_model_C L κ₀ a
    rw [hC]; exact relOpen_of_isOpen hO
  -- the chart representative near the point
  set k : E := torusLift L (torusPi L e) - e with hk
  set Fx : φ.model.E 0 → E × E2 := fun z =>
    (T z.2 + k, chartAt E2 (nodeU_chart.symm (κ : ℂ)) (nodeU_chart.symm z.1)) with hFx
  have hloc : ∀ z ∈ φ.model.O, ‖T z.2 - e‖ < 1 / 4 → (ψ ∘ zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT ∘ φ.symm) z = Fx z := by
    intro z hz hn
    have hzs : φ.symm z ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.source := (φ.symm_mapsTo hz).1
    obtain ⟨κ', b, hb, hzb⟩ := exists_of_mem_zSource L hsq hskew As Gs δs h0s hmonos c hL h322 hT hzs
    have hz' : z = ((κ' : ℂ), (b.down.1 : (E₀) 0)) := by
      rw [← φ.apply_symm_apply hz, hzb]
      exact zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a κ' b hb
    simp only [Function.comp_apply]
    rw [hzb, zEvF_mk]
    change (chartAt (ModelProd E E2)
      (Homeomorph.ulift ((zsTargetPoly L).levelVal 1 y'))).extend (t4fI E)
        (torusPi L (T b.down.1), nodeU_chart.symm (κ' : ℂ)) = _
    rw [hpt, hz']
    refine Prod.ext ?_ rfl
    have hn' : ‖T b.down.1 - e‖ < 1 / 4 := by rw [hz'] at hn; exact hn
    exact (torus_chart_pi_near L (z₀ := e) (v := T b.down.1) hn').2
  have hDF : HasFDerivAt Fx ((T.comp (ContinuousLinearMap.snd ℝ ℂ ((E₀) 0))).prod
      ((zD2 (κ : ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ((E₀) 0)))) (φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)) := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact ((T.comp (ContinuousLinearMap.snd ℝ ℂ ((E₀) 0))).hasFDerivAt).add_const k
    · have h1 := hasFDerivAt_zD2 (κ : ℂ)
      have h2 : HasFDerivAt (fun z : φ.model.E 0 => z.1) (ContinuousLinearMap.fst ℝ ℂ ((E₀) 0))
          (φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)) := (ContinuousLinearMap.fst ℝ ℂ ((E₀) 0)).hasFDerivAt
      have h1' : HasFDerivAt (fun κ' : ℂ => chartAt E2 (nodeU_chart.symm (κ : ℂ))
          (nodeU_chart.symm κ')) (zD2 (κ : ℂ)) (φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)).1 := by
        rw [hφy]; exact h1
      exact h1'.comp _ h2
  have hD : HasFDerivAt (ψ ∘ zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT ∘ φ.symm) ((T.comp (ContinuousLinearMap.snd ℝ ℂ ((E₀) 0))).prod
      ((zD2 (κ : ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ((E₀) 0)))) (φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)) := by
    have hNo : IsOpen {z : φ.model.E 0 | ‖T z.2 - e‖ < 1 / 4} :=
      isOpen_lt (continuous_norm.comp ((T.continuous.comp continuous_snd).sub continuous_const))
        continuous_const
    have hmem : φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) ∈ φ.model.O ∩ {z : φ.model.E 0 | ‖T z.2 - e‖ < 1 / 4} := by
      refine ⟨φ.mapsTo_model _ hys, ?_⟩
      change ‖T (φ (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)).2 - e‖ < 1 / 4
      rw [hφy, hTe, sub_self, norm_zero]; norm_num
    refine hDF.congr_of_eventuallyEq ?_
    filter_upwards [(hO.inter hNo).mem_nhds hmem] with z hz
    exact hloc z hz.1 hz.2
  have h := t4zl_tangentChartMap_of_hasFDerivAt hf hφ hO hrel hψ hαb hys hfx hD
  rw [h, hαv]
  rw [zL_apply]
  refine Prod.ext ?_ rfl
  exact etaEv_cstSc0 L As δs h0s hmonos p.1

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`((ev₁, γ)^*τ)(α) = b(κ)`** on a tuple over `(κ, [ξ_e])` whose chart vectors in a model
chart are `(c_j, ξ_{v_j})`, `(v_j, c_j) = ψ₀⁻¹ e_j`: `1 × Dχ̂(w)` carries the images to the
basis `B`, and `det_B B = 1`. -/
theorem z_evalFamily_ev
    (hf : (SEPZ).X.PObj.IsScSmoothMap (zsTargetPoly L) (zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT))
    (κ : Λs) (e : E) (he : cstPt L As δs h0s hmonos e ∈ tV L As δs h0s hmonos a)
    (hys : zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e ∈ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ.source)
    {α : Fin (Module.finrank ℝ E + 1 + 1) → (SEPZ).X.PObj.TangentSpace}
    (hαb : ∀ j, (SEPZ).X.PObj.levelVal 1 ((SEPZ).X.PObj.tangentProj (α j)) = zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e)
    (hαv : ∀ j, chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).isChart (α j) =
      zL L As δs h0s hmonos ((t4zlPsi E).symm (EuclideanSpace.single j 1))) :
    MPolyfold.evalFamily (MPolyfold.formPullback hf
      (formFamily (I := t4fI E) (M := TorusQ L × S2) Homeomorph.ulift (t4fForm L))) α =
      t4γBump (κ : ℂ) := by
  have hfy : zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT (zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e) = ULift.up (torusPi L e, nodeU_chart.symm (κ : ℂ)) := by
    have hobj : zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e =
        ⟨ULift.up none, (κ, torusP L As δs h0s hmonos (cstPt L As δs h0s hmonos e))⟩ := rfl
    rw [hobj, zEvF_mk]
    exact congrArg (fun v => ULift.up (torusPi L v, nodeU_chart.symm (κ : ℂ)))
      (etaEv_cstSc0 L As δs h0s hmonos e)
  rw [t4zl_evalFamily_pullback Homeomorph.ulift hf (t4fForm L) (Nat.succ_pos _) hαb
    (w := fun j => (((t4zlPsi E).symm (EuclideanSpace.single j 1)).1,
      zD2 (κ : ℂ) ((t4zlPsi E).symm (EuclideanSpace.single j 1)).2))
    (fun j y' hy' => z_tangentChartMap_ev L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hf κ e he hys (hαb j) (hαv j) y' hy')]
  rw [hfy]
  change (t4fForm L (torusPi L e, nodeU_chart.symm (κ : ℂ))) _ = _
  rw [t4fForm_apply]
  change t4fBump (nodeU_chart.symm (κ : ℂ)) *
    (t4fBasis E).det (fun j => t4fA (nodeU_chart.symm (κ : ℂ))
      (((t4zlPsi E).symm (EuclideanSpace.single j 1)).1,
        zD2 (κ : ℂ) ((t4zlPsi E).symm (EuclideanSpace.single j 1)).2)) = _
  have hB : (fun j => t4fA (nodeU_chart.symm (κ : ℂ))
      (((t4zlPsi E).symm (EuclideanSpace.single j 1)).1,
        zD2 (κ : ℂ) ((t4zlPsi E).symm (EuclideanSpace.single j 1)).2)) = t4fBasis E := by
    funext j
    rw [← t4zlPsi_symm_single j]
    exact Prod.ext rfl (ccd_zD2 (κ : ℂ) _)
  rw [hB, Module.Basis.det_self, mul_one, t4fBump_of_mem (nodeU_symm_mem (κ : ℂ)),
    nodeU_right_inv]

/-- **`(ev₁, γ)` is sc-smooth on the objects of the model** (`zs_evGamma_unif`). -/
theorem zEvF_isScSmoothMap :
    (SEPZ).X.PObj.IsScSmoothMap (zsTargetPoly L) (zEvF L hsq hskew As Gs δs h0s hmonos c hL h322 hT) :=
  (MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => zs_evGamma_unif hL h322 _

/-- **The model chart at `(κ₀, [a])` contains `(κ, [ξ_e])`** for every `κ` and `ξ_e` in the ball
around `a` (the chart of `Λ₀ ⊆ ℂ` is global). -/
theorem zObj_mem_source (κ : Λs) (e : E)
    (he : cstPt L As δs h0s hmonos e ∈ tV L As δs h0s hmonos a) :
    zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ e ∈ (zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).φ.source :=
  ⟨(κ, torusP L As δs h0s hmonos (cstPt L As δs h0s hmonos e)),
    ⟨⟨trivial, trivial⟩, ⟨_, he, rfl⟩⟩, rfl⟩

end T4zOrient

end GWMemoir
