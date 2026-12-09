import GWMemoir.Torus4ZO6
import GWMemoir.Torus4ZL1
import GWMemoir.TorusSheetGraph

/-!
# A graph chart along the constant maps of the smooth chart of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, the graph charts of the sheets of §9.5
(pp. 435–439) and Theorem 15.4.1 (p. 702), on the summand `O = Λ₀ × E₀ / Λ'` of the smooth chart
in the model `X_Ψ = Σ_i O_i` with the model charts `T4zOrient.zmChart κ a`
(`GWMemoir.Torus4ZO3`).

* `t4zl_theta_indicator` (generic): `Λ₀ ∘ f` is the indicator function of the zeros of `f`.
* `T4zOrient.zObj κ e`: the object `(κ, [ξ_e])`; `z_eq_of_π_eq`, `z_card_isotropy`: on the
  smooth summand `π` is injective and the isotropy groups are trivial.
* `zL`, `zP`: the maps `(v, c) ↦ (c, ξ_v)` and `(c, ξ) ↦ (ξ(z₁), c)`;
  `kerOp_eq_range_zL`: `ker (c, ξ) ↦ Dξ` is `ℂ × {ξ_v}`.
* `z_chartVec_tangent`: in a model chart restricted to `O`, the chart vectors of the tangent
  space of a sheet of a structure described by kernels for `Λ₀` are `ℂ × {ξ_v}`.
* **`zGraphChart`**: a graph chart of `Z ∩ U` with coordinates `ψ(e, κ)`, parametrization
  `u ↦ (κ, [ξ_e])`, `(e, κ) = ψ⁻¹ u`, and constant derivative `(v, c) ↦ (c, ξ_v)`.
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

section Generic

universe u

variable {A : SEP.{u}}

open scoped Classical in
/-- **`Θ = Λ₀ ∘ f` is the indicator function of the zeros of `f`.** -/
theorem t4zl_theta_indicator {f : A.Obj → A.W} (hf : IsSection A.P f) :
    (fun z => (zeroMultisection A (f z) : ℚ)) = {x | f x = fiberZero A.P x}.indicator 1 := by
  funext z
  by_cases h : z ∈ {x | f x = fiberZero A.P x}
  · rw [indicator_of_mem h]
    have h1 : zeroMultisection A (f z) = 1 := by
      unfold zeroMultisection
      rw [if_pos (by rw [hf z]; exact h)]
    rw [h1]; rfl
  · rw [indicator_of_notMem h]
    have h1 : zeroMultisection A (f z) = 0 := by
      unfold zeroMultisection
      rw [if_neg (by rw [hf z]; exact h)]
    rw [h1]; rfl

end Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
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

/-! ### The constant maps of the smooth chart -/

/-- **The object `(κ, [ξ_e])`** of the smooth chart: the constant map `π e` on `S(κ)`. -/
def zObj (κ : Λs) (e : E) : (SEPZ).Obj :=
  ⟨ULift.up none, (κ, ULift.up (QuotientAddGroup.mk (cstSc0 (A := As) δs h0s hmonos e)))⟩

/-- **`π` is injective on the summand of the smooth chart** (`t4zo_mor_eq_unit`). -/
theorem z_eq_of_π_eq {y y' : (SEPZ).Obj}
    (hy : y ∈ t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT)
    (hy' : y' ∈ t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT)
    (h : (SEPZ).X.π y = (SEPZ).X.π y') : y = y' := by
  obtain ⟨φ, hs, ht⟩ := ((SEPZ).X.π_eq_π_iff).1 h
  have hφ := t4zo_mor_eq_unit L hsq hskew As Gs δs h0s hmonos c hL h322 hT φ
    (by rw [hs, ht]; exact hy.trans hy'.symm)
  have h2 : (SEPZ).X.tgt φ = (SEPZ).X.src φ := by
    conv_lhs => rw [hφ]
    exact (SEPZ).X.tgt_unit _
  exact hs.symm.trans (h2.symm.trans ht)

/-- **The isotropy groups of the model are trivial** (`t4zo_mor_eq_unit`). -/
theorem z_card_isotropy (y : (SEPZ).Obj) : Nat.card ((SEPZ).X.Isotropy y) = 1 := by
  have : Subsingleton ((SEPZ).X.Isotropy y) := ⟨fun g h => GroupoidStr.Isotropy.ext (by
    have hg := t4zo_mor_eq_unit L hsq hskew As Gs δs h0s hmonos c hL h322 hT g.val
      (by rw [g.src_val, g.tgt_val])
    have hh := t4zo_mor_eq_unit L hsq hskew As Gs δs h0s hmonos c hL h322 hT h.val
      (by rw [h.src_val, h.tgt_val])
    rw [hg, hh, g.src_val, h.src_val])⟩
  have : Nonempty ((SEPZ).X.Isotropy y) := ⟨1⟩
  exact Nat.card_unique

/-! ### The kernel of `(c, ξ) ↦ Dξ` -/

/-- The map `(v, c) ↦ (c, ξ_v)`, `E × ℂ → ℂ × E₀`. -/
def zL : E × ℂ →L[ℝ] ((ScBanach.const ℂ).prod (E₀)) 0 :=
  (ContinuousLinearMap.snd ℝ E ℂ).prod
    ((LinearMap.toContinuousLinearMap (cstSc0 (A := As) δs h0s hmonos)).comp
      (ContinuousLinearMap.fst ℝ E ℂ))

/-- The map `(c, ξ) ↦ (ξ(z₁), c)`, `ℂ × E₀ → E × ℂ`. -/
def zP : ((ScBanach.const ℂ).prod (E₀)) 0 →L[ℝ] E × ℂ :=
  ((etaEv As δs h0s hmonos (sphere3.marked 0)).comp
    (ContinuousLinearMap.snd ℝ ℂ ((E₀) 0))).prod (ContinuousLinearMap.fst ℝ ℂ ((E₀) 0))

theorem zL_apply (p : E × ℂ) :
    zL L As δs h0s hmonos p = (p.2, cstSc0 (A := As) δs h0s hmonos p.1) := rfl

theorem zP_zL (p : E × ℂ) : zP L As δs h0s hmonos (zL L As δs h0s hmonos p) = p :=
  Prod.ext (etaEv_cstSc0 L As δs h0s hmonos p.1) rfl

/-- **`ker ((c, ξ) ↦ Dξ) = ℂ × {ξ_v}`.** -/
theorem kerOp_eq_range_zL :
    (kerOp (T₀) : Set (((ScBanach.const ℂ).prod (E₀)) 0)) = range (zL L As δs h0s hmonos) := by
  ext v
  constructor
  · intro hv
    have h2 : v.2 ∈ (kerOp (crSc JT Gs δs h0s hmonos) : Set ((E₀) 0)) := hv
    rw [kerOp_eq_range_cstSc0] at h2
    obtain ⟨e, he⟩ := h2
    exact ⟨(e, v.1), Prod.ext rfl he⟩
  · rintro ⟨p, rfl⟩
    exact crSc_cstSc0 JT Gs δs h0s hmonos p.1

include hδs in
/-- **`T_yMᵢ = ℂ × {ξ_v}`** (2021 pp. 701–702): in a model chart restricted to `O`, the chart
vectors of the tangent space of a sheet of a structure described by kernels for `Λ₀`. -/
theorem z_chartVec_tangent {x : (SEPZ).Obj}
    (K : KernelBranching (SEPZ) (FZ) (zeroMultisection (SEPZ)) x) {i : K.ι} {y : (SEPZ).Obj}
    (hy : y ∈ K.M i) (κ : Λs) (a : TorusE As δs h0s hmonos)
    (hyc : y ∈ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter
      K.isOpen_O).φ.source) :
    chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter
        K.isOpen_O).isChart '' (SEPZ).X.PObj.submanifoldTangent (K.M i) y =
      range (zL L As δs h0s hmonos) := by
  have hA' := (zIsAffChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' κ a).restrictInter
    K.isOpen_O
  have hf : (SEPZ).B.IsScFredholmSection (FZ) := (hfZ).toIsScFredholmSection
  have hsub : ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter
      K.isOpen_O).φ.source ⊆ K.O := fun _ h => h.2
  have hs0 : EqOn (fiberZero (SEPZ).P) (K.s i)
      ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ a).restrictInter
        K.isOpen_O).φ.source :=
    fun z hz => (kernelBranching_sAll_eq_fiberZero K _ (hsub hz)).symm
  rw [K.tangent_eq i y hy _ hA'.isChart hsub hyc _
    (chartPtOf _ hA'.isChart hyc (K.smooth i y hy)).toBase_z]
  exact (kerSet_eq_kerOp hA' hf.isScSmooth hs0
    (chartPtOf _ hA'.isChart hyc (K.smooth i y hy)).mem_U).trans
      (kerOp_eq_range_zL L hsq As Gs δs h0s hmonos)

/-! ### The graph chart -/

/-- The parametrization `(e, κ) ↦ (κ, [ξ_e])` of the constant maps of the smooth chart (with
`κ` read through `t4ziR`). -/
def zObjR (p : E × ℂ) : (SEPZ).Obj :=
  zObj L hsq hskew As Gs δs h0s hmonos c hL h322 hT (t4ziR p.2) p.1

section Graph

variable {n : ℕ} (ψ : (E × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (κ₀ : Λs)
  (a : TorusE As δs h0s hmonos) {V : Set (t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT).Obj} (hV : IsOpen V) {p₀ : E × ℂ} {r : ℝ}
  (hr : ∀ p ∈ Metric.ball p₀ r,
    p.2 ∈ Λs ∧ cstPt L As δs h0s hmonos p.1 ∈ tV L As δs h0s hmonos a)
  {Z U : Set (t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT).Obj} (hU : IsOpen U)
  (hUs : U ⊆ ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter
    hV).φ.source)
  (hc : ContinuousOn (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT) (Metric.ball p₀ r))
  (hZ : ∀ p ∈ Metric.ball p₀ r, zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ U →
    zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p ∈ Z)
  (hUb : ∀ y ∈ Z ∩ U, ∃ p ∈ Metric.ball p₀ r,
    zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p = y)
  (hTan : ∀ y ∈ Z ∩ U,
    chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter
        hV).isChart '' (t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT).X.PObj.submanifoldTangent (Z ∩ U) y =
      range (zL L As δs h0s hmonos))

include hr in
/-- The restricted model chart reads `(κ, [ξ_e])`, `(e, κ) ∈ B(p₀, r)`, as `(κ, ξ_e)`. -/
theorem phi_zObjR {p : E × ℂ} (hp : p ∈ Metric.ball p₀ r) :
    ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
        (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) = zL L As δs h0s hmonos p := by
  obtain ⟨hκ, hb⟩ := hr p hp
  have h1 : zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p =
      ⟨ULift.up none, ((⟨p.2, hκ⟩ : Λs),
        torusP L As δs h0s hmonos (cstPt L As δs h0s hmonos p.1))⟩ := by
    unfold zObjR zObj
    rw [t4ziR_of_mem hκ]
    rfl
  rw [h1]
  exact zmChart_apply L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a ⟨p.2, hκ⟩ _ hb

include hr hZ hUb in
/-- The coordinate image of `Z ∩ U`. -/
theorem z_image_coord :
    (fun y => (ψ.toContinuousLinearMap.comp (zP L As δs h0s hmonos))
      (((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ y)) ''
        (Z ∩ U) =
      ψ '' (Metric.ball p₀ r ∩ zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT ⁻¹' U) := by
  have key : ∀ p ∈ Metric.ball p₀ r, (ψ.toContinuousLinearMap.comp (zP L As δs h0s hmonos))
      (((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
        (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p)) = ψ p := fun p hp => by
    rw [phi_zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hr hp]
    exact congrArg ψ (zP_zL L As δs h0s hmonos p)
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hUb y hy
    exact ⟨p, ⟨hp, hy.2⟩, (key p hp).symm⟩
  · rintro ⟨p, ⟨hp, hpU⟩, rfl⟩
    exact ⟨_, ⟨hZ p hp hpU, hpU⟩, key p hp⟩

/-- **A graph chart of the constant maps of the smooth chart** (2021 §9.5, pp. 435–439): on
`Z ∩ U`, for `U` inside the model chart at `(κ₀, ξ)` restricted to `V`, whose points of `Z` are
the `(κ, [ξ_e])`, `(e, κ) ∈ B(p₀, r)`, and whose tangent spaces read `ℂ × {ξ_v}` in the chart:
`p = ψ ∘ ((c, ξ) ↦ (ξ(z₁), c))`, `q(u) = (κ, [ξ_e])` for `(e, κ) = ψ⁻¹ u`, and
`L y = ((v, c) ↦ (c, ξ_v)) ∘ ψ⁻¹`. -/
def zGraphChart : (SEPZ).X.PObj.GraphChart n (Z ∩ U) where
  φ := ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
  isChart := ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).isChart
  subset_source := fun _ hy => hUs hy.2
  p := ψ.toContinuousLinearMap.comp (zP L As δs h0s hmonos)
  q u := zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (ψ.symm u)
  q_coord := by
    rintro y hy
    obtain ⟨p, hp, rfl⟩ := hUb y hy
    rw [phi_zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hr hp]
    change zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT
      (ψ.symm (ψ (zP L As δs h0s hmonos (zL L As δs h0s hmonos p)))) = _
    rw [zP_zL, ContinuousLinearEquiv.symm_apply_apply]
  L _ := (zL L As δs h0s hmonos).comp ψ.symm.toContinuousLinearMap
  measurableSet_dom := by
    exact (congrArg MeasurableSet
      (z_image_coord L hsq hskew As Gs δs h0s hmonos c hL h322 hT ψ κ₀ a hV hr hZ hUb)).mpr
      (ψ.toHomeomorph.isOpenMap _
        (hc.isOpen_inter_preimage Metric.isOpen_ball hU)).measurableSet
  p_L := fun _ _ v => by
    change ψ (zP L As δs h0s hmonos (zL L As δs h0s hmonos (ψ.symm v))) = v
    rw [zP_zL, ContinuousLinearEquiv.apply_symm_apply]
  range_L := fun y hy => by
    change range (fun v => zL L As δs h0s hmonos (ψ.symm v)) =
      chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter
        hV).isChart '' (SEPZ).X.PObj.submanifoldTangent (Z ∩ U) y
    rw [hTan y hy]
    exact ψ.symm.surjective.range_comp _
  hasFDerivWithinAt := fun y hy => by
    have key : ∀ p ∈ Metric.ball p₀ r,
        ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
          (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (ψ.symm
            ((ψ.toContinuousLinearMap.comp (zP L As δs h0s hmonos))
              (((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
                (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p))))) =
        ((zL L As δs h0s hmonos).comp ψ.symm.toContinuousLinearMap)
          ((ψ.toContinuousLinearMap.comp (zP L As δs h0s hmonos))
            (((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
              (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p))) := by
      intro p hp
      rw [phi_zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hr hp]
      change ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
          (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT (ψ.symm (ψ (zP L As δs h0s hmonos
            (zL L As δs h0s hmonos p))))) =
        zL L As δs h0s hmonos (ψ.symm (ψ (zP L As δs h0s hmonos (zL L As δs h0s hmonos p))))
      rw [zP_zL, ContinuousLinearEquiv.symm_apply_apply]
      exact phi_zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hr hp
    refine ((zL L As δs h0s hmonos).comp
      ψ.symm.toContinuousLinearMap).hasFDerivAt.hasFDerivWithinAt.congr (fun u hu => ?_) ?_
    · obtain ⟨_, hy', rfl⟩ := hu
      obtain ⟨p, hp, rfl⟩ := hUb _ hy'
      exact key p hp
    · obtain ⟨p, hp, rfl⟩ := hUb _ hy
      exact key p hp
  continuousOn_L := continuousOn_const

local notation "cG" => zGraphChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT ψ κ₀ a hV hr hU
  hUs hc hZ hUb hTan

/-- The coordinate of `(κ, [ξ_e])` in the graph chart is `ψ(e, κ)`. -/
theorem zGraphChart_coord {p : E × ℂ} (hp : p ∈ Metric.ball p₀ r) :
    (cG).coord (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p) = ψ p := by
  change ψ (zP L As δs h0s hmonos
    (((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter hV).φ
      (zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT p))) = ψ p
  rw [phi_zObjR L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a hV hr hp, zP_zL]

/-- The chart vectors of the frame of the graph chart are `(c_j, ξ_{v_j})`,
`(v_j, c_j) = ψ⁻¹ e_j`. -/
theorem zGraphChart_chartVec_tvec {y : (SEPZ).Obj} (hy : y ∈ Z ∩ U) (j : Fin n) :
    chartVec ((zmChart L hsq hskew As Gs δs h0s hmonos c hL h322 hT κ₀ a).restrictInter
        hV).isChart ((cG).tvec y j) =
      zL L As δs h0s hmonos (ψ.symm (EuclideanSpace.single j 1)) :=
  (cG).chartVec_tvec hy j

end Graph

end T4zOrient

end GWMemoir
