import GWMemoir.TorusIntegralSheets
import Polyfold.Chapter15.CanonicalOrientationPullback
import Polyfold.Chapter15.KernelChartChange
import Polyfold.Chapter15.KernelFramesPerturbed

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the model charts along the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Theorem 15.4.1 and Definition 15.4.2 (2021 pp. 701–702).

* `AffOrient.IsAffChart.restrictInter` (generic): a chart in which `f` reads `v ↦ T₀ v`, with
  `C = E₀`, restricted to `dom φ ∩ V`, is again such a chart.
* `AffOrient.subDeriv_eq_of_eqOn_zero` (generic): in such a chart, `(f − s)'` is `T₀` for every
  section `s` which vanishes on the domain of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

namespace AffOrient

open StrongBundle StrongRetr MPolyfold

section Generic

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {c : StrongBundleChart PX P} {T : ScOperator c.φ.model.E c.F}
  {s : c.F 0 → X → Y}

/-- **A chart in which `f` is linear, restricted to `dom φ ∩ V`**: `R = id`, `f` reads `v ↦ T₀ v`
and `s_w` reads `v ↦ w` on the smaller domain. -/
theorem IsAffChart.restrictInter (hA : IsAffChart B f c T s) {V : Set X} (hV : IsOpen V) :
    IsAffChart B f (c.restrictInter hV) T s := by
  have hbase : ∀ u, IsStrongBundleMap.base c.R u = u := fun u => by
    change (c.R (u, 0)).1 = u
    rw [hA.R_eq]
  have hO : (c.restrictInter hV).U = c.φ '' (c.φ.source ∩ V) := by
    rw [c.restrictInter_U hV]
    ext u
    simp only [mem_ofPred_eq, hbase]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← hA.O_eq]
    exact c.φ.image_subset_model inter_subset_left h
  refine
    { isChart := hA.isChart.restrictInter hV
      isSection_f := hA.isSection_f
      R_eq := hA.R_eq
      isOpen_U := ?_
      O_eq := hO.symm
      principal_f := fun v hv => hA.principal_f v (c.restrictInter_U_subset hV hv)
      isSection_s := hA.isSection_s
      isScPlus_s := hA.isScPlus_s
      principal_s := fun w v hv => hA.principal_s w v (c.restrictInter_U_subset hV hv) }
  rw [hO, c.φ.image_eq_inter_preimage_symm inter_subset_left]
  have hOo : IsOpen c.φ.model.O := hA.O_eq ▸ hA.isOpen_U
  exact c.φ.continuousOn_invFun.isOpen_inter_preimage hOo (c.φ.isOpen_source.inter hV)

end Generic


section SEP

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {c : StrongBundleChart A.X.PObj A.P}
  {T : ScOperator c.φ.model.E c.F} {s : c.F 0 → A.Obj → A.W}

/-- **`(f − s)'` in a chart where `f` reads `v ↦ T₀ v`** is `T₀` for every section `s` which
vanishes on the domain of the chart. -/
theorem subDeriv_eq_of_eqOn_zero (hA : IsAffChart A.B f c T s) (hf : A.B.IsScSmoothSection f)
    {s' : A.Obj → A.W} (hs' : EqOn (fiberZero A.P) s' c.φ.source) {z : c.φ.model.E 1}
    (hz : z ∈ c.φ.model.E.lvlSet c.U 1) : subDeriv c f s' z = T 0 := by
  rw [subDeriv_congr_sec hA.isChart hf (isScPlusSectionOn_fiberZero isOpen_univ)
    (subset_univ _) hs' hz]
  exact subDeriv_zero_eq hA hz

/-- **The kernel set in a chart where `f` reads `v ↦ T₀ v`** is `ker T₀`, for every section `s`
which vanishes on the domain of the chart. -/
theorem kerSet_eq_kerOp (hA : IsAffChart A.B f c T s) (hf : A.B.IsScSmoothSection f)
    {s' : A.Obj → A.W} (hs' : EqOn (fiberZero A.P) s' c.φ.source) {z : c.φ.model.E 1}
    (hz : z ∈ c.φ.model.E.lvlSet c.U 1) : kerSet c f s' z = (kerOp T : Set (c.φ.model.E 0)) := by
  have hdom := c.relOpen.isScDomain
  have hr : r c.R = id := funext hA.r_eq
  have hDr : scDeriv c.U (r c.R) z = ContinuousLinearMap.id ℝ (c.φ.model.E 0) := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (isScSmooth_id hdom 1).isSc1 hz (hasFDerivAt_id _)
  ext v
  simp only [kerSet, mem_ofPred_eq, subDeriv_eq_of_eqOn_zero hA hf hs' hz, hDr, SetLike.mem_coe,
    LinearMap.mem_ker]
  exact ⟨fun h => h.2, fun h => ⟨⟨v, rfl⟩, h⟩⟩

end SEP

end AffOrient

/-! ### The model charts at the constant maps -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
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

namespace TorusModelOrient

open StrongBundle StrongRetr AffOrient MPolyfold

/-- The point `ξ_v` of `E₀`, `v ∈ E`, as a point of the M-polyfold `E₀`. -/
abbrev cstPt (v : E) : TorusE A δ h0 hmono := ULift.up ⟨cstSc0 (A := A) δ h0 hmono v, trivial⟩

theorem torusCstObj_eq_mk (v : E) :
    cstT v = (⟨PUnit.unit, torusP L A δ h0 hmono (cstPt L A δ h0 hmono v)⟩ : (SEPT).Obj) := rfl

/-- **The lift of `[ξ_e₀]` is a constant section**: `lift [ξ_e₀] = ξ_{e₀ + l₀}`, `l₀ ∈ Λ`. -/
theorem exists_lift_cst (e₀ : E) : ∃ l₀ ∈ L.Λ,
    ((lift L hsq hskew A δ h0 hmono d (cstT e₀)).down.1 : (E₀) 0) =
      cstSc0 (A := A) δ h0 hmono (e₀ + l₀) := by
  have h := torusP_lift L hsq hskew A δ h0 hmono d (cstT e₀)
  have h' : torusP L A δ h0 hmono (cstPt L A δ h0 hmono e₀) =
      torusP L A δ h0 hmono (lift L hsq hskew A δ h0 hmono d (cstT e₀)) := h.symm
  obtain ⟨l, hl, hle⟩ := (torusP_eq_iff L A δ h0 hmono _ _).1 h'
  refine ⟨l, hl, ?_⟩
  change cstSc0 (A := A) δ h0 hmono l = -cstSc0 (A := A) δ h0 hmono e₀ + _ at hle
  rw [map_add, hle]
  abel

/-- **A model chart reads the constant maps of a ball**: if `ξ_v` lies in the ball around `a`,
then `[ξ_v]` lies in the domain of the model chart at `a`, which sends it to `ξ_v`. -/
theorem mem_mChart_cst {a : TorusE A δ h0 hmono} {v : E}
    (hv : cstPt L A δ h0 hmono v ∈ tV L A δ h0 hmono a) :
    cstT v ∈ (mChart L hsq hskew A δ h0 hmono d PUnit.unit a).φ.source ∧
      (mChart L hsq hskew A δ h0 hmono d PUnit.unit a).φ (cstT v) =
        cstSc0 (A := A) δ h0 hmono v :=
  ⟨⟨_, ⟨cstPt L A δ h0 hmono v, hv, rfl⟩, rfl⟩,
    mChart_apply L hsq hskew A δ h0 hmono d PUnit.unit a _ hv⟩

/-- **A radius for the constant maps in the model chart at `[ξ_e₀]`**: for `e ∈ B(e₀, r)`,
`ξ_{e + l₀}` lies in the ball of the chart at the lift `ξ_{e₀ + l₀}`. -/
theorem exists_radius_cst (e₀ l₀ : E) (a : TorusE A δ h0 hmono)
    (ha : (a.down.1 : (E₀) 0) = cstSc0 (A := A) δ h0 hmono (e₀ + l₀)) :
    ∃ r > 0, r ≤ 1 / 2 ∧ ∀ e ∈ Metric.ball e₀ r,
      cstPt L A δ h0 hmono (e + l₀) ∈ tV L A δ h0 hmono a := by
  set C : E →L[ℝ] (E₀) 0 :=
    LinearMap.toContinuousLinearMap (cstSc0 (A := A) δ h0 hmono) with hC
  have hR := tR_pos L (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
  refine ⟨min (1 / 2) (tR L A δ h0 hmono / 2 / (‖C‖ + 1)), lt_min (by norm_num)
    (div_pos (half_pos hR) (by positivity)), min_le_left _ _, fun e he => ?_⟩
  change dist (cstSc0 (A := A) δ h0 hmono (e + l₀)) a.down.1 < tR L A δ h0 hmono / 2
  rw [ha, dist_eq_norm, ← map_sub, add_sub_add_right_eq_sub]
  have h1 : ‖e - e₀‖ < tR L A δ h0 hmono / 2 / (‖C‖ + 1) :=
    (mem_ball_iff_norm.1 he).trans_le (min_le_right _ _)
  have h2 : ‖C (e - e₀)‖ ≤ ‖C‖ * ‖e - e₀‖ := C.le_opNorm _
  have h3 : (‖C‖ + 1) * ‖e - e₀‖ < tR L A δ h0 hmono / 2 := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at h1
  change ‖C (e - e₀)‖ < _
  nlinarith [norm_nonneg (e - e₀), norm_nonneg C]

/-- **The base transition from a model chart to a restricted model chart is the identity to
first order** (as `baseDeriv_mChart`). -/
theorem baseDeriv_mChart_restrictInter (i : (cT).ι) (a a' b b' : TorusE A δ h0 hmono)
    (hb : b ∈ tV L A δ h0 hmono a) (hb' : b' ∈ tV L A δ h0 hmono a')
    (hbb : torusP L A δ h0 hmono b = torusP L A δ h0 hmono b')
    (hc : (SEPT).B.IsChart (mChart L hsq hskew A δ h0 hmono d i a))
    {V : Set (SEPT).Obj} (hV : IsOpen V)
    (hc' : (SEPT).B.IsChart ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV))
    (hy : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈
      (mChart L hsq hskew A δ h0 hmono d i a).φ.source)
    (hy' : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈
      ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ.source)
    (z : (E₀) 1) (hz : (E₀).toBase 1 z = (mChart L hsq hskew A δ h0 hmono d i a).φ
      ⟨i, torusP L A δ h0 hmono b⟩)
    (z' : (E₀) 1) (hz' : (E₀).toBase 1 z' =
      ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ
      ⟨i, torusP L A δ h0 hmono b⟩) (v : (E₀) 0) :
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz).baseDeriv
      (chartPt ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV) hc' hy' z' hz') v =
        v := by
  have hlΛ : -b.down.1 + b'.down.1 ∈ torusLat L A δ h0 hmono :=
    (torusP_eq_iff L A δ h0 hmono b b').1 hbb
  have hφ := mChart_apply L hsq hskew A δ h0 hmono d i a b hb
  have hopen : IsOpen {u : (E₀) 0 |
      u + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)} :=
    Metric.isOpen_ball.preimage (continuous_id.add continuous_const)
  have hmem : (b.down.1 : (E₀) 0) ∈ {u : (E₀) 0 |
      u + (-b.down.1 + b'.down.1) ∈ Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)} := by
    change (b.down.1 : (E₀) 0) + (-b.down.1 + b'.down.1) ∈
      Metric.ball a'.down.1 (tR L A δ h0 hmono / 2)
    rw [add_neg_cancel_left]; exact hb'
  have hev : (fun u : (E₀) 0 => u + (-b.down.1 + b'.down.1)) =ᶠ[𝓝 (b.down.1 : (E₀) 0)]
      ((mChart L hsq hskew A δ h0 hmono d i a).φ.transition
        ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ ∘
        (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz).baseRet
          (chartPt ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV) hc' hy' z' hz'))
      := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change _ = (mChart L hsq hskew A δ h0 hmono d i a').φ
      ⟨i, (tChart L A δ h0 hmono a 0 hz0).symm u⟩
    refine Eq.trans ?_ (mChart_apply_mk L hsq hskew A δ h0 hmono d i a' _).symm
    rw [tChart_symm]
    have hq : (ULift.up (QuotientAddGroup.mk (u + 0)) : ULift.{1} (TorusX L A δ h0 hmono)) =
        torusP L A δ h0 hmono (ULift.up ⟨u + (-b.down.1 + b'.down.1), trivial⟩) := by
      refine (torusP_eq_iff L A δ h0 hmono (ULift.up ⟨u + 0, trivial⟩) _).2 ?_
      change -(u + 0) + (u + (-b.down.1 + b'.down.1)) ∈ _
      rw [add_zero, neg_add_cancel_left]; exact hlΛ
    have hu' : (ULift.up ⟨u + (-b.down.1 + b'.down.1), trivial⟩ : TorusE A δ h0 hmono) ∈
        tV L A δ h0 hmono a' := hu
    rw [hq]
    exact (tChart_apply_of_mem L A δ h0 hmono a' _ hu').symm
  refine DFunLike.congr_fun (ChartPoint.baseDeriv_eq_of_hasFDerivAt
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a) hc hy z hz)
    (chartPt ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV) hc' hy' z' hz')
    (D := ContinuousLinearMap.id ℝ ((E₀) 0)) ?_) v
  change HasFDerivAt _ _ ((mChart L hsq hskew A δ h0 hmono d i a).φ ⟨i, torusP L A δ h0 hmono b⟩)
  rw [hφ]
  exact ((hasFDerivAt_id (b.down.1 : (E₀) 0)).add_const _).congr_of_eventuallyEq hev.symm

/-- **The transfer from a model chart to a restricted model chart carries `orθ θ` to `orθ θ`**
(as `transfer_orθ`). -/
theorem transfer_orθ_restrictInter (θ : Module.Ray ℝ (maxPow (KT))) (i : (cT).ι) (a a' : TorusE A δ h0 hmono)
    {V : Set (SEPT).Obj} (hV : IsOpen V)
    {y : (SEPT).Obj} (hy : y ∈ (mChart L hsq hskew A δ h0 hmono d i a).φ.source)
    (hy' : y ∈ ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ.source)
    (hs : y ∈ (SEPT).X.PObj.smoothSet)
    (z : (E₀) 1) (hz : (E₀).toBase 1 z = (mChart L hsq hskew A δ h0 hmono d i a).φ y)
    (z' : (E₀) 1) (hz' : (E₀).toBase 1 z' = ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ y) :
    (chartPt (mChart L hsq hskew A δ h0 hmono d i a)
        (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hy z hz).orTransfer
      (chartPt ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV)
        ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').restrictInter hV).isChart hy' z' hz')
        (hfT).toIsScFredholmSection hs
      ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).orθ (hfT).toIsScFredholmSection (hTs)
        θ hy z hz hs) =
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').restrictInter hV).orθ
      (hfT).toIsScFredholmSection (hTs) θ hy' z' hz' hs := by
  obtain ⟨b, hb, rfl⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hy
  obtain ⟨b', hb', hbb⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hy'.1
  have hbb' : torusP L A δ h0 hmono b = torusP L A δ h0 hmono b' :=
    eq_of_heq (Sigma.mk.inj_iff.1 hbb).2
  have hD : crSc J' G δ h0 hmono 0 ((mChart L hsq hskew A δ h0 hmono d i a).φ
      ⟨i, torusP L A δ h0 hmono b⟩) = crSc J' G δ h0 hmono 0
        (((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ
          ⟨i, torusP L A δ h0 hmono b⟩) := by
    have h' : ((mChart L hsq hskew A δ h0 hmono d i a').restrictInter hV).φ
        ⟨i, torusP L A δ h0 hmono b'⟩ = (b'.down.1 : (E₀) 0) :=
      mChart_apply L hsq hskew A δ h0 hmono d i a' b' hb'
    rw [mChart_apply L hsq hskew A δ h0 hmono d i a b hb, hbb', h']
    exact congrArg (torusCR L J' G δ h0 hmono) hbb'
  have key := (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).orTransfer_orθ
    (hfT).toIsScFredholmSection
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').restrictInter hV) (hTs) (hTs) θ hy hy'
    hs z hz z' hz'
    (congrArg (fun w => cstS L hsq hskew A δ h0 hmono d (-w)) hD) (LinearEquiv.refl ℝ (KT))
    (fun v => (baseDeriv_mChart_restrictInter L hsq hskew A δ h0 hmono d i a a' b b' hb hb' hbb'
      (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).isChart hV
      ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').restrictInter hV).isChart hy hy' z hz z'
      hz' v.1).symm)
  have hθ : Module.Ray.map (maxPowEquiv (LinearEquiv.refl ℝ (KT))) θ = θ := by
    rw [maxPowEquiv_refl, Module.Ray.map_refl]; rfl
  refine key.trans ?_
  exact congrArg (fun θ' =>
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a').restrictInter hV).orθ
    (hfT).toIsScFredholmSection (hTs) θ' hy' z' hz' hs) hθ



/-- **`o_θ` reads `orθ θ` in every restricted model chart** (as `toChartOr_torusOr`). -/
theorem toChartOr_torusOr_restrictInter (θ : Module.Ray ℝ (maxPow (KT))) (i : (cT).ι)
    (a : TorusE A δ h0 hmono) {V : Set (SEPT).Obj} (hV : IsOpen V) (y : (SEPT).Obj)
    (hyc : y ∈ ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).φ.source) (hs : y ∈ (SEPT).X.PObj.smoothSet) :
    toChartOr (hfT).toIsScFredholmSection hs ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV) ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).restrictInter hV).isChart hyc
        (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ y hs) =
      ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).restrictInter hV).orθ (hfT).toIsScFredholmSection (hTs) θ hyc (exists_lift_of_smooth _ hyc hs).choose
        (exists_lift_of_smooth _ hyc hs).choose_spec hs := by
  obtain ⟨b, hb, rfl⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hyc.1
  have hy₁ := mem_lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩
  refine (toChartOr_eq_orTransfer (hfT).toIsScFredholmSection hs _
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i
      (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩)).isChart
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).restrictInter hV).isChart hy₁ hyc).trans ?_
  rw [toChartOr_torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ θ i
    (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩) _ hy₁ hs]
  exact transfer_orθ_restrictInter L hsq hskew A G δ h0 hmono d k' δ' hδ θ i
    (lift L hsq hskew A δ h0 hmono d ⟨i, torusP L A δ h0 hmono b⟩) a hV hy₁ hyc hs _ _ _ _

include G k' δ' in
/-- **The chart vectors in a restricted model chart are those in the model chart at any lift**:
the base transition is the identity to first order. -/
theorem chartVec_restrictInter (i : (cT).ι) (a b : TorusE A δ h0 hmono) {V : Set (SEPT).Obj}
    (hV : IsOpen V) (hyc : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈ ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).φ.source)
    {α : (SEPT).X.PObj.TangentSpace}
    (hα : (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj α) = ⟨i, torusP L A δ h0 hmono b⟩) :
    chartVec ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).isChart α = chartVec (mChart L hsq hskew A δ h0 hmono d i b).isChart α := by
  have hy₁ : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈
      (mChart L hsq hskew A δ h0 hmono d i b).φ.source :=
    ⟨_, ⟨b, mem_tV_self L b, rfl⟩, rfl⟩
  have hy1 : (⟨i, torusP L A δ h0 hmono b⟩ : (SEPT).Obj) ∈ (SEPT).X.PObj.levelSet 1 :=
    hα ▸ ((SEPT).X.PObj.tangentProj α).2
  obtain ⟨b', hb', hbb⟩ := exists_of_mem_source L hsq hskew A δ h0 hmono d hyc.1
  have hbb' : torusP L A δ h0 hmono b = torusP L A δ h0 hmono b' :=
    eq_of_heq (Sigma.mk.inj_iff.1 hbb).2
  set p := chartPt (mChart L hsq hskew A δ h0 hmono d i b)
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i b).isChart hy₁
    (levelLift (mChart L hsq hskew A δ h0 hmono d i b).φ 1 ⟨i, torusP L A δ h0 hmono b⟩)
    ((SEPT).X.PObj.toBase_levelLift (mChart L hsq hskew A δ h0 hmono d i b).isChart hy₁ hy1)
    with hp
  set p' := chartPt ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV) ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).restrictInter hV).isChart hyc (levelLift ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).φ 1 ⟨i, torusP L A δ h0 hmono b⟩)
    ((SEPT).X.PObj.toBase_levelLift ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).isChart hyc hy1) with hp'
  have h := chartVec_eq_scDeriv_transition p.c.isChart p'.c.isChart (p.baseRet_retract p')
    p.mem_source p'.mem_source hα
  have h2 := baseDeriv_mChart_restrictInter L hsq hskew A δ h0 hmono d i b a b b'
    (mem_tV_self L b) hb' hbb' (isAffChart L hsq hskew A G δ h0 hmono d k' δ' i b).isChart hV
    ((isAffChart L hsq hskew A G δ h0 hmono d k' δ' i a).restrictInter hV).isChart hy₁ hyc _
    ((SEPT).X.PObj.toBase_levelLift (mChart L hsq hskew A δ h0 hmono d i b).isChart hy₁ hy1) _
    ((SEPT).X.PObj.toBase_levelLift ((mChart L hsq hskew A δ h0 hmono d i a).restrictInter hV).isChart hyc hy1)
    (chartVec (mChart L hsq hskew A δ h0 hmono d i b).isChart α)
  exact h.trans h2

end TorusModelOrient

end GWMemoir
