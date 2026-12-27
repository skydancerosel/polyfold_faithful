import SFT.Hamiltonian.FaceBlock
import SFT.Hamiltonian.IndexParts
import SFT.Hamiltonian.BranchProduct
import SFT.Lift.ChartSigns

/-!
# The splitting at a face in the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.2.1 and 15.3.5.

Let `𝔤` be a germ of variations of a point `x` together with its parts `x_b`. Nothing is assumed about the parts; a part may be a building which is not connected.

* `VarGerm.point`, `VarGerm.pointb`: the chart points of the germ at `x` and at `x_b`.
* `VarGerm.dg`, `VarGerm.dgb`, `VarGerm.res`: the derivatives of `g`, `g_b` and the restriction `n_b(0)`, as operators between the tangent spaces and the fibres in the charts.
* `PartGerm.blockData`: the data of the splitting.
* **`PartGerm.related_blockData`**: operators which are related along the germ, with the unperturbed values `n_y`, are related in the sense of `BlockData`.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}}

/-- **The derivative of a curve of points in a chart is a tangent vector.** -/
theorem exists_fiberCoord_scDeriv {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {c : StrongBundleChart A.X.PObj A.P} {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) {g : V 0 → c.φ.model.E 0}
    (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O) (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x)) (v : V 0) : ∃ α : A.X.PObj.tangentFiber x, fiberCoord c.isChart hx α = scDeriv U g 0 v := by
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hgU : MapsTo g U c.U := fun u hu => mem_U_of_mem_O c.isRetraction (c.r_image ▸ hgO hu)
  have hr : ∀ u ∈ U, r c.R (g u) = g u := fun u hu => StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hgO hu)
  set z := levelLift c.φ 1 (A.X.PObj.levelVal 1 x) with hz
  have hzb : c.φ.model.E.toBase 1 z = c.φ (A.X.PObj.levelVal 1 x) := A.X.PObj.toBase_levelLift c.isChart hx (levelVal_mem x)
  have e0 : levelMap g 1 0 = z := by
    apply c.φ.model.E.toBase_injective 1
    rw [hg.isSc1.isSc0.toBase_levelMap h1U, map_zero, hg0, hzb]
  let R := c.isRetraction.baseRetraction c.relOpen
  have hR : R.retract = c.φ.model.O := c.base_retract
  have e1 : scDeriv U g 0 = (scDeriv c.U (r c.R) z).comp (scDeriv U g 0) := by
    have h2 := scDeriv_comp hUd c.relOpen.isScDomain hg.isSc1 R.isSc1 hgU h1U
    rw [e0] at h2
    refine Eq.trans ?_ h2
    exact scDeriv_congr hUd (IsScSmooth.isSc1 (hg.congr hUd fun u hu => (hr u hu).symm)) (fun u hu => hr u hu) h1U
  have hzR : z ∈ c.φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, hzb, hR]
    exact c.φ.mapsTo_model _ hx
  have hmem : scDeriv U g 0 v ∈ tangentFiberModel c.isChart hx := by
    rw [mem_tangentFiberModel, ← hR, retractTangent_eq]
    exact (R.mem_tangent_iff_mem_range hzR).2 ⟨scDeriv U g 0 v, (congrArg (fun L : V 0 →L[ℝ] c.φ.model.E 0 => L v) e1).symm⟩
  exact ⟨(tangentFiberEquiv c.isChart hx).symm ⟨_, hmem⟩, by rw [fiberCoord_eq_coe, Equiv.apply_symm_apply]⟩

/-- A family of linear maps which is sc-smooth is continuous at `0` in the linear variable. -/
theorem continuous_linear_zero {V F G : ScBanach} {U : Set (V 0)} (h0 : (0 : V 0) ∈ U) {n : V 0 → F 0 →ₗ[ℝ] G 0} (hn : IsScSmooth (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2)) : Continuous (n 0) :=
  continuousOn_univ.1 (hn.isSc1.isSc0.continuousOn_base.comp (f := fun w : F 0 => (((0 : V 0), w) : (V.prod F) 0)) (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨h0, mem_univ _⟩)

/-- The vectors over `x` in a chart point are the vectors of `K_z`. -/
theorem exists_fiberLin_of_mem {x : A.X.PObj.Level 1} (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (k : ↥p.K) : ∃ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, p.c.fiberLin p.mem_source w = (k : p.c.F 0) := by
  have h1 := p.mem_K_of_mem k.2
  rw [p.toBase_z] at h1
  exact p.c.mem_range_fiberLin p.mem_source h1

theorem fiberLin_mem_K {x : A.X.PObj.Level 1} (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : p.c.fiberLin p.mem_source w ∈ p.K := by
  have hK : (p.c.φ.model.E.toBase 1 p.z, p.c.fiberLin p.mem_source w) ∈ p.c.K := by
    rw [p.toBase_z, ← p.c.apply_fiberLin p.mem_source w, ← p.c.image_source]
    exact ⟨_, p.c.fiberLin_src p.mem_source w, rfl⟩
  exact ⟨p.c.fiberLin p.mem_source w, ρ_eq_self_of_mem_K p.c.isRetraction p.mem_U hK⟩

namespace VarGerm

variable {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

/-- The chart point of the germ at `x`. -/
def point : ChartPoint A.B (A.X.PObj.levelVal 1 x) := chartPtOf 𝔤.c 𝔤.isChart 𝔤.mem hx

/-- The chart point of the germ at the part `x_b`. -/
def pointb (b : B) : ChartPoint A.B (A.X.PObj.levelVal 1 (xb b)) := chartPtOf (𝔤.cb b) (𝔤.isChartb b) (𝔤.memb b) (hxb b)

/-- `Dg(0)`, as an operator to the tangent space at `x`. -/
def dg : 𝔤.V 0 →L[ℝ] ↥(𝔤.point hx).T := (scDeriv 𝔤.U 𝔤.g 0).codRestrict (𝔤.point hx).T fun v => by
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
  rw [← hα]
  exact chartVec_mem_T (𝔤.point hx) (congrArg _ α.2)

/-- `Dg_b(0)`, as an operator to the tangent space at `x_b`. -/
def dgb (b : B) : 𝔤.V 0 →L[ℝ] ↥(𝔤.pointb hxb b).T := (scDeriv 𝔤.U (𝔤.gb b) 0).codRestrict (𝔤.pointb hxb b).T fun v => by
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) v
  rw [← hα]
  exact chartVec_mem_T (𝔤.pointb hxb b) (congrArg _ α.2)

/-- The values `n_y(0)` of the vectors over `x`. -/
def val (y : Y) : ↥(𝔤.point hx).K →L[ℝ] (G y) 0 := ContinuousLinearMap.comp ⟨𝔤.nY y 0, continuous_linear_zero 𝔤.zero_mem (𝔤.smooth_nY y)⟩ (𝔤.point hx).K.subtypeL

end VarGerm

namespace PartGerm

variable {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

/-- The restriction `n_b(0)`, as an operator between the fibres. -/
def res (b : B) : ↥(𝔤.point hx).K →L[ℝ] ↥(𝔤.pointb hxb b).K :=
  (ContinuousLinearMap.comp ⟨𝔤.n b 0, continuous_linear_zero 𝔤.zero_mem (𝔤.smooth_n b)⟩ (𝔤.point hx).K.subtypeL).codRestrict (𝔤.pointb hxb b).K fun k => by
    obtain ⟨w, hw⟩ := exists_fiberLin_of_mem (𝔤.point hx) k
    obtain ⟨w', hw'⟩ := 𝔤.n_fib b w
    have h1 : 𝔤.n b 0 k.1 = (𝔤.cb b).fiberLin (𝔤.memb b) w' := by rw [hw', ← hw]; rfl
    exact h1 ▸ fiberLin_mem_K (𝔤.pointb hxb b) w'

/-- The restrictions to the parts and the values together are injective. -/
theorem res_val_injective (k : ↥(𝔤.point hx).K) (h1 : (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) k = 0) (h2 : (ContinuousLinearMap.pi fun y => 𝔤.val hx y) k = 0) : k = 0 := by
  obtain ⟨w, hw⟩ := exists_fiberLin_of_mem (𝔤.point hx) k
  have h3 : w = 0 := by
    refine 𝔤.inj w (fun b => ?_) fun y => ?_
    · exact (congrArg (𝔤.n b 0) hw).trans (congrArg Subtype.val (congrFun h1 b))
    · exact (congrArg (𝔤.nY y 0) hw).trans (congrFun h2 y)
  refine Subtype.ext (hw.symm.trans ?_)
  rw [h3, map_zero]
  rfl

variable {𝔤} in
/-- The variations of the parts are independent, in the charts. -/
theorem Onto.exists_variation (honto : 𝔤.Onto) (τ : ∀ b, ↥(𝔤.pointb hxb b).T) (k : ↥(𝔤.point hx).K) :
    ∃ v, (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) v = τ ∧ (LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) v = (ContinuousLinearMap.pi fun y => 𝔤.val hx y) k := by
  obtain ⟨w, hw⟩ := exists_fiberLin_of_mem (𝔤.point hx) k
  choose β hβ using fun b => exists_chartVec_eq (𝔤.pointb hxb b) rfl (τ b)
  obtain ⟨v, hv, hvY⟩ := honto β w
  exact ⟨v, funext fun b => Subtype.ext ((hv b).trans (hβ b)), funext fun y => (hvY y).trans (congrArg (𝔤.nY y 0) hw)⟩

/-- **The operators which are related along the germ**, with the unperturbed values `n_y`, in the charts. -/
theorem related_chart {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb)
    (hY : ∀ v (α : A.X.PObj.tangentFiber x), fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : Reads (𝔤.point hx) L S) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Reads (𝔤.pointb hxb b) (Lb b) (Sb b)) (v : 𝔤.V 0) :
    (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (S (𝔤.dg hx v)) = ContinuousLinearMap.piMap Sb ((ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) v) ∧
      (ContinuousLinearMap.pi fun y => 𝔤.val hx y) (S (𝔤.dg hx v)) = (LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) v := by
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
  choose β hβ using fun b => exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) v
  have h1 : (S (𝔤.dg hx v)).1 = 𝔤.c.fiberLin 𝔤.mem (L α) := hS α (𝔤.dg hx v) hα.symm
  refine ⟨funext fun b => Subtype.ext ?_, funext fun y => ?_⟩
  · change 𝔤.n b 0 (S (𝔤.dg hx v)).1 = (Sb b (𝔤.dgb hxb b v)).1
    rw [h1, hrel v α hα b (β b) (hβ b)]
    exact (hSb b (β b) (𝔤.dgb hxb b v) (hβ b).symm).symm
  · change 𝔤.nY y 0 (S (𝔤.dg hx v)).1 = 𝔤.dY f y v
    rw [h1]
    exact hY v α hα y

/-- **The data of the splitting at a face.** The derivatives `Dg(0)v` are the hyperplane `ρ = 0`, and `Dg(0)v = 0` gives `Dg_b(0)v = 0`; the variations of the parts are independent. -/
def blockData [Fintype B] (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) :
    SFT.BlockData (𝔤.V 0) ↥(𝔤.point hx).T ↥(𝔤.point hx).K (∀ b, ↥(𝔤.pointb hxb b).T) (∀ b, ↥(𝔤.pointb hxb b).K) (∀ y, (G y) 0) where
  D := 𝔤.dg hx
  Dp := ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b
  Y := LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)
  np := ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b
  nz := ContinuousLinearMap.pi fun y => 𝔤.val hx y
  ρ := ρ
  range_D := hρ
  Dp_zero := fun v hv => funext fun b => h0 v hv b
  inj := 𝔤.res_val_injective hx hxb
  onto := honto.exists_variation hx hxb

/-- **The operators which are related along the germ** are related in the splitting. -/
theorem related_blockData [Fintype B] (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb)
    (hY : ∀ v (α : A.X.PObj.tangentFiber x), fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : Reads (𝔤.point hx) L S) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Reads (𝔤.pointb hxb b) (Lb b) (Sb b)) :
    (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) := 𝔤.related_chart hx hxb hrel hY hS hSb

end PartGerm

end SBLocalization

end Polyfold
