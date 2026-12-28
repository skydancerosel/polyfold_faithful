import SFT.Invariance.GermCross
import SFT.Lift.OperatorSign
import SFT.Hamiltonian.FaceBlockChart
import SFT.Orientation.CrossChange
import SFT.Invariance.UnionPathStart

/-!
# Related operators for two germs with isomorphic parts

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3, Theorem 7.1.13, p. 683 and §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.

* **`exists_reads_conjOp`**: the operator `φ_*L = μ(φ, ·) ∘ L ∘ (Tφ)⁻¹` read in a chart at the target of `φ`: it is `S'` with `S' ∘ Tφ = μ(φ, ·) ∘ S`, where `S` is `L` read in a chart at the source.
* `PartGerm.res_of_related`: related operators, read in the charts of the germ.
* **`PartGerm.exists_related_cross`**: `𝔤` and `𝔤'` are germs of variations of the same object, whose parts are isomorphic along the germs. If `L` and `L'_b` are related along `𝔤'`, then `L` and `(σ_b)_* L'_b` are related along `𝔤`, for morphisms `σ_b` of the parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.SBLocalization Polyfold.MPolyfold

noncomputable section

universe u

namespace Polyfold.SBLocalization

open SFT SFT.Orientation

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The operator `φ_*L` read in a chart at the target.** -/
theorem exists_reads_conjOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {x x' : A.X.PObj.Level 1}
    (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hx' : A.X.PObj.levelVal 1 x' = A.X.tgt φ) (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (p' : ChartPoint A.B (A.X.PObj.levelVal 1 x'))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : Polyfold.SBLocalization.Reads p L S) :
    ∃ S' ∈ p'.linSet f, Polyfold.SBLocalization.Reads p' (conjOp φ hφ hx hx' L) S' ∧ ∀ v, S' (crossT A.E φ hx.symm hx'.symm hs hs' p p' v) = crossK A.E φ hx.symm hx'.symm hs hs' p p' (S v) := by
  obtain ⟨a, ha⟩ : ∃ a : ChartPoint A.B (A.X.PObj.levelVal 1 x), a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet :=
    ⟨restrPt A.B (A.X.PObj.levelVal 1 x) (EpStrongBundle.isOpen_srcSet φ) (EpStrongBundle.mem_srcSet hx.symm) hs, restrPt_sub _ _ _ _⟩
  let a' := (A.E.morIso φ).pullPt a ha (EpStrongBundle.mem_tgtSet hx'.symm) (A.E.morIso_ϕ_eq hx.symm hx'.symm)
  have hlin : a'.linSet f = a.linSet f := A.E.linSet_pullPt_mor hF hsec φ hx.symm hx'.symm a ha hs hs'
  have hcv : ∀ α : A.X.PObj.tangentFiber x, chartVec a'.c.isChart (A.X.tangentMorCLE hφ hx hx' α).1 = chartVec a.c.isChart α.1 := fun α =>
    chartVec_transport hφ hx hx' ha a.mem_source a'.mem_source α
  have hK : ∀ v : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (a'.c (muLin φ hx.symm hx'.symm v : A.W)).2 = (a.c (v : A.W)).2 := fun v =>
    fiberLin_transport_muLin hx hx' ha a.mem_source a'.mem_source v
  let Sa : ↥a.T →L[ℝ] ↥a.K := (p.transferK a : ↥p.K →L[ℝ] ↥a.K) ∘L S ∘L (a.transferT p : ↥a.T →L[ℝ] ↥p.T)
  have h1 : Polyfold.SBLocalization.Reads a L Sa := hr.transfer rfl
  have h2 : Sa ∈ a.linSet f := p.conj_mem_linSet a hF.2 hs hS
  let Sa' : ↥a'.T →L[ℝ] ↥a'.K := Sa
  have h3 : Polyfold.SBLocalization.Reads a' (conjOp φ hφ hx hx' L) Sa' := by
    intro α v hv
    have h4 := h1 ((A.X.tangentMorCLE hφ hx hx').symm α) v (by rw [← hcv, ContinuousLinearEquiv.apply_symm_apply]; exact hv)
    rw [conjOp_apply]
    exact h4.trans (hK _).symm
  have h5 : Sa' ∈ a'.linSet f := hlin ▸ h2
  refine ⟨_, a'.conj_mem_linSet p' hF.2 hs' h5, h3.transfer rfl, fun v => ?_⟩
  rw [crossT_eq A.E φ hx.symm hx'.symm hs hs' p p' a ha v, crossK_eq A.E φ hx.symm hx'.symm hs hs' p p' a ha (S v)]
  have e1 : ∀ w : ↥a'.T, p'.transferT a' (a'.transferT p' w) = w := fun w => (a'.transferT_trans_apply p' a' w).trans (a'.transferT_self_apply w)
  have e2 : a.transferT p (p.transferT a v) = v := (p.transferT_trans_apply a p v).trans (p.transferT_self_apply v)
  have e3 : Sa (p.transferT a v) = p.transferK a (S v) := congrArg (fun w => p.transferK a (S w)) e2
  exact congrArg (a'.transferK p') ((congrArg Sa' (e1 (p.transferT a v))).trans e3)

variable {x : A.X.PObj.Level 1} {B : Type} {xb xb' : B → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}

/-- **Related operators, read in the charts of the germ.** -/
theorem PartGerm.res_of_related (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : Polyfold.SBLocalization.Reads (𝔤.point hx) L S) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Polyfold.SBLocalization.Reads (𝔤.pointb hxb b) (Lb b) (Sb b)) (v : 𝔤.V 0) (b : B) :
    𝔤.res hx hxb b (S (𝔤.dg hx v)) = Sb b (𝔤.dgb hxb b v) := by
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
  obtain ⟨β, hβ⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) v
  have h1 : (S (𝔤.dg hx v)).1 = 𝔤.c.fiberLin 𝔤.mem (L α) := hS α (𝔤.dg hx v) hα.symm
  refine Subtype.ext ?_
  change 𝔤.n b 0 (S (𝔤.dg hx v)).1 = (Sb b (𝔤.dgb hxb b v)).1
  rw [h1, hrel v α hα b β hβ]
  exact (hSb b β (𝔤.dgb hxb b v) hβ.symm).symm

/-- **Related operators for two germs with isomorphic parts.** The part `b` of `𝔤'` at `κ(u)` and the part `b` of `𝔤` at `u` are isomorphic by morphisms which carry the restrictions of the vectors to each other. There are morphisms `σ_b : x'_b → x_b` such that for all `L`, `L'_b` which are related along `𝔤'` the operators `L` and `(σ_b)_* L'_b` are related along `𝔤`, and they are read by elements of `Lin(f, ·)`. -/
theorem PartGerm.exists_related_cross (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (𝔤 : PartGerm A f x xb G) (𝔤' : PartGerm A f x xb' G') (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet)
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0 : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0)
    (h : ∀ b, ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u ∧ ∃ φ : A.Mor, A.X.src φ = 𝔤'.ptb b (κ u) ∧ A.X.tgt φ = 𝔤.ptb b u ∧ ∀ w, A.P w = 𝔤.pt u →
      ∃ (w₁ w₂ : A.W) (h2 : A.P w₂ = A.X.src φ), ((𝔤.cb b) w₁).2 = 𝔤.n b u (𝔤.c w).2 ∧ ((𝔤'.cb b) w₂).2 = 𝔤'.n b (κ u) (𝔤'.c w).2 ∧ A.E.μ ⟨(φ, w₂), h2⟩ = w₁)
    (hpt : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u) :
    ∃ (σ : B → A.Mor) (hσ : ∀ b, σ b ∈ A.X.PMor.levelSet 1) (h1 : ∀ b, A.X.PObj.levelVal 1 (xb' b) = A.X.src (σ b)) (h2 : ∀ b, A.X.PObj.levelVal 1 (xb b) = A.X.tgt (σ b)),
      ∀ {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb' b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb' b)}}, 𝔤'.toVarGerm.Related L Lb →
      (∃ S ∈ (𝔤'.point hx).linSet f, Polyfold.SBLocalization.Reads (𝔤'.point hx) L S) → (∀ b, ∃ S ∈ (𝔤'.pointb hxb' b).linSet f, Polyfold.SBLocalization.Reads (𝔤'.pointb hxb' b) (Lb b) S) →
      𝔤.toVarGerm.Related L (fun b => conjOp (σ b) (hσ b) (h1 b) (h2 b) (Lb b)) ∧ (∃ S ∈ (𝔤.point hx).linSet f, Polyfold.SBLocalization.Reads (𝔤.point hx) L S) ∧
        ∀ b, ∃ S ∈ (𝔤.pointb hxb b).linSet f, Polyfold.SBLocalization.Reads (𝔤.pointb hxb b) (conjOp (σ b) (hσ b) (h1 b) (h2 b) (Lb b)) S := by
  choose σ h1 h2 hT hK using fun b => PartGerm.exists_cross 𝔤 𝔤' hx hxb hxb' b b hU₁ h0 hs hκ hκU hκ0 (h b)
  have hσ : ∀ b, σ b ∈ A.X.PMor.levelSet 1 := fun b => mem_levelSet_one_of_src (h1 b).symm
  refine ⟨σ, hσ, fun b => (h1 b).symm, fun b => (h2 b).symm, fun {L Lb} hrel hL hLb => ?_⟩
  obtain ⟨S, hS, hr⟩ := hL
  choose Sb hSb hrb using hLb
  choose Sb' hSb' hrb' hc using fun b => exists_reads_conjOp hF hsec (σ b) (hσ b) (h1 b).symm (h2 b).symm (hxb' b) (hxb b) (𝔤'.pointb hxb' b) (𝔤.pointb hxb b) (hSb b) (hrb b)
  have hr' : Polyfold.SBLocalization.Reads (𝔤.point hx) L (((𝔤'.point hx).transferK (𝔤.point hx) : ↥(𝔤'.point hx).K →L[ℝ] ↥(𝔤.point hx).K) ∘L S ∘L ((𝔤.point hx).transferT (𝔤'.point hx) : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤'.point hx).T)) := hr.transfer rfl
  refine ⟨𝔤.related_of_res hx hxb hr' hrb' fun v b => ?_, ⟨_, (𝔤'.point hx).conj_mem_linSet (𝔤.point hx) hF.2 hx hS, hr'⟩, fun b => ⟨Sb' b, hSb' b, hrb' b⟩⟩
  have e1 := 𝔤.toVarGerm.dg_cross 𝔤'.toVarGerm hx hU₁ h0 hκ hκU hκ0 hpt v
  rw [hK, hT, hc]
  refine congrArg _ ?_
  change 𝔤'.res hx hxb' b ((𝔤.point hx).transferK (𝔤'.point hx) ((𝔤'.point hx).transferK (𝔤.point hx) (S ((𝔤.point hx).transferT (𝔤'.point hx) (𝔤.dg hx v))))) = _
  rw [show (𝔤.point hx).transferT (𝔤'.point hx) (𝔤.dg hx v) = 𝔤'.dg hx (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v) from e1, ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply]
  exact 𝔤'.res_of_related hx hxb' hrel hr hrb _ b

end Polyfold.SBLocalization
