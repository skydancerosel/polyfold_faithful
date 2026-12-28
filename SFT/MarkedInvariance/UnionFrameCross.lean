import SFT.MarkedInvariance.UnionFrameSign
import SFT.Invariance.GermConjugate
import SFT.Invariance.UnionCompare
import SFT.Orientation.UnionPairs
import SFT.Marked.BranchTransport

/-!
# Frames of the kernels at a union, along morphisms of the parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

* `crossT_chartVec`: the tangent map of a morphism, read in charts at its source and its target.
* `PartGerm.exists_restr_cross`: two germs of variations of the same object with isomorphic parts. The morphisms of the parts carry related operators to related operators, and restrictions of tangent vectors to restrictions.
* `UnionFrames.cross`: they carry the frames of the kernels at a union to such frames.
* `UnionSetup.scDeriv_gb_shift_eq_zero`: a variation which does not move the object `g(u₀)` to first order does not move its parts.
* **`UnionSetup.exists_restr_recentre`**: related operators and restrictions along `u ↦ g(u₀ + u)` give such operators and restrictions for a system of compatible charts centred at `g(u₀)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.Linearization15 Polyfold.EpGroupoid

noncomputable section

universe u

/-! ## 1. Tangent vectors along a morphism -/

namespace Polyfold.SBLocalization

open SFT SFT.Orientation

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The tangent map of a morphism in charts.** -/
theorem crossT_chartVec (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {x x' : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hx' : A.X.PObj.levelVal 1 x' = A.X.tgt φ) (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet)
    (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (p' : ChartPoint A.B (A.X.PObj.levelVal 1 x')) (α : A.X.PObj.tangentFiber x) {v : ↥p.T} (hv : (v : p.c.φ.model.E 0) = chartVec p.c.isChart α.1) :
    (crossT A.E φ hx.symm hx'.symm hs hs' p p' v : p'.c.φ.model.E 0) = chartVec p'.c.isChart (A.X.tangentMorCLE hφ hx hx' α).1 := by
  obtain ⟨a, ha⟩ : ∃ a : ChartPoint A.B (A.X.PObj.levelVal 1 x), a.c.φ.source ⊆ (A.X.sheetAt φ).srcSet :=
    ⟨restrPt A.B (A.X.PObj.levelVal 1 x) (EpStrongBundle.isOpen_srcSet φ) (EpStrongBundle.mem_srcSet hx.symm) hs, restrPt_sub _ _ _ _⟩
  let a' := (A.E.morIso φ).pullPt a ha (EpStrongBundle.mem_tgtSet hx'.symm) (A.E.morIso_ϕ_eq hx.symm hx'.symm)
  have hcv : chartVec a'.c.isChart (A.X.tangentMorCLE hφ hx hx' α).1 = chartVec a.c.isChart α.1 := chartVec_transport hφ hx hx' ha a.mem_source a'.mem_source α
  have h1 : ((p.transferT a v : ↥a.T) : a.c.φ.model.E 0) = chartVec a.c.isChart α.1 := by
    rw [chartVec_transferT (p := p) (p' := a) (levelVal_mem x) (congrArg _ α.2)]
    exact congrArg (fun w : ↥p.T => ((p.transferT a w : ↥a.T) : a.c.φ.model.E 0)) (Subtype.ext hv)
  rw [crossT_eq A.E φ hx.symm hx'.symm hs hs' p p' a ha v, chartVec_transferT (p := a') (p' := p') (levelVal_mem x') (congrArg _ (A.X.tangentMorCLE hφ hx hx' α).2)]
  exact congrArg (fun w : ↥a'.T => ((a'.transferT p' w : ↥p'.T) : p'.c.φ.model.E 0)) (Subtype.ext (h1.trans hcv.symm))

variable {x : A.X.PObj.Level 1} {B : Type} {xb xb' : B → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}

/-- **Related operators and restrictions for two germs with isomorphic parts.** The part `b` of `𝔤'` at `κ(u)` and the part `b` of `𝔤` at `u` are isomorphic by morphisms which carry the restrictions of the vectors to each other. There are morphisms `σ_b : x'_b → x_b` such that `(σ_b)_*` carries operators which are related along `𝔤'` to operators which are related along `𝔤`, and restrictions along `𝔤'` to restrictions along `𝔤`. -/
theorem PartGerm.exists_restr_cross (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (𝔤 : PartGerm A f x xb G) (𝔤' : PartGerm A f x xb' G') (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet)
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0 : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0)
    (h : ∀ b, ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u ∧ ∃ φ : A.Mor, A.X.src φ = 𝔤'.ptb b (κ u) ∧ A.X.tgt φ = 𝔤.ptb b u ∧ ∀ w, A.P w = 𝔤.pt u →
      ∃ (w₁ w₂ : A.W) (h2 : A.P w₂ = A.X.src φ), ((𝔤.cb b) w₁).2 = 𝔤.n b u (𝔤.c w).2 ∧ ((𝔤'.cb b) w₂).2 = 𝔤'.n b (κ u) (𝔤'.c w).2 ∧ A.E.μ ⟨(φ, w₂), h2⟩ = w₁)
    (hpt : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u) (hsur : Surjective (𝔤.dg hx)) (hz : ∀ w, 𝔤'.dg hx w = 0 → ∀ b, 𝔤'.dgb hxb' b w = 0) :
    ∃ (σ : B → A.Mor) (hσ : ∀ b, σ b ∈ A.X.PMor.levelSet 1) (h1 : ∀ b, A.X.PObj.levelVal 1 (xb' b) = A.X.src (σ b)) (h2 : ∀ b, A.X.PObj.levelVal 1 (xb b) = A.X.tgt (σ b)),
      (∀ {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb' b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb' b)}}, 𝔤'.toVarGerm.Related L Lb →
        (∃ S ∈ (𝔤'.point hx).linSet f, Polyfold.SBLocalization.Reads (𝔤'.point hx) L S) → (∀ b, ∃ S ∈ (𝔤'.pointb hxb' b).linSet f, Polyfold.SBLocalization.Reads (𝔤'.pointb hxb' b) (Lb b) S) →
        𝔤.toVarGerm.Related L (fun b => conjOp (σ b) (hσ b) (h1 b) (h2 b) (Lb b)) ∧ (∃ S ∈ (𝔤.point hx).linSet f, Polyfold.SBLocalization.Reads (𝔤.point hx) L S) ∧
          ∀ b, ∃ S ∈ (𝔤.pointb hxb b).linSet f, Polyfold.SBLocalization.Reads (𝔤.pointb hxb b) (conjOp (σ b) (hσ b) (h1 b) (h2 b) (Lb b)) S) ∧
      ∀ {α : A.X.PObj.tangentFiber x} {β : ∀ b, A.X.PObj.tangentFiber (xb' b)}, 𝔤'.toVarGerm.IsRestr α β → 𝔤.toVarGerm.IsRestr α fun b => A.X.tangentMorCLE (hσ b) (h1 b) (h2 b) (β b) := by
  choose σ h1 h2 hT hK using fun b => PartGerm.exists_cross 𝔤 𝔤' hx hxb hxb' b b hU₁ h0 hs hκ hκU hκ0 (h b)
  have hσ : ∀ b, σ b ∈ A.X.PMor.levelSet 1 := fun b => mem_levelSet_one_of_src (h1 b).symm
  have e1 := fun v => 𝔤.toVarGerm.dg_cross 𝔤'.toVarGerm hx hU₁ h0 hκ hκU hκ0 hpt v
  refine ⟨σ, hσ, fun b => (h1 b).symm, fun b => (h2 b).symm, fun {L Lb} hrel hL hLb => ?_, fun {α β} hr => ?_⟩
  · obtain ⟨S, hS, hr⟩ := hL
    choose Sb hSb hrb using hLb
    choose Sb' hSb' hrb' hc using fun b => exists_reads_conjOp hF hsec (σ b) (hσ b) (h1 b).symm (h2 b).symm (hxb' b) (hxb b) (𝔤'.pointb hxb' b) (𝔤.pointb hxb b) (hSb b) (hrb b)
    have hr' : Polyfold.SBLocalization.Reads (𝔤.point hx) L (((𝔤'.point hx).transferK (𝔤.point hx) : ↥(𝔤'.point hx).K →L[ℝ] ↥(𝔤.point hx).K) ∘L S ∘L ((𝔤.point hx).transferT (𝔤'.point hx) : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤'.point hx).T)) := hr.transfer rfl
    refine ⟨𝔤.related_of_res hx hxb hr' hrb' fun v b => ?_, ⟨_, (𝔤'.point hx).conj_mem_linSet (𝔤.point hx) hF.2 hx hS, hr'⟩, fun b => ⟨Sb' b, hSb' b, hrb' b⟩⟩
    rw [hK, hT, hc]
    refine congrArg _ ?_
    change 𝔤'.res hx hxb' b ((𝔤.point hx).transferK (𝔤'.point hx) ((𝔤'.point hx).transferK (𝔤.point hx) (S ((𝔤.point hx).transferT (𝔤'.point hx) (𝔤.dg hx v))))) = _
    rw [show (𝔤.point hx).transferT (𝔤'.point hx) (𝔤.dg hx v) = 𝔤'.dg hx (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v) from e1 v, ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply]
    exact 𝔤'.res_of_related hx hxb' hrel hr hrb _ b
  · obtain ⟨w', w1, w2⟩ := hr
    -- a variation of `𝔤` with the derivative `α`
    obtain ⟨v, hv⟩ := hsur ⟨chartVec 𝔤.c.isChart α.1, chartVec_mem_T (𝔤.point hx) (congrArg _ α.2)⟩
    have hv' : (𝔤.dg hx v).1 = chartVec 𝔤.c.isChart α.1 := congrArg Subtype.val hv
    refine ⟨v, hv'.symm, fun b => ?_⟩
    have k1 : 𝔤'.dg hx (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v) = 𝔤'.dg hx w' := by
      refine (e1 v).symm.trans (Subtype.ext ?_)
      refine Eq.trans ?_ w1
      refine Eq.trans ?_ (chartVec_transferT (p := 𝔤.point hx) (p' := 𝔤'.point hx) (levelVal_mem x) (congrArg _ α.2)).symm
      exact congrArg (fun w : ↥(𝔤.point hx).T => ((𝔤.point hx).transferT (𝔤'.point hx) w).1) (Subtype.ext hv')
    have k2 : 𝔤'.dgb hxb' b (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v) = 𝔤'.dgb hxb' b w' :=
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz _ ((map_sub _ _ _).trans (sub_eq_zero.2 k1)) b))
    have k3 := hT b v
    rw [k2] at k3
    exact (crossT_chartVec (σ b) (hσ b) (h1 b).symm (h2 b).symm (hxb' b) (hxb b) (𝔤'.pointb hxb' b) (𝔤.pointb hxb b) (β b) (w2 b).symm).symm.trans (congrArg Subtype.val k3).symm

end Polyfold.SBLocalization

/-! ## 2. Frames along morphisms -/

namespace SFT

open Polyfold.SBLocalization SFT.Orientation

theorem append_map {V W : Type*} (f : V → W) {k l : ℕ} (a : Fin k → V) (b : Fin l → V) : (fun i => f (Fin.append a b i)) = Fin.append (fun i => f (a i)) fun i => f (b i) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

section Mor

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

/-- A morphism does not change the independence of tangent vectors. -/
theorem linearIndependent_tangentMor {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) {y y' : A.X.PObj.Level 1} (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) {k : ℕ} {a : Fin k → A.X.PObj.tangentFiber y'} (ha : LinearIndependent ℝ a) :
    LinearIndependent ℝ fun i => A.X.tangentMorCLE hφ hy' hy (a i) :=
  ha.map' (A.X.tangentMorCLE hφ hy' hy).toLinearEquiv.toLinearMap (LinearEquiv.ker _)

theorem finrank_ker_conj {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) {y y' : A.X.PObj.Level 1} (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (L : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}) :
    finrank ℝ (LinearMap.ker (conjOp φ hφ hy' hy L)) = finrank ℝ (LinearMap.ker L) := by
  rw [ker_conjOp φ hφ hy' hy L]
  exact LinearEquiv.finrank_map_eq (A.X.tangentMorCLE hφ hy' hy).toLinearEquiv _

/-- **Morphisms carry the frames of the kernels at a union to such frames**, if they carry restrictions to restrictions. -/
theorem UnionFrames.cross {xb xb' : Fin 3 → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {𝔤 : VarGerm A x xb G} {𝔤' : VarGerm A x xb' G'} {σ : Fin 3 → A.Mor} (hσ : ∀ b, σ b ∈ A.X.PMor.levelSet 1) (h1 : ∀ b, A.X.PObj.levelVal 1 (xb' b) = A.X.src (σ b)) (h2 : ∀ b, A.X.PObj.levelVal 1 (xb b) = A.X.tgt (σ b))
    (hr : ∀ {α : A.X.PObj.tangentFiber x} {β : ∀ b, A.X.PObj.tangentFiber (xb' b)}, 𝔤'.IsRestr α β → 𝔤.IsRestr α fun b => A.X.tangentMorCLE (hσ b) (h1 b) (h2 b) (β b))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb' b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb' b)}} {m q p : ℕ}
    {a : Fin m → A.X.PObj.tangentFiber x} {b : Fin q → A.X.PObj.tangentFiber x} {c : Fin p → A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → A.X.PObj.tangentFiber (xb' k)} {b₁ : Fin q → A.X.PObj.tangentFiber (xb' 1)} {c₀ : Fin p → A.X.PObj.tangentFiber (xb' 0)} (h : UnionFrames 𝔤' L Lb a b c a' b₁ c₀) :
    UnionFrames 𝔤 L (fun k => conjOp (σ k) (hσ k) (h1 k) (h2 k) (Lb k)) a b c (fun k i => A.X.tangentMorCLE (hσ k) (h1 k) (h2 k) (a' k i)) (fun i => A.X.tangentMorCLE (hσ 1) (h1 1) (h2 1) (b₁ i)) fun i => A.X.tangentMorCLE (hσ 0) (h1 0) (h2 0) (c₀ i) where
  restr_a i := hr (h.restr_a i)
  restr_b i := by
    obtain ⟨β, k1, k2, k3, k4⟩ := h.restr_b i
    exact ⟨_, hr k1, by rw [k2]; exact map_zero _, by rw [k3], by rw [k4]; exact map_zero _⟩
  restr_c i := by
    obtain ⟨β, k1, k2, k3, k4⟩ := h.restr_c i
    exact ⟨_, hr k1, by rw [k2], by rw [k3]; exact map_zero _, by rw [k4]; exact map_zero _⟩
  ker_a := h.ker_a
  ker_b := h.ker_b
  ker_c := h.ker_c
  indep₀ := by
    have := linearIndependent_tangentMor (hσ 0) (h1 0) (h2 0) h.indep₀
    rwa [append_map (fun α => A.X.tangentMorCLE (hσ 0) (h1 0) (h2 0) α) (a' 0) c₀] at this
  indep₁ := by
    have := linearIndependent_tangentMor (hσ 1) (h1 1) (h2 1) h.indep₁
    rwa [append_map (fun α => A.X.tangentMorCLE (hσ 1) (h1 1) (h2 1) α) (a' 1) b₁] at this
  indep₂ := linearIndependent_tangentMor (hσ 2) (h1 2) (h2 2) h.indep₂
  card := h.card
  card₀ := h.card₀.trans (finrank_ker_conj (hσ 0) (h1 0) (h2 0) (Lb 0)).symm
  card₁ := h.card₁.trans (finrank_ker_conj (hσ 1) (h1 1) (h2 1) (Lb 1)).symm
  card₂ := h.card₂.trans (finrank_ker_conj (hσ 2) (h1 2) (h2 2) (Lb 2)).symm

end Mor

/-! ## 3. The germ at another object -/

open GWMemoir GWMemoir.General Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SmallDiskStructure BuildingDisks NodedSurface ChartData Building

section Setup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : R.S.A.X.PObj.Level 1}

namespace UnionSetup

variable {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth)

include G hu h₀ in
set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The derivative of a part along `u ↦ u₀ + u` is determined by the derivative of the building.** -/
theorem scDeriv_gb_shift_eq_zero (k : 𝒦) {w : F.X.Var 0} (hw : scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 w = 0) : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) {u | u₀ + u ∈ U} (fun u => F.gb k (u₀ + u)) 0 w = 0 := by
  have hU : IsOpen {u : F.X.Var 0 | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hD := (relOpen_univ' hU).isScDomain
  have s1 : IsScSmooth (E := F.X.Var) (F := F.X.Var) {u : F.X.Var 0 | u₀ + u ∈ U} (fun u => u₀ + u) := IsScSmooth.add hD (isScSmooth_const_of_mem_smooth hD h₀) (isScSmooth_id hD)
  have s2 : IsScSmooth (E := F.X.Var) (F := F.X.Sp) {u : F.X.Var 0 | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) := IsScSmooth.comp (g := F.X.var) hD (relOpen_univ' G.isOpen).isScDomain G.smooth_g s1 fun u hu => hu
  -- the restriction to the part in the charts
  have hV : IsOpen ((F.𝔮 k).res ⁻¹' (F.Xb k).retr.U) := ((F.𝔮 k).isOpen_retr_U (F.S' k)).preimage (F.𝔮 k).continuous_res
  have hVD := (relOpen_univ' hV).isScDomain
  have s3 : IsScSmooth (E := F.X.Sp) (F := (F.Xb k).Sp) ((F.𝔮 k).res ⁻¹' (F.Xb k).retr.U) (F.rhob k) :=
    IsScSmooth.comp (F := (F.Xb k).Sp) (f := (F.𝔮 k).res) (g := (F.Xb k).retr) hVD (F.Xb k).retr.isScDomain (F.Xb k).retr.isScSmooth ((F.𝔮 k).isScSmooth_res.of_subset hVD (subset_univ _)) fun p hp => hp
  have h0 : F.X.Var.toBase 1 0 ∈ {u : F.X.Var 0 | u₀ + u ∈ U} := by rw [map_zero]; exact (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have key := scDeriv_comp_apply' (relOpen_univ' hU) (relOpen_univ' hV) s2.isSc1 s3.isSc1 (fun u hu => (G.varb k hu).2) h0 w
  refine Eq.trans (show scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) {u | u₀ + u ∈ U} (fun u => F.gb k (u₀ + u)) 0 w = _ from key.symm) ?_
  exact (congrArg _ hw).trans (map_zero _)

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **Related operators and restrictions for the system `F'` centred at `x' = g(u₀)`**; the morphisms do not depend on the operators and on the vectors. -/
theorem exists_restr_recentre [Finite 𝒦] (hFr : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (ha : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection R.S.A.P R.F) (F : UnionSetup R x 𝒦) {U : Set (F.X.Var 0)} (G : F.GermDom U)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : 𝒦 → R.S.A.X.PObj.Level 1} (hxb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (F' : UnionSetup R x' 𝒦) {U' : Set (F'.X.Var 0)} (G' : F'.GermDom U') (hV : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hW : ∀ k, (ChartTriv.unitIso F'.T F.T F'.T.mem hV).φ.φ '' F'.partSet k (R.S.A.X.PObj.levelVal 1 x') = F.partSet k (R.S.A.X.PObj.levelVal 1 x'))
    (hys : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (F'.xb k) ∈ R.S.A.X.PObj.smoothSet) (hyb' : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (σ : 𝒦 → R.S.A.Mor) (hσ : ∀ k, σ k ∈ R.S.A.X.PMor.levelSet 1) (h1 : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) = R.S.A.X.src (σ k)) (h2 : ∀ k, R.S.A.X.PObj.levelVal 1 (F'.xb k) = R.S.A.X.tgt (σ k)),
      (∀ {L : R.S.A.X.PObj.tangentFiber x' →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x'}} {Lb : ∀ k, R.S.A.X.PObj.tangentFiber (xb' k) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb' k)}}, (partShift G hu hx hxb ha hF h₀).toVarGerm.Related L Lb →
        (∃ S ∈ ((partShift G hu hx hxb ha hF h₀).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((partShift G hu hx hxb ha hF h₀).point hys) L S) →
        (∀ k, ∃ S ∈ ((partShift G hu hx hxb ha hF h₀).pointb hyb' k).linSet R.F, Polyfold.SBLocalization.Reads ((partShift G hu hx hxb ha hF h₀).pointb hyb' k) (Lb k) S) →
        (F'.germ G').Related L (fun k => conjOp (σ k) (hσ k) (h1 k) (h2 k) (Lb k)) ∧ (∃ S ∈ ((F'.germ G').point hys).linSet R.F, Polyfold.SBLocalization.Reads ((F'.germ G').point hys) L S) ∧
          ∀ k, ∃ S ∈ ((F'.germ G').pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((F'.germ G').pointb hyb k) (conjOp (σ k) (hσ k) (h1 k) (h2 k) (Lb k)) S) ∧
      ∀ {α : R.S.A.X.PObj.tangentFiber x'} {β : ∀ k, R.S.A.X.PObj.tangentFiber (xb' k)}, (partShift G hu hx hxb ha hF h₀).toVarGerm.IsRestr α β → (F'.germ G').IsRestr α fun k => R.S.A.X.tangentMorCLE (hσ k) (h1 k) (h2 k) (β k) := by
  have h0 := F.exists_change_recentre G hu h₀ hO hx F' G' hV hW hys
  have hz : ∀ w, (partShift G hu hx hxb ha hF h₀).dg hys w = 0 → ∀ k, (partShift G hu hx hxb ha hF h₀).dgb hyb' k w = 0 := fun w hw k => Subtype.ext (scDeriv_gb_shift_eq_zero G hu h₀ k (congrArg Subtype.val hw))
  exact h0.elim fun U₁ h0 => h0.elim fun κ h0 => (partGerm G' ha hF).exists_restr_cross hFr hsec (partShift G hu hx hxb ha hF h₀) hys hyb hyb' h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2.2 h0.2.2.2.2.2.2.1 (dg_surjective G' ha hF) hz

end UnionSetup

end Setup

end SFT
