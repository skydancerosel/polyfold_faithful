import SFT.Invariance.UnionRecentre
import SFT.Invariance.UnionShift
import SFT.Invariance.GermConjugate

/-!
# Two systems of compatible charts at an object of the path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3 and §13.5.

`F` is a system of compatible charts at `x` with the germ `g`, and `x' = g(u₀)`. `F'` is a system which is centred at `x'` and has over `x'` the same parts as `F`. There are no interfaces; so each variation of `x'` along `F'` is a variation along `F`.

* `UnionSetup.back`: the variation `u` of the chart with `g(u₀ + u)` a given object.
* **`UnionSetup.exists_change_recentre`**: the variations along `F'` are variations along `F`, with isomorphic parts.
* **`UnionSetup.exists_related_recentre`**: operators which are related along `u ↦ g(u₀ + u)` give related operators along the germ of `F'`; the operators at the parts are carried by morphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒦 : Type}

namespace UnionSetup

/-- **The variation `u` for which `g(u₀ + u)` is the point `p` of the chart.** -/
def back (F : UnionSetup a x 𝒦) (u₀ : F.X.Var 0) (p : F.X.Sp 0) : F.X.Var 0 := F.X.forgetR 0 p + -(F.X.forgetR 0 F.X.center + u₀)

theorem isScSmooth_back (F : UnionSetup a x 𝒦) {u₀ : F.X.Var 0} (h₀ : u₀ ∈ F.X.Var.smooth) : IsScSmooth (E := F.X.Sp) (F := F.X.Var) univ (F.back u₀) :=
  IsScSmooth.add (isScDomain_univ _) ((F.X.forgetR).isScSmooth (isScDomain_univ _)) (isScSmooth_const_of_mem_smooth (isScDomain_univ _) (neg_mem (add_mem ((F.X.forgetR).map_smooth (F.X.center_smooth F.smooth_center)) h₀)))

theorem add_back (F : UnionSetup a x 𝒦) (u₀ : F.X.Var 0) (p : F.X.Sp 0) : u₀ + F.back u₀ p = F.X.forgetR 0 p + -(F.X.forgetR 0 F.X.center) := by
  unfold back
  abel

/-- There are no interfaces: the variations describe all points of the chart. -/
theorem center_add_back (F : UnionSetup a x 𝒦) (u₀ : F.X.Var 0) (p : F.X.Sp 0) : F.X.center + F.X.ins 0 (u₀ + F.back u₀ p) = p :=
  (congrArg (fun u => F.X.center + F.X.ins 0 u) ((F.add_back u₀ p).trans (F.X.coordOf_eq p).symm)).trans (F.X.ins_coordOf (F.r_zero p))

theorem var_back (F : UnionSetup a x 𝒦) (u₀ : F.X.Var 0) {p : F.X.Sp 0} (hp : p ∈ F.X.O) : F.X.var (u₀ + F.back u₀ p) = p :=
  (congrArg F.X.retr (F.center_add_back u₀ p)).trans (F.X.retr.apply_eq_self_of_mem_retract hp)

theorem back_var (F : UnionSetup a x 𝒦) {u₀ : F.X.Var 0} (h : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) : F.back u₀ (F.X.var u₀) = 0 := by
  unfold back
  rw [h, map_add, show F.X.forgetR 0 (F.X.ins 0 u₀) = u₀ from rfl, add_neg_cancel]

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **The variations along `F'` are variations along `F`**, and the parts at them are isomorphic by morphisms which carry the restrictions of the vectors to each other. -/
theorem exists_change_recentre [Finite 𝒦] (F : UnionSetup a x 𝒦) {U : Set (F.X.Var 0)} (G : F.GermDom U)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀)
    (F' : UnionSetup a x' 𝒦) {U' : Set (F'.X.Var 0)} (G' : F'.GermDom U') (hV : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hW : ∀ k, (ChartTriv.unitIso F'.T F.T F'.T.mem hV).φ.φ '' F'.partSet k (a.S.A.X.PObj.levelVal 1 x') = F.partSet k (a.S.A.X.PObj.levelVal 1 x'))
    (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) :
    ∃ (U₁ : Set (F'.X.Var 0)) (κ : F'.X.Var 0 → F.X.Var 0), IsOpen U₁ ∧ (0 : F'.X.Var 0) ∈ U₁ ∧ U₁ ⊆ U' ∧ IsSc1 (E := F'.X.Var) (F := F.X.Var) U₁ κ ∧ MapsTo κ U₁ {u | u₀ + u ∈ U} ∧ κ 0 = 0 ∧ (∀ᶠ u in 𝓝 (0 : F'.X.Var 0), (F.germ G).pt (u₀ + κ u) = (F'.germ G').pt u) ∧
      ∀ k, ∀ᶠ u in 𝓝 (0 : F'.X.Var 0), (F.germ G).pt (u₀ + κ u) = (F'.germ G').pt u ∧ ∃ φ : a.S.A.Mor, a.S.A.X.src φ = (F.germ G).ptb k (u₀ + κ u) ∧ a.S.A.X.tgt φ = (F'.germ G').ptb k u ∧ ∀ w, a.S.A.P w = (F'.germ G').pt u →
        ∃ (w₁ w₂ : a.S.A.W) (h2 : a.S.A.P w₂ = a.S.A.X.src φ), (((F'.germ G').cb k) w₁).2 = (F'.germ G').n k u ((F'.germ G').c w).2 ∧ (((F.germ G).cb k) w₂).2 = (F.germ G).n k (u₀ + κ u) ((F.germ G).c w).2 ∧ a.S.A.E.μ ⟨(φ, w₂), h2⟩ = w₁ := by
  have hV' : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.chart.φ.source := F.T.chart_source.symm.subset hV
  -- the variations of `F'` in the chart of `F`
  obtain ⟨U₁, a1, a2, a3, a4, -⟩ := (F'.germ G').exists_isSc1_read hys (chartPtOf F.T.chart F.T.isChart_chart hV' hys)
  let κ : F'.X.Var 0 → F.X.Var 0 := fun u => F.back u₀ (F.T.chart.φ ((F'.germ G').pt u))
  have hκ : IsSc1 (E := F'.X.Var) (F := F.X.Var) U₁ κ := (theorem_1_3_1' (relOpen_univ a2).isScDomain (isScDomain_univ _) (g := F.back u₀) a4 (F.isScSmooth_back h₀).isSc1 (mapsTo_univ _ _)).1
  have hp0 : F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x') = F.X.var u₀ := (congrArg F.T.chart.φ hx).trans (F.T.chart.φ.apply_symm_apply ((F.germ G).maps_g hu))
  have hκ0 : κ 0 = 0 := by
    change F.back u₀ (F.T.chart.φ ((F'.germ G').pt 0)) = 0
    rw [(F'.germ G').pt_zero, hp0, F.back_var hO]
  have cκ : ContinuousOn κ U₁ := hκ.choose_spec.isSc0.continuousOn_base
  have hUo : IsOpen {u : F.X.Var 0 | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  let U₂ := U₁ ∩ κ ⁻¹' {u | u₀ + u ∈ U}
  have b1 : IsOpen U₂ := cκ.isOpen_inter_preimage a2 hUo
  have b2 : (0 : F'.X.Var 0) ∈ U₂ := ⟨a3, by change u₀ + κ 0 ∈ U; rw [hκ0, add_zero]; exact hu⟩
  -- the objects along the two germs
  have cp : Tendsto (F'.germ G').pt (𝓝 0) (𝓝 (a.S.A.X.PObj.levelVal 1 x')) := by
    have h1 : ContinuousAt (F'.germ G').pt 0 := (F'.T.chart.φ.continuousOn_invFun.comp G'.smooth_g.isSc1.isSc0.continuousOn_base (F'.germ G').maps_g).continuousAt (G'.isOpen.mem_nhds G'.zero_mem)
    have h2 := h1.tendsto
    rwa [(F'.germ G').pt_zero] at h2
  have hpt : ∀ᶠ u in 𝓝 (0 : F'.X.Var 0), u ∈ U' ∧ u ∈ U₂ ∧ (F.germ G).pt (u₀ + κ u) = (F'.germ G').pt u := by
    filter_upwards [G'.isOpen.mem_nhds G'.zero_mem, b1.mem_nhds b2, cp.eventually (F.T.chart.φ.isOpen_source.mem_nhds (F.T.chart_source.symm.subset hV))] with u h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    have h4 : F.T.chart.φ ((F'.germ G').pt u) ∈ F.X.O := (F.T.mem_chart_O.1 (F.T.chart.φ.mapsTo_model _ h3)).1
    refine (congrArg F.T.chart.φ.symm (F.var_back u₀ h4)).trans ?_
    exact F.T.chart.φ.symm_apply_apply h3
  refine ⟨U₂, κ, b1, b2, inter_subset_left.trans a1, hκ.of_subset inter_subset_left, fun u hu => hu.2, hκ0, hpt.mono fun u h => h.2.2, fun k => ?_⟩
  filter_upwards [hpt, cp.eventually (F'.eventually_image_partSet F F'.T.mem hV (hW k))] with u h1 h2
  obtain ⟨h3, h4, h5⟩ := h1
  have h6 := restrictsToPart_germ G' k h3
  have h7 := restrictsToPart_germ G k h4.2
  have hy' : (F'.germ G').pt u ∈ F.T.V := h5 ▸ pt_mem G h4.2
  have key : ∀ y, (F.germ G).pt (u₀ + κ u) = y → RestrictsToPart F.T (F.Tb k) y ((F.germ G).ptb k (u₀ + κ u)) (F.partSet k y) fun w w' => (((F.germ G).cb k) w').2 = (F.germ G).n k (u₀ + κ u) ((F.germ G).c w).2 := by
    rintro _ rfl
    exact h7
  exact ⟨h5, RestrictsToPart.exists_mor (pt_mem G' h3) hy' (ptb_mem G' k h3) (ptb_mem G k h4.2) (h2 _ hy') h6 (key _ h5)⟩

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **Related operators for the system `F'` centred at `x' = g(u₀)`**; the morphisms do not depend on the operators. -/
theorem exists_related_recentre [Finite 𝒦] (hFr : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (F : UnionSetup a x 𝒦) {U : Set (F.X.Var 0)} (G : F.GermDom U)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : 𝒦 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (F' : UnionSetup a x' 𝒦) {U' : Set (F'.X.Var 0)} (G' : F'.GermDom U') (hV : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hW : ∀ k, (ChartTriv.unitIso F'.T F.T F'.T.mem hV).φ.φ '' F'.partSet k (a.S.A.X.PObj.levelVal 1 x') = F.partSet k (a.S.A.X.PObj.levelVal 1 x'))
    (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F'.xb k) ∈ a.S.A.X.PObj.smoothSet) (hyb' : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) ∈ a.S.A.X.PObj.smoothSet) :
    ∃ (σ : 𝒦 → a.S.A.Mor) (hσ : ∀ k, σ k ∈ a.S.A.X.PMor.levelSet 1) (h1 : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = a.S.A.X.src (σ k)) (h2 : ∀ k, a.S.A.X.PObj.levelVal 1 (F'.xb k) = a.S.A.X.tgt (σ k)),
      ∀ {L : a.S.A.X.PObj.tangentFiber x' →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (xb' k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb' k)}}, (partShift G hu hx hxb ha hF h₀).toVarGerm.Related L Lb →
      (∃ S ∈ ((partShift G hu hx hxb ha hF h₀).point hys).linSet a.F, Polyfold.SBLocalization.Reads ((partShift G hu hx hxb ha hF h₀).point hys) L S) →
      (∀ k, ∃ S ∈ ((partShift G hu hx hxb ha hF h₀).pointb hyb' k).linSet a.F, Polyfold.SBLocalization.Reads ((partShift G hu hx hxb ha hF h₀).pointb hyb' k) (Lb k) S) →
      (F'.germ G').Related L (fun k => conjOp (σ k) (hσ k) (h1 k) (h2 k) (Lb k)) ∧ (∃ S ∈ ((F'.germ G').point hys).linSet a.F, Polyfold.SBLocalization.Reads ((F'.germ G').point hys) L S) ∧
        ∀ k, ∃ S ∈ ((F'.germ G').pointb hyb k).linSet a.F, Polyfold.SBLocalization.Reads ((F'.germ G').pointb hyb k) (conjOp (σ k) (hσ k) (h1 k) (h2 k) (Lb k)) S := by
  have h0 := F.exists_change_recentre G hu h₀ hO hx F' G' hV hW hys
  exact h0.elim fun U₁ h0 => h0.elim fun κ h0 => (partGerm G' ha hF).exists_related_cross hFr hsec (partShift G hu hx hxb ha hF h₀) hys hyb hyb' h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2.2 h0.2.2.2.2.2.2.1

end UnionSetup

end SFT
