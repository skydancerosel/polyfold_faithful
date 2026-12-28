import SFT.Perturbation.ProductPositionFaceLemmas
import SFT.Perturbation.ProductPositionRestrDeriv
import SFT.Invariance.UnionPartForms

/-!
# Every tangent vector at a part is the derivative of a variation

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1.

* `exists_scDeriv_eq`: if `g ∘ s ∘ ρ = ρ` near `z`, then the vectors in the range of `Dρ(z)` lie in the range of `Dg(0)`.
* `UnionSetup.dg_surjective_union`: every tangent vector at the building is the derivative of a variation.
* **`UnionSetup.dgb_surjective_union`**: the variations of the building give all variations of its parts, to first order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}


/-- **Derivatives of a map with a right inverse on the image of `ρ`.** -/
theorem exists_scDeriv_eq {V E : ScBanach} {C R : Set (E 0)} (hR : IsRelOpenInQuadrant E C R) {ρ : E 0 → E 0} (hρ : IsScSmooth R ρ) {s : E 0 → V 0} (hs : IsScSmooth univ s) {U : Set (V 0)} (hU : IsOpen U) {g : V 0 → E 0} (hg : IsScSmooth U g) (h0 : (0 : V 0) ∈ U) {z : E 1} (hz : E.toBase 1 z ∈ R)
    (hsz : s (ρ (E.toBase 1 z)) = 0) (h : ∀ y ∈ R, s (ρ y) ∈ U → g (s (ρ y)) = ρ y) (ζ : E 0) : ∃ w, scDeriv U g 0 w = scDeriv R ρ z ζ := by
  have hf : IsScSmooth R (s ∘ ρ) := IsScSmooth.comp hR.isScDomain (isScDomain_univ _) hs hρ (mapsTo_univ _ _)
  obtain ⟨N, hN, hN1⟩ := continuousOn_iff'.1 hf.isSc1.isSc0.continuousOn_base U hU
  have hR' := hR.inter_isOpen hN
  have hf' : IsScSmooth (R ∩ N) (s ∘ ρ) := hf.of_subset hR'.isScDomain inter_subset_left
  have hm : MapsTo (s ∘ ρ) (R ∩ N) U := fun y hy => (hN1.superset ⟨hy.2, hy.1⟩).1
  have hz' : z ∈ E.lvlSet (R ∩ N) 1 := by
    rw [ScBanach.mem_lvlSet]
    exact ⟨hz, (hN1.subset ⟨show s (ρ _) ∈ U by rw [hsz]; exact h0, hz⟩).1⟩
  have h1 := scDeriv_comp_apply' hR' (relOpen_univ' hU) hf'.isSc1 hg.isSc1 hm hz' ζ
  have h2 : levelMap (s ∘ ρ) 1 z = 0 := levelMap_eq_of_toBase_eq (by rw [map_zero]; exact hsz.symm)
  rw [h2] at h1
  refine ⟨_, h1.trans ?_⟩
  exact congrArg (fun T : E 0 →L[ℝ] E 0 => T ζ) (scDeriv_eq_of_eqOn_relOpen hR' ((hρ.of_subset hR'.isScDomain inter_subset_left).congr hR'.isScDomain fun y hy => (h y hy.1 (hm hy)).symm).isSc1 hρ.isSc1 Subset.rfl inter_subset_left (fun y hy => h y hy.1 (hm hy)) hz')

namespace UnionSetup

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U)

theorem toBase_chart_x : F.X.Sp.toBase 1 (levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)) = F.X.center := (a.S.A.X.PObj.toBase_levelLift F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) (levelVal_mem x)).trans (congrArg Subtype.val F.pt_center)

include G in
/-- **The derivative of the variation** is the derivative of the retraction. -/
theorem scDeriv_var_ins (u : F.X.Var 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 u = scDeriv F.X.retr.U F.X.retr (levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)) (F.X.ins 0 u) := by
  have hU := relOpen_univ' G.isOpen
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact G.zero_mem
  have h1 := scDeriv_add_const (V := F.X.Var) (F := F.X.Sp) G.isOpen G.zero_mem (F.X.center_smooth F.smooth_center) (F.X.ins.isScSmooth hU.isScDomain) u
  have hm : MapsTo (fun u => F.X.ins 0 u + F.X.center) U F.X.retr.U := fun u hu => (congrArg (· ∈ F.X.retr.U) (add_comm F.X.center (F.X.ins 0 u))).mp (G.var hu)
  have h2 := scDeriv_comp_apply' hU F.X.retr.relOpen h1.1.isSc1 F.X.retr.isScSmooth.isSc1 hm h0 u
  have h3 : levelMap (fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) 1 (0 : F.X.Var 1) = (levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)) := levelMap_eq_of_toBase_eq (by rw [toBase_chart_x, map_zero, map_zero, zero_add])
  have h4 : (F.X.retr ∘ fun u : F.X.Var 0 => F.X.ins 0 u + F.X.center) = F.X.var := funext fun u => congrArg F.X.retr (add_comm _ _)
  rw [h3, h4, h1.2, F.X.ins.scDeriv_eq hU.isScDomain h0] at h2
  exact h2.symm

include G in
/-- A point of the chart at the part is the restriction of the variation \(\sigma_k\) of the building. -/
theorem gb_sig_self {σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar} (hσ : ∀ k w, (F.𝔮 k).lam (σ k w) = w) (k : Fin 3) {y : (F.Xb k).Sp 0} (hy : y ∈ (F.Xb k).O) (hs : F.sig σ k y ∈ U) : F.gb k (F.sig σ k y) = y := by
  have h3 : F.X.center + F.X.ins 0 (F.sig σ k y) = (F.𝔮 k).put (σ k) y := (F.𝔮 k).center_add_sigOp F.S (F.S' k) (σ k) y
  have h4 : F.X.var (F.sig σ k y) = (F.𝔮 k).ext (σ k) F.S (F.S' k) y := congrArg F.X.retr h3
  have h1 : (F.𝔮 k).put (σ k) y ∈ F.X.retr.U := h3 ▸ G.var hs
  have h2 : (F.𝔮 k).res ((F.𝔮 k).ext (σ k) F.S (F.S' k) y) ∈ (F.Xb k).retr.U := h4 ▸ (G.varb k hs).2
  rw [gb_eq_rhob, h4]
  exact (F.𝔮 k).rho_ext (σ k) (hσ k) hy h1 h2

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **Every tangent vector at a part is the derivative of a variation of the building.** -/
theorem dgb_surjective_union (k : Fin 3) : Surjective ((partGerm G ha hF).dgb hyb k) := fun t => by
  choose σ hσ using fun k => F.exists_sig k
  obtain ⟨β, hβ⟩ := exists_chartVec_eq ((partGerm G ha hF).pointb hyb k) rfl t
  have hsrc := (F.Tb k).chart_source.symm.subset (F.tb k).mem
  obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model (F.Tb k).chart (F.Xb k).retr (fun p hp => ((F.Tb k).mem_chart_O.1 hp).choose) hsrc β
  have hz : (F.Xb k).Sp.toBase 1 (levelLift (F.Tb k).chart.φ 1 (a.S.A.X.PObj.levelVal 1 (F.xb k))) = (F.Xb k).center :=
    (a.S.A.X.PObj.toBase_levelLift (F.Tb k).chart.isChart hsrc (levelVal_mem (F.xb k))).trans (((partGerm G ha hF).gb_zero k).symm.trans ((F.𝔮 k).varb_zero F.S (F.S' k)))
  have hc : (F.Xb k).retr (F.Xb k).center = (F.Xb k).center := (F.Xb k).retr.apply_eq_self_of_mem_retract (F.Xb k).center_mem
  obtain ⟨w, hw⟩ := exists_scDeriv_eq (V := F.X.Var) (E := (F.Xb k).Sp) (F.Xb k).retr.relOpen (F.Xb k).retr.isScSmooth (isScSmooth_sig (σ := σ) k) G.isOpen (G.smooth_gb k) G.zero_mem (z := levelLift (F.Tb k).chart.φ 1 (a.S.A.X.PObj.levelVal 1 (F.xb k))) (hz.symm ▸ (F.Xb k).retr.retract_subset (F.Xb k).center_mem)
    ((congrArg (fun y => F.sig σ k ((F.Xb k).retr y)) hz).trans (by rw [hc, sig, sub_self, map_zero])) (fun y hy hs => gb_sig_self G hσ k ((F.Xb k).retr.mapsTo_retract hy) hs) ζ
  exact ⟨w, Subtype.ext (hw.trans (hζ.trans hβ))⟩

variable {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet}

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **Every tangent vector at the building is the derivative of a variation.** -/
theorem dg_surjective_union : Surjective ((partGerm G ha hF).dg hys) := fun t => by
  obtain ⟨β, hβ⟩ := exists_chartVec_eq ((partGerm G ha hF).point hys) rfl t
  obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model F.T.chart F.X.retr (fun p hp => (F.T.mem_chart_O.1 hp).choose) (F.T.chart_source.symm.subset F.t.mem) β
  refine ⟨(ζ.1.2, ζ.2), Subtype.ext ?_⟩
  have h2 : F.X.ins 0 (ζ.1.2, ζ.2) = ζ := Prod.ext (Prod.ext (funext fun m => (F.r_zero ζ m).symm) rfl) rfl
  exact (scDeriv_var_ins G _).trans ((congrArg (scDeriv F.X.retr.U F.X.retr (levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x))) h2).trans (hζ.trans hβ))

end UnionSetup

end SFT
