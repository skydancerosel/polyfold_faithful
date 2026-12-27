import SFT.Invariance.ConstSphereKernel
import SFT.Hamiltonian.IndexParts
import SFT.Perturbation.ProductPositionSelf

/-!
# Operators at a building with one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §15.3.

* **`SBLocalization.surjective_of_finrank_ker_le`**: an operator of `T(f, Λ)(x)` whose kernel has at most the dimension of the index is onto.
* `SBLocalization.fiberLin_eq_scDeriv`: at a zero of `f` the operator of `T(f, 0)(x)` is the derivative of the principal part of `f` along a germ.
* `TrivAt.exists_dVar_eq`: if the centre of the chart has one floor, every tangent vector is the derivative of a variation; `TrivAt.fiberLin_eq_scDeriv_sec`: the operator at a solution is the derivative of the section along the variation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

/-! ## 1. The index and the kernel -/

namespace Polyfold.SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

universe u

variable {A : SEP.{u}}

/-- **An operator whose kernel has at most the dimension of the index is onto.** -/
theorem surjective_of_finrank_ker_le {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (hxs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (d : LocalLinData A Λ x)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) {i : ℤ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) i) (hk : (finrank ℝ (LinearMap.ker L) : ℤ) ≤ i) : Surjective L := by
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  rw [linearization_eq hf d] at hL
  obtain ⟨j, hj, rfl⟩ := (mem_support_linSumIntr_iff hsecf d.rep.1 (fun j => (d.rep.2.1 j).1) d.sub d.mem L).1 hL
  let p : ChartPoint A.B (A.X.PObj.levelVal 1 x) := ⟨d.c, d.isChart, d.mem, levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x), A.X.PObj.toBase_levelLift d.c.isChart d.mem (levelVal_mem x)⟩
  have hM := subOp_mem_linSet hf.2 d.isOpen (d.rep.2.1 j) p d.sub hj.symm hxs hsec
  obtain ⟨hF, hidx⟩ := p.fredholmIndex_of_mem_linSet hf.2 hi hM
  set M := subOp hf.2.isScSmooth (d.rep.2.1 j) p d.sub hj.symm with hMdef
  set L := toIntr d.c d.mem (subDeriv d.c f (d.s j) (levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x))) with hLdef
  let R := d.c.isRetraction.baseRetraction d.c.relOpen
  have hR : R.retract = d.c.φ.model.O := d.c.base_retract
  have hzR : levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x) ∈ d.c.φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, p.toBase_z, hR]
    exact d.c.φ.mapsTo_model _ d.mem
  have hT : ∀ v, v ∈ tangentFiberModel d.c.isChart d.mem ↔ v ∈ p.T := fun v => by
    rw [mem_tangentFiberModel, ← hR, retractTangent_eq]
    exact R.mem_tangent_iff_mem_range hzR
  let e : A.X.PObj.tangentFiber x ≃ₗ[ℝ] ↥p.T := (tangentFiberLinearEquiv d.c.isChart d.mem).trans (LinearEquiv.ofEq _ _ (Submodule.ext hT))
  have he : ∀ α, d.c.fiberLin d.mem (L α) = (M (e α) : d.c.F 0) := fun α => fiberLin_toIntr_subDeriv hfs (d.rep.2.1 j) d.isChart d.sub d.mem hj.symm α
  have hk1 : LinearMap.ker L = (LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K)).comap e.toLinearMap := by
    ext α
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · intro h
      exact Subtype.ext ((he α).symm.trans (by rw [h, map_zero]; rfl))
    · intro h
      exact d.c.fiberLin_injective d.mem ((he α).trans ((congrArg Subtype.val h).trans (map_zero _).symm))
  have hk' : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K) := (LinearEquiv.ofEq _ _ hk1).trans (e.ofSubmodule' (LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K)))
  rw [hk'.finrank_eq] at hk
  refine (surjective_toIntr_subDeriv_iff hfs (d.rep.2.1 j) d.isChart d.sub d.mem hj.symm).2 ((surjective_subOp_iff hf.2.isScSmooth (d.rep.2.1 j) p d.sub hj.symm).1 ?_)
  have hc := hF.finite_coker
  have h1 : (finrank ℝ (↥p.K ⧸ LinearMap.range (M : ↥p.T →ₗ[ℝ] ↥p.K)) : ℤ) = 0 := by
    have h2 : (finrank ℝ (LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K)) : ℤ) - finrank ℝ (↥p.K ⧸ LinearMap.range (M : ↥p.T →ₗ[ℝ] ↥p.K)) = i := hidx
    omega
  have h3 := finrank_zero_iff.1 (Int.natCast_eq_zero.1 h1)
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h3)

/-- **The operator at a solution is the derivative of the principal part along a germ.** -/
theorem fiberLin_eq_scDeriv {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source)
    (h0 : f (A.X.PObj.levelVal 1 x) = fiberZero A.P (A.X.PObj.levelVal 1 x)) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f (zeroMultisection A) x).support)
    {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0U : (0 : V 0) ∈ U) {g : V 0 → c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : ∀ᶠ v in 𝓝 (0 : V 0), g v ∈ c.φ.model.O) (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x))
    {h : V 0 → c.F 0} (hh : IsScSmooth U h) (heq : ∀ᶠ v in 𝓝 (0 : V 0), c.principal f (g v) = h v) {v : V 0} {α : A.X.PObj.tangentFiber x} (hα : scDeriv U g 0 v = fiberCoord c.isChart hx α) :
    c.fiberLin hx (L α) = scDeriv U h 0 v := by
  obtain ⟨U', hU's, hU'o, h0'⟩ := _root_.mem_nhds_iff.1 (hgO.and (heq.and (hU.mem_nhds h0U)))
  have hU'U : U' ⊆ U := fun u hu => (hU's hu).2.2
  have hUd := (relOpen_univ hU'o).isScDomain
  have hs : IsScPlusSectionOn A (fiberZero A.P) univ := isScPlusSectionOn_fiberZero isOpen_univ
  obtain ⟨β, hβ, h1⟩ := scDeriv_along hU'o h0' hf.1.1 hs hc (subset_univ _) hx h0 (hg.of_subset hUd hU'U) (fun u hu => (hU's hu).1) hg0 v
  obtain rfl := (mem_support_linearization_zero_iff hf hc hx h0 L).1 hL
  have h2 : β = α := fiberCoord_injective hx (hβ.trans ((congrArg (fun L : V 0 →L[ℝ] c.φ.model.E 0 => L v) (scDeriv_shrink hU'o hU'U h0' hg.isSc1)).trans hα))
  rw [← h2, ← h1]
  have h3 := scDeriv_congr (F := c.F) hUd (hh.of_subset hUd hU'U).isSc1 (f' := fun u => c.principal f (g u) - c.principal (fiberZero A.P) (g u)) (fun u hu => by
    have h4 : c.principal (fiberZero A.P) (g u) = 0 := c.snd_fiberZero (c.φ.symm_mapsTo (hU's hu).1)
    exact (hU's hu).2.1.symm.trans (by dsimp only; rw [h4, sub_zero])) (show (0 : V 1) ∈ V.lvlSet U' 1 by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  exact (congrArg (fun L : V 0 →L[ℝ] c.F 0 => L v) h3).trans (congrArg (fun L : V 0 →L[ℝ] c.F 0 => L v) (scDeriv_shrink hU'o hU'U h0' hh.isSc1))

end Polyfold.SBLocalization

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle SFT.Filler Perturbation.Change
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The tangent vectors as variations -/

/-- **On one floor the derivative of the variations is the derivative of the retraction.** -/
theorem ChartData.dVar_eq (X : ChartData δ) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {c : X.Sp 1} (hc : X.Sp.toBase 1 c = X.center) (u : X.Var 0) : X.dVar u = scDeriv X.retr.U X.retr c (X.ins 0 u) := by
  have h0 := (relOpen_univ' X.isOpen_varDom).isScDomain
  have h1 : IsScSmooth (E := X.Var) (F := X.Sp) X.varDom (fun u => X.ins 0 u + X.center) :=
    IsScSmooth.comp h0 (isScDomain_univ _) (isScSmooth_add_const (X.center_smooth h) (isScDomain_univ _)) (X.ins.isScSmooth h0) (mapsTo_univ _ _)
  have h01 : (0 : X.Var 1) ∈ X.Var.lvlSet X.varDom 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact X.zero_mem_varDom
  have h2 : MapsTo (fun u => X.ins 0 u + X.center) X.varDom X.retr.U := fun u hu => by
    have h3 := add_comm X.center (X.ins 0 u)
    exact (congrArg (fun p => p ∈ X.retr.U) h3).mp hu
  have h3 : X.var = X.retr ∘ fun u => X.ins 0 u + X.center := funext fun u => congrArg X.retr (add_comm _ _)
  have h4 := scDeriv_comp_apply' (relOpen_univ' X.isOpen_varDom) X.retr.relOpen h1.isSc1 X.retr.isSc1 h2 h01 u
  have h5 := scDeriv_comp_apply' (relOpen_univ' X.isOpen_varDom) (relOpen_univ' isOpen_univ) (X.ins.isScSmooth h0).isSc1 (isScSmooth_add_const (X.center_smooth h) (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h01 u
  rw [GWMemoir.scDeriv_add_const_eq (isScDomain_univ _) (X.center_smooth h) (mem_univ _), ContinuousLinearMap.id_apply, X.ins.scDeriv_eq h0 h01] at h5
  have h6 : levelMap (fun u => X.ins 0 u + X.center) 1 (0 : X.Var 1) = c := levelMap_eq_of_toBase_eq (by rw [hc, map_zero, map_zero, zero_add])
  rw [h6] at h4
  rw [dVar, h3]
  have h7 : (fun u => X.ins 0 u + X.center) = (fun v => v + X.center) ∘ ⇑(X.ins 0) := rfl
  rw [← h7] at h5
  rw [← h5] at h4
  exact h4.symm

/-- The variations stay in an open part of the chart around the centre. -/
theorem ChartData.eventually_var_mem_space [HasProperEmbedding E Q] [CompactSpace Q] (X : ChartData δ) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {V : Set X.Space} (hV : IsOpen V) (hc : X.centerPt ∈ V) : ∀ᶠ u in 𝓝 (0 : X.Var 0), ∃ hp : X.var u ∈ X.O, (ULift.up ⟨X.var u, hp⟩ : X.Space) ∈ V := by
  have h1 : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (ULift.up ⟨p, hp⟩ : X.Space) ∈ V := (eventually_space (x := X.centerPt)).1 (hV.mem_nhds hc)
  have h2 : ContinuousAt X.var 0 := (X.isScSmooth_var h).isSc1.isSc0.continuousOn_base.continuousAt (X.isOpen_varDom.mem_nhds X.zero_mem_varDom)
  unfold ContinuousAt at h2
  rw [X.var_zero] at h2
  filter_upwards [ChartData.eventually_var_mem_O, h2.eventually h1] with u h3 h4
  exact ⟨h3, h4 h3⟩

/-- On one floor all vectors are derivatives of variations. -/
theorem ChartData.exists_ins_eq (X : ChartData δ) (ht : X.B.top = 0) (ζ : X.Sp 0) : ∃ u : X.Var 0, X.ins 0 u = ζ := by
  have hE : IsEmpty (Fin X.B.top) := by rw [ht]; infer_instance
  exact ⟨(ζ.1.2, ζ.2), Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩

namespace TrivAt

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {i : CRChart δ 𝒞} (t : TrivAt a i (a.S.A.X.PObj.levelVal 1 x))

theorem mem_source : a.S.A.X.PObj.levelVal 1 x ∈ t.toTriv.chart.φ.source := t.toTriv.chart_source.symm.subset t.mem

theorem chart_center : t.toTriv.chart.φ (a.S.A.X.PObj.levelVal 1 x) = i.X.center := congrArg (fun q : i.X.Space => q.down.1) t.center

/-- The tangent vector in the chart. -/
def coord (α : a.S.A.X.PObj.tangentFiber x) : i.X.Sp 0 := fiberCoord t.toTriv.chart.isChart t.mem_source α

/-- **If the centre has one floor, every tangent vector is the derivative of a variation.** -/
theorem exists_dVar_eq (ht : i.X.B.top = 0) (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (α : a.S.A.X.PObj.tangentFiber x) :
    ∃ u : i.X.Var 0, i.X.dVar u = t.coord α := by
  obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model t.toTriv.chart i.X.retr (fun p hp => (t.toTriv.mem_chart_O.1 hp).choose) t.mem_source α
  have hzc : i.X.Sp.toBase 1 (levelLift t.toTriv.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x)) = i.X.center := (a.S.A.X.PObj.toBase_levelLift t.toTriv.chart.isChart t.mem_source (levelVal_mem x)).trans t.chart_center
  obtain ⟨u, hu⟩ := i.X.exists_ins_eq ht ζ
  exact ⟨u, (i.X.dVar_eq h hzc u).trans ((congrArg (scDeriv i.X.retr.U i.X.retr _) hu).trans hζ)⟩

/-- **The operator at a solution is the derivative of the section along the variations.** -/
theorem fiberLin_eq_scDeriv_sec (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (h0 : a.F (a.S.A.X.PObj.levelVal 1 x) = fiberZero a.S.A.P (a.S.A.X.PObj.levelVal 1 x))
    {L : a.S.A.X.PObj.tangentFiber x →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization a.F (zeroMultisection a.S.A) x).support) {α : a.S.A.X.PObj.tangentFiber x} {u : i.X.Var 0} (hu : i.X.dVar u = t.coord α) :
    t.toTriv.chart.fiberLin t.mem_source (L α) = scDeriv (E := i.X.Var) (F := i.X.Fm) i.X.varDom (fun u => i.D.s (i.X.var u)) 0 u := by
  have hsm := i.X.isScSmooth_var h
  have hO := i.X.eventually_var_mem_space h t.iso.base.isOpen_target (t.center ▸ t.iso.base.mapsTo t.mem)
  exact fiberLin_eq_scDeriv hF t.toTriv.isChart_chart t.mem_source h0 hL (V := i.X.Var) i.X.isOpen_varDom i.X.zero_mem_varDom hsm (hO.mono fun u h1 => t.toTriv.mem_chart_O.2 h1) (i.X.var_zero.trans t.chart_center.symm) (h := fun u => i.D.s (i.X.var u)) (i.D.isScSmooth_var h) (hO.mono fun u h1 => t.toTriv.principal_chart ha hF.1.1.1 h1.choose h1.choose_spec) hu

end TrivAt

end SFT
