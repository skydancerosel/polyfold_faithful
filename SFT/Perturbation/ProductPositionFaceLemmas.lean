import SFT.Perturbation.ProductPositionTrivAt
import SFT.Perturbation.ProductPositionRestrValue
import Polyfold.Chapter18.GoodPositionIntrinsic

/-!
# Lemmas for the variations of a building together with its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 2.5.8.

* `mem_minimalSubspaceWith_of_neg_mem`: a direction `v` with `v, -v ∈ C` lies in the reduced space of every presentation of the partial quadrant `C`;
* `mem_range_scDeriv_of_model`: the tangent vectors in a chart lie in the image of the derivative of every retraction onto a set which contains the model;
* **`ChartData.exists_cylMaps`**: the values of forms at the points of the trivial cylinders, for a building which is the centre of a chart, with their behaviour along the variations;
* `PreChart.Part.disjoint_image`: for `r = 0` the images of disjoint parts in the glued building are disjoint.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Reduced directions and tangent vectors -/

/-- A direction `v` with `v ∈ C` and `-v ∈ C` lies in the reduced space at every point, for every presentation of `C`. -/
theorem mem_minimalSubspaceWith_of_neg_mem {F W : ScBanach} {k : ℕ} (T : ScIso F ((ScBanach.const (Fin k → ℝ)).prod W)) {C : Set (F 0)} (hC : C = T 0 ⁻¹' quadrant k W 0) {v : F 0} (h : v ∈ C) (h' : -v ∈ C) (x : F 0) : v ∈ minimalSubspaceWith T x := by
  rw [mem_minimalSubspaceWith]
  intro i _
  rw [hC] at h h'
  have h1 : 0 ≤ (T 0 v).1 i := h i
  have h2 : 0 ≤ (T 0 (-v)).1 i := h' i
  rw [map_neg] at h2
  exact le_antisymm (neg_nonneg.1 h2) h1

section Model

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- **Tangent vectors in a chart lie in the image of `Dr`**, for every retraction `r` whose image contains the model of the chart. -/
theorem mem_range_scDeriv_of_model (c : StrongBundleChart PX P) {C : Set (c.φ.model.E 0)} (R : ScRetraction c.φ.model.E C) (hO : c.φ.model.O ⊆ R.retract) {x : PX.Level 1} (hx : PX.levelVal 1 x ∈ c.φ.source) (α : PX.tangentFiber x) :
    fiberCoord c.isChart hx α ∈ range (scDeriv R.U R (levelLift c.φ 1 (PX.levelVal 1 x))) := by
  obtain ⟨w, hw⟩ := c.fiberCoord_mem_rangeS hx α
  have hxO : c.φ (PX.levelVal 1 x) ∈ r c.R '' c.U := c.r_image.symm.subset (c.φ.target_eq.subset (c.φ.toPartialEquiv.map_source hx))
  have hxU : levelLift c.φ 1 (PX.levelVal 1 x) ∈ c.φ.model.E.lvlSet c.U 1 := by
    rw [ScBanach.mem_lvlSet, PX.toBase_levelLift c.isChart hx (levelVal_mem x)]
    exact StrongRetr.mem_U_of_mem_O c.isRetraction hxO
  have h0 : MapsTo (r c.R) c.U c.φ.model.O := fun u hu => c.r_image.subset (mem_image_of_mem _ hu)
  have hr : IsSc1 c.U (r c.R) := (r_isScSmooth c.relOpen c.isRetraction).isSc1
  have h1 := scDeriv_comp_apply' c.relOpen R.relOpen hr R.isScSmooth.isSc1 (fun u hu => R.retract_subset (hO (h0 hu))) hxU w
  have h2 : levelMap (r c.R) 1 (levelLift c.φ 1 (PX.levelVal 1 x)) = levelLift c.φ 1 (PX.levelVal 1 x) := by
    apply c.φ.model.E.toBase_injective 1
    rw [hr.isSc0.toBase_levelMap hxU, PX.toBase_levelLift c.isChart hx (levelVal_mem x)]
    exact StrongRetr.r_eq_self c.isRetraction hxO
  have h3 := Polyfold.scDeriv_congr c.relOpen.isScDomain hr (f' := R ∘ r c.R) (fun u hu => (R.apply_eq_self_of_mem_retract (hO (h0 hu))).symm) hxU
  rw [h3, h2] at h1
  exact ⟨_, h1.trans hw⟩

end Model

/-- Constant bounded linear maps are sc-smooth in `(u, ξ)`. -/
theorem isScSmooth_const_clm {V F : ScBanach} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (Λ : F 0 →L[ℝ] G) {U : Set (V 0)} (hU : IsOpen U) :
    IsScSmooth (E := V.prod F) (F := ScBanach.const G) (U ×ˢ (univ : Set (F 0))) fun p => Λ p.2 :=
  (IsScSmooth.comp ((relOpen_univ' hU).prod_univ F).isScDomain (isScDomain_univ _) (ScOperator.isScSmooth (E := F) (F := ScBanach.const G) ⟨fun m => Λ.comp (F.toBase m), fun _ _ => rfl⟩ (isScDomain_univ _)) ((ScBanach.prodSndOp V F).isScSmooth ((relOpen_univ' hU).prod_univ F).isScDomain) (mapsTo_univ _ _) :)

/-! ## 2. The values on the trivial cylinders -/

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The values of the forms at the points of the trivial cylinders** of a building `Ψ(p)`, `p` the centre of the chart: bounded linear maps `Λ_z` on the forms before gluing such that

* `Λ_z ξ = 0` for the `ξ` over the points with `r = 0` whose form vanishes on the trivial cylinders;
* `Λ_z ξ` is the value of the form of `ξ` at `z`, for `ξ` over the centre;
* if `Ψ(p)` is holomorphic on its trivial cylinders, the derivative of the section along every variation has under the `Λ_z` the values of a form over `Ψ(p)`;
* for every datum on a trivial cylinder there is a variation which does not change the parts without trivial cylinders and for which these values are the ones of the datum. -/
theorem ChartData.exists_cylMaps {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (S : D.Dom hβ) (K : (D.chart S).CRData) (hs : (D.chart S).v₀ ∈ (ZSp δ (D.chart S).hB (D.chart S).N).smooth) (p : (D.chart S).O) (hpc : p = ⟨(D.chart S).center, (D.chart S).center_mem⟩) :
    ∃ Λ : CylPt ((D.chart S).glued p.1 p.2) → (D.chart S).Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ),
      (∀ q : (D.chart S).O, (∀ m, q.1.1.1 m = 0) → (∀ y, B.IsTrivialCyl y → ((D.chart S).glued q.1 q.2).data.IsTrivialCyl (ChartData.pr (X := D.chart S) q.1 y)) → ∀ ξ : (D.chart S).Fm.levelSub (K.model.fib q) 0,
        (∀ z, ((D.chart S).glued q.1 q.2).data.IsTrivialCyl z → (K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0) ∧
      (∀ (ξ : (D.chart S).Fm.levelSub (K.model.fib p) 0) z, Λ z ξ.1 = hatV E Φ (((D.chart S).glued p.1 p.2).data.u z.1) ∘L (K.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ξ).1 z.1) ∧
      ((∀ z, ((D.chart S).glued p.1 p.2).data.IsTrivialCyl z → ((D.chart S).glued p.1 p.2).crSection δ z = 0) → ∀ v : (D.chart S).Var 0, ∃ e₁ : ((D.chart S).glued p.1 p.2).mu δ 0,
        ∀ z, Λ z (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Fm) (D.chart S).varDom (fun u => K.s ((D.chart S).var u)) 0 v) = hatV E Φ (((D.chart S).glued p.1 p.2).data.u z.1) ∘L e₁.1 z.1) ∧
      (S.OntoCyl K 𝒜 → ∀ d : CylDatum ((D.chart S).glued p.1 p.2) 𝒜, ∃ v : (D.chart S).Var 0,
        (∀ (I' : Type) (_ : Fintype I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (hC : C.IsBuilding 3 (δ.δ 0).δ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (𝔮 : D.Part hC ε) (S' : 𝔮.D'.Dom hβ),
          scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') 0 v = 0) ∧
        d.IsValue fun z => Λ z (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Fm) (D.chart S).varDom (fun u => K.s ((D.chart S).var u)) 0 v)) := by
  subst hpc
  obtain ⟨Λ, h1, h2, h3⟩ := ChartData.exists_cylEval (X := D.chart S) K.proper Φ
  refine ⟨Λ, fun q hr ht ξ hξ => h1 K.toFormData q.1 q.2 hr ht ξ hξ, fun ξ z => h2 K.toFormData ξ z, fun h0 v => ?_, fun hO d => ?_⟩
  · obtain ⟨e₁, he⟩ := K.exists_cylValue hs h0 v
    refine ⟨e₁, fun z => ?_⟩
    by_cases hz : z.1 ∈ (((D.chart S).glued (D.chart S).center (D.chart S).center_mem).ends δ).pts
    · rw [(h3 K v _ he z).2 hz, e₁.2.1.zero _ hz]
      exact (ContinuousLinearMap.comp_zero _).symm
    · exact (h3 K v _ he z).1 hz
  · obtain ⟨v, hv, e, he, hd⟩ := hO d
    exact ⟨v, hv, hd.of_off (fun z hz => (h3 K v e he z).1 hz) fun z hz => (h3 K v e he z).2 hz⟩

/-! ## 3. The images of the parts in a glued building -/

namespace PreChart.Part

variable {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)

include 𝔮 in
/-- For `r = 0` the part is saturated under the gluing. -/
theorem gluePart {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hr : ∀ m, x.1 m = 0) : GluePart (gluePar x) (range e) := ⟨𝔮.part.clopen, fun z z' h h0 hz => by
  obtain ⟨y, rfl⟩ := hz
  have h1 : hatPar x ⟨_, h⟩ ≠ 0 := fun h1 => h0 ((gluePar_at_nodes hx h).trans (by
    change glPar x _ = 0 at h1
    rw [h1, gluingConst_zero]))
  obtain ⟨y', hy'⟩ := 𝔮.closed_of_ne hx hr ⟨_, h⟩ h1 y (Sym2.mem_mk_left _ _)
  exact ⟨y', Sym2.congr_right.1 hy'⟩⟩

variable (S : D.Dom hβ)

include 𝔮 in
/-- **For `r = 0` the images of disjoint parts are disjoint.** -/
theorem disjoint_image {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) {W : Set (NodedSurface.sigma Y).S} (hW : Disjoint (range e) W) :
    Disjoint (ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) (ChartData.pr (X := D.chart S) p '' (W ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1))) := by
  rw [disjoint_left]
  rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩ ⟨y', ⟨h3, h4⟩, h5⟩
  exact disjoint_left.1 hW (mem_of_proj_eq hB (D.𝓕.agrees_parO p) (𝔮.gluePart (ChartData.mem_glueDom (X := D.chart S) hp) hr) h2 h4 h5.symm h1) h3

end PreChart.Part

end SFT
