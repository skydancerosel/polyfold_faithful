import SFT.Perturbation.ProductPositionCylVarChart
import SFT.Perturbation.ProductPositionCylVarTransition

/-!
# The family of variations over the fields on a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

Let `X` be a chart at a building with a smooth centre `v₀`, and let `U` be the component of `x₀` in the domain, a trivial cylinder. A field `w ∈ ZSp 0` gives the maps `(id × R)(v₀ + w)` with values in `ℝ × Q`, which need not satisfy the constraints of the chart.

* `ChartData.famP w`: the parameter with this map, without gluing and with the deformation parameter `0`; `eventually_famP`: it satisfies `Left`.
* `Perturbation.Change.famV w = cutV (f (famP w))`, with the transition `f` of the chart to itself: the variation in the chart which on `U` is the reparametrized map, and the centre off `U`.
* `Change.eventually_famV`: for small `w` this is a point of the chart; **`Change.isScSmooth_famV`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

variable (X) in
/-- **The parameter with the map `(id × R)(v₀ + w)`**, without gluing. -/
def famP (w : (ZSp δ X.hB X.N) 0) : X.Sp 0 := ((0, 0, pushV X.𝓕.𝔅 X.R X.hB (X.v₀ + w)), 0)

/-- The values of the map of the centre. -/
theorem centre_mem_range {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 ∈ range X.L.emb := by
  have h5 : OffGlued X.𝓕.𝔅 X.center.1 y := fun j h0 => absurd ((pairGl_eq _ j).trans (BuildingFamily.glPar_zero _ _)) h0
  obtain ⟨k, hk⟩ : ∃ k : ∀ c, AlmostComplexStructure E2 (X.Y c).S, ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c) := ⟨_, X.𝓕.agrees_parO X.center⟩
  have h6 := glueAt_mem_range X.center_mem hk (mem_dom_of_offGlued (mem_glueDom X.center_mem) h5) hy
  rw [glueAt_eq_mapOf (mem_glueDom X.center_mem) (fun _ => rfl) _ h5 hy] at h6
  exact h6

theorem famP_zero : X.famP 0 = X.center := by
  have h : pushV X.𝓕.𝔅 X.R X.hB (X.v₀ + 0) = X.v₀ := by
    rw [add_zero]; exact pushV_eq_self X.𝓕.𝔅 X.R X.hB fun y hy => centre_mem_range hy
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl h)) rfl

/-- The map of `famP w`. -/
theorem uOf_famP (w : (ZSp δ X.hB X.N) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) :
    mapOf δ X.𝓕.𝔅 X.L X.hB (X.famP w).1.2.2 y = ((mapOf δ X.𝓕.𝔅 X.L X.hB (X.v₀ + w) y).1, X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB (X.v₀ + w) y).2) := mapOf_pushV X.𝓕.𝔅 X.R X.hB _ hy

/-- `w ↦ famP w` is sc-smooth. -/
theorem isScSmooth_famP (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := ZSp δ X.hB X.N) (F := X.Sp) univ X.famP := by
  have h1 : IsScSmooth (E := ZSp δ X.hB X.N) (F := ZSp δ X.hB X.N) univ (fun w => pushV X.𝓕.𝔅 X.R X.hB (w + X.v₀)) :=
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_pushV X.𝓕.𝔅 X.R X.hB) (isScSmooth_add_const h (isScDomain_univ _)) (mapsTo_univ _ _)
  let ι : ScOperator (ZSp δ X.hB X.N) X.Sp := (ScBanach.prodInlOp (GSp δ X.hB X.N) (ScBanach.const X.𝓕.DefPar)).comp ((ScBanach.prodInrOp (ScBanach.const (Fin X.B.top → ℝ)) ((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N))).comp
    (ScBanach.prodInrOp (ScBanach.const (FloorNode X.B → ℂ)) (ZSp δ X.hB X.N)))
  refine (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (ι.isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)).congr (isScDomain_univ _) fun w _ => ?_
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (congrArg (pushV X.𝓕.𝔅 X.R X.hB) (add_comm _ _)))) rfl

/-- **For small `w` the values lie in `ℝ × Q`.** -/
theorem eventually_famP : ∀ᶠ w in 𝓝 (0 : (ZSp δ X.hB X.N) 0), Perturbation.Left X (X.famP w) := by
  have h1 : IsOpen (SFT.tgtSet (δ := δ) X.𝓕.𝔅 X.L X.hB X.R.nhd) := isOpen_tgtSet X.𝓕.𝔅 X.hB X.R.isOpen_nhd X.R.range_subset
  have h2 : ContinuousAt (fun w : (ZSp δ X.hB X.N) 0 => X.v₀ + w) 0 := (continuous_const.add continuous_id).continuousAt
  have h3 : X.v₀ + 0 ∈ SFT.tgtSet (δ := δ) X.𝓕.𝔅 X.L X.hB X.R.nhd := by
    rw [add_zero]; exact fun y hy => X.R.range_subset (centre_mem_range hy)
  filter_upwards [h2.eventually (h1.mem_nhds h3)] with w hw
  refine ⟨fun _ => le_rfl, ?_⟩
  have h4 : tau X.hβ X.𝓕.𝔅 X.L X.hB (X.famP w).1 = (X.famP w).1 := tau_zero (fun _ => rfl) rfl
  have h5 : pushG X.𝓕.𝔅 X.R X.hB (X.famP w).1 = (X.famP w).1 := by
    refine Prod.ext rfl (Prod.ext rfl (pushV_eq_self X.𝓕.𝔅 X.R X.hB fun y hy => ?_))
    rw [uOf_famP w hy]
    exact X.R.mem_range _ (hw y hy)
  rw [tgt, h4, h5, h4]

/-- For small `w` the maps have values in `ℝ × Q`. -/
theorem eventually_famP_range : ∀ᶠ w in 𝓝 (0 : (ZSp δ X.hB X.N) 0), ∀ y ∉ X.B.punct, (mapOf δ X.𝓕.𝔅 X.L X.hB (X.famP w).1.2.2 y).2 ∈ range X.L.emb := by
  have h1 : IsOpen (SFT.tgtSet (δ := δ) X.𝓕.𝔅 X.L X.hB X.R.nhd) := isOpen_tgtSet X.𝓕.𝔅 X.hB X.R.isOpen_nhd X.R.range_subset
  have h2 : ContinuousAt (fun w : (ZSp δ X.hB X.N) 0 => X.v₀ + w) 0 := (continuous_const.add continuous_id).continuousAt
  have h3 : X.v₀ + 0 ∈ SFT.tgtSet (δ := δ) X.𝓕.𝔅 X.L X.hB X.R.nhd := by
    rw [add_zero]; exact fun y hy => X.R.range_subset (centre_mem_range hy)
  filter_upwards [h2.eventually (h1.mem_nhds h3)] with w hw y hy
  rw [uOf_famP w hy]
  exact X.R.mem_range _ (hw y hy)

end ChartData

namespace Perturbation.Change

attribute [local instance] marksFintype

variable {X : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (C : Change X X X.center_mem Φ₀) {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

/-- The parameters `r` remain `0` under the transition. -/
theorem f_r {p : X.Sp 0} (hp : p ∈ C.O) (hr : ∀ m, p.1.1 m = 0) (j : Fin X.B.top) : (C.f p).1.1 j = 0 := by
  rw [C.tr.r_eq p hp fun m => (hr m).ge]
  have h1 : ifaceMatch X.center.1.1 X.center.1.1 j = some j := ifaceMatch_eq_some_iff.2 ⟨rfl, rfl, rfl⟩
  exact (C.T.newR_eq_zero_iff (C.tr.sub hp) h1).2 (hr j)

/-- **The variation of the field `w` on `U`**, as a point of the space of variations. -/
def famV (w : (ZSp δ X.hB X.N) 0) : X.Var 0 := X.cutV ht hnat (C.f (X.famP w))

theorem famV_zero : C.famV ht hnat 0 = 0 := by rw [famV, ChartData.famP_zero, C.f_center, ChartData.cutV_center]

/-- The domain of `famV`. -/
def famDom : Set ((ZSp δ X.hB X.N) 0) := X.famP ⁻¹' C.O

theorem isOpen_famDom (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsOpen C.famDom := C.tr.isOpen.preimage (continuous_of_isScSmooth (ChartData.isScSmooth_famP h))

theorem zero_mem_famDom : (0 : (ZSp δ X.hB X.N) 0) ∈ C.famDom := by
  change X.famP 0 ∈ C.O
  rw [ChartData.famP_zero]; exact C.tr.mem

/-- **`famV` is sc-smooth.** -/
theorem isScSmooth_famV (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := ZSp δ X.hB X.N) (F := X.Var) C.famDom (C.famV ht hnat) := by
  have h0 := (relOpen_univ' (V := ZSp δ X.hB X.N) (C.isOpen_famDom h)).isScDomain
  have h1 := (ChartData.isScSmooth_famP h).of_subset h0 (subset_univ _)
  have h2 : IsScDomain X.Sp (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) :=
    IsRelOpenInQuadrant.isScDomain ⟨X.retr.relOpen.1, C.O, C.tr.isOpen, rfl⟩
  exact IsScSmooth.comp h0 (isScDomain_univ _) (ChartData.isScSmooth_cutV ht hnat h) (IsScSmooth.comp h0 h2 C.tr.smooth h1 fun w hw => ⟨hw, fun _ => le_rfl⟩) (mapsTo_univ _ _)

theorem tendsto_famP (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : Tendsto X.famP (𝓝 0) (𝓝 X.center) := by
  have h1 := (continuous_of_isScSmooth (ChartData.isScSmooth_famP h)).tendsto 0
  rwa [ChartData.famP_zero] at h1

/-- **For small `w` the variation is the point of the chart** with the map of `f(famP w)` on `U`, and the centre off `U`. -/
theorem eventually_famV (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : ∀ᶠ w in 𝓝 (0 : (ZSp δ X.hB X.N) 0), C.famV ht hnat w ∈ X.varDom ∧ X.var (C.famV ht hnat w) = X.cutP ht hnat (C.f (X.famP w)) ∧ X.cutP ht hnat (C.f (X.famP w)) ∈ X.O := by
  have h1 := ChartData.eventually_cutP_mem ht hnat h
  have h2 := eventually_nhdsWithin_iff.1 (C.tendsto_f_left.eventually h1)
  filter_upwards [(tendsto_famP h).eventually h2, (tendsto_famP h).eventually C.eventually_iso_left, ChartData.eventually_famP] with w a1 a2 a3
  obtain ⟨b1, -, -, b2, -⟩ := a2 a3
  obtain ⟨c1, c2, c3⟩ := a1 a3.1 b2 (C.f_r b1 fun _ => rfl)
  exact ⟨c1, c3, c2⟩

end Perturbation.Change

end SFT
