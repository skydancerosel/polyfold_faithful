import SFT.Building.BundleFunctor
import SFT.Building.BundleTransitionLocal
import SFT.Building.BuildingPolyfold

/-!
# The strong bundle `ℰ_J → 𝒮` over the polyfold of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 11.2, 11.3; HWZ, *Polyfold and Fredholm Theory*, §17.7; HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §3.6, Proposition 3.39 and Theorem 1.10; blueprint for the stable buildings, 14.5.

Let `𝒬` be the polyfold data of the full charts with a condition `𝒞` which holds for all small parameter sets (`HoldsForSmall`), for example of all full charts. The bundle `ℰ_J` is the space of the
isomorphism classes of pairs `(α, e)`, `e ∈ μ(α)`, for the functor `μ = formsFunctor δ`.

* **`CRChart`**: a full chart with `𝒞` and the data `CRData`; `CRChart.bundleChart`: the strong bundle `K → O` with the maps `Ψ̄` as a chart for the bundle of `μ`.
* **`CRChart.hasBundleTransitions`**: the transitions between these charts are local strong bundle isomorphisms.
* `CRChart.isCovering`: these charts cover the orbit space. So the bundle lies over the polyfold `𝒬` itself, and `𝒞` need not contain the condition that `CRData` exist.
* `bundleTop`, **`isOpenEmbedding_bundleTop`**, **`metrizable_bundleTop`**: the topology of `|ℰ_J|`; it is metrizable, and the maps `G\K → |ℰ_J|` are open embeddings.
* **`crBundle`**, `polyfold_crBundle`: the strong polyfold bundle `|ℰ_J| → |𝒮|`, over the polyfold structure of `𝒬`.

The theorems have the hypothesis `FibreTransitions`: `HasFibreMaps` for all charts, the sc-smoothness on the fibres of the transitions over the maps of 12.1. It is proved in
`BundleTransitionFibres.lean` (`ChartData.FormData.hasFibreMaps`). The data `𝒬` are given by `buildings_polyfoldData` in `TransitionMember.lean`. The result without hypotheses is `dbar_theorem` in
`BuildingTheorem.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open GroupoidStr (TransitionSet)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-- The data `CRData` exist for all small parameter sets. -/
theorem holdsForSmall_crData [CompactSpace Q] : HoldsForSmall fun X : ChartData δ => Nonempty X.CRData := fun X => X.exists_nhds_nonempty_crData

/-! ## 1. The charts -/

variable (δ 𝒞) in
/-- **The charts for the bundle**: a full chart `X` for which `𝒞` holds, with the data of a strong bundle and of the Cauchy–Riemann section. -/
structure CRChart where
  X : ChartData δ
  full : X.IsFull
  cond : 𝒞 X
  D : X.CRData

variable (δ 𝒞) in
/-- **The transitions of the fibres are sc-smooth**, for all charts with `𝒞`: the hypothesis on the transitions of the bundle. -/
def FibreTransitions : Prop := ∀ i j : CRChart δ 𝒞, i.D.HasFibreMaps j.D.toFormData

/-- The hypothesis in terms of the charts. -/
theorem fibreTransitions_of (h : ∀ (X X' : ChartData δ) (D : X.FormData) (D' : X'.FormData), X.IsFull → X'.IsFull → D.HasFibreMaps D') : FibreTransitions δ 𝒞 :=
  fun i j => h i.X j.X _ _ i.full j.full

variable [HasProperEmbedding E Q] (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

namespace CRChart

/-- The uniformizer of a chart. -/
def unif (i : CRChart δ 𝒞) : (buildingUniformizers δ 𝒞).Unif := ⟨i.X.uniformizer i.full, _, ChartData.uniformizer_isAt i.full i.X.centerPt, i.X, i.full, i.cond, rfl⟩

/-- The uniformizer as a member of the polyfold construction. -/
def pUnif (i : CRChart δ 𝒞) : 𝒬.construction.Unif := BasicConstruction.ofUnif 𝒬.metrizable_natTop i.unif

/-- **The strong bundle `K → O` over the chart, with the action of `G` and the maps `Ψ̄`**, as a chart for the bundle of the functor `μ`. -/
def bundleChart (i : CRChart δ 𝒞) : BundleChartOver (C := 𝒬.gct) (formsFunctor δ) (i.pUnif 𝒬).1 where
  K := i.D.Total
  p := i.D.proj
  addK x := i.D.fibAddCommGroup x
  modK x := i.D.fibModule x
  actK := i.D.action
  B := i.D.bundle
  isStrongBundleMap_smul g := i.D.isStrongBundleMap_smul g
  p_smul _ _ := rfl
  fiber x := i.D.formsCLE x
  obj_smul g k := by
    have h1 := i.D.toForms_smul (show i.X.Grp from g) (i.D.proj k) k rfl
    rw [← i.D.formsCLE_down (i.D.proj k) ⟨k, rfl⟩] at h1
    exact Sigma.ext rfl (heq_of_eq (ULift.ext _ _ (h1.symm.trans (i.D.formsCLE_down _ _).symm)))

instance (i : CRChart δ 𝒞) : TopologicalSpace (i.bundleChart 𝒬).K := (i.bundleChart 𝒬).topK

theorem obj_bundleChart (i : CRChart δ 𝒞) (k : i.D.Total) : (i.bundleChart 𝒬).obj (show (i.bundleChart 𝒬).K from k) = (formsFunctor δ).objMk (ChartData.obj (i.D.proj k)) (i.D.formsCLE (i.D.proj k) ⟨k, rfl⟩) := rfl

/-! ## 2. The transitions -/

omit 𝒬 in
/-- `μ(φ)` for a morphism `φ` with given ends. -/
theorem act_morIso {φ : (buildings δ).Mor} {a b : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src φ = a) (ht : (buildings δ).toGroupoidStr.tgt φ = b) (e : (formsFunctor δ).V a) :
    (formsFunctor δ).act φ ((formsFunctor δ).objMk a e) hs.symm = (formsFunctor δ).objMk b ((ChartData.morIso hs ht).actCLE e) := by
  subst hs; subst ht; rfl

omit 𝒬 in
/-- The action of a transition on the fibres, in terms of the forms along the buildings. -/
theorem act_formsCLE (i j : CRChart δ 𝒞) (b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full)) (k : i.D.Total) (k' : j.D.Total) (hk : i.D.proj k = ChartData.trSrc b)
    (hk' : j.D.proj k' = ChartData.trTgt b) (h : j.D.toForms (ChartData.trTgt b) ⟨k', hk'⟩ = (ChartData.trIso b).act 0 (i.D.toForms (ChartData.trSrc b) ⟨k, hk⟩)) :
    (formsFunctor δ).act b.mor ((formsFunctor δ).objMk (ChartData.obj (ChartData.trSrc b)) (i.D.formsCLE (ChartData.trSrc b) ⟨k, hk⟩)) b.src_mor.symm =
      (formsFunctor δ).objMk (ChartData.obj (ChartData.trTgt b)) (j.D.formsCLE (ChartData.trTgt b) ⟨k', hk'⟩) := by
  have h1 := act_morIso (δ := δ) b.src_mor b.tgt_mor (i.D.formsCLE (ChartData.trSrc b) ⟨k, hk⟩)
  refine h1.trans ?_
  have h2 : (ChartData.trIso b).actCLE (i.D.formsCLE (ChartData.trSrc b) ⟨k, hk⟩) = j.D.formsCLE (ChartData.trTgt b) ⟨k', hk'⟩ := by
    refine ULift.ext _ _ ?_
    rw [Building.Iso.actCLE_down, i.D.formsCLE_down, j.D.formsCLE_down]
    exact h.symm
  exact congrArg _ h2

/-- The action of a transition on the points of `K`. -/
theorem eq_trans (i j : CRChart δ 𝒞) (b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full)) (k : i.D.Total) (k' : j.D.Total) (hk : i.D.proj k = ChartData.trSrc b)
    (hk' : j.D.proj k' = ChartData.trTgt b) (h : j.D.toForms (ChartData.trTgt b) ⟨k', hk'⟩ = (ChartData.trIso b).act 0 (i.D.toForms (ChartData.trSrc b) ⟨k, hk⟩)) :
    k' = BundleChartOver.trans (i.bundleChart 𝒬) (j.bundleChart 𝒬) b k hk :=
  BundleChartOver.eq_trans_of (D := i.bundleChart 𝒬) (D' := j.bundleChart 𝒬) b k k' hk hk' (act_formsCLE i j b k k' hk hk' h)

/-- **The transitions of the bundle**, if the transitions of the fibres `HasFibreMaps` hold for the charts. -/
theorem hasBundleTransitions (H₃ : FibreTransitions δ 𝒞) : HasBundleTransitions fun i : CRChart δ 𝒞 => i.bundleChart 𝒬 := by
  intro i j a₀
  let a : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full) := a₀
  obtain ⟨S, hdS, hS, haS, h0, hs, ⟨g, hd⟩, hcs⟩ := 𝒬.T_germ (Ψ := i.unif) (Ψ' := j.unif) a
  have c := (buildingCS_iff i.unif.2 j.unif.2).1 hcs
  obtain ⟨V, V', Θ, hVS, haV, hl, hΘ⟩ := ChartData.FormData.exists_mbLocIso (H₃ i j) (H₃ j i) c hS hs hd haS
  have hNo := 𝒬.T.isOpen_image_map i.unif j.unif a ((show IsOpen V from hl.isOpen).inter (𝒬.T.isOpen_dom _ _ _)) inter_subset_right
  have hNo' : IsOpen (X := 𝒬.construction.Tr (i.pUnif 𝒬) (j.pUnif 𝒬)) (𝒬.T.map i.unif j.unif a '' (V ∩ 𝒬.T.dom i.unif j.unif a)) :=
    ((basicOf (buildingUniformizers δ 𝒞) 𝒬.T).isOpen_M_iff (F := 𝒬.T) rfl).2 hNo
  refine ⟨_, V, V', _, Θ, hNo', ⟨a.src, ⟨haV, 𝒬.T.mem_dom _ _ _⟩, h0⟩, hl, ?_⟩
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  have hsx := hs x (hVS hx)
  refine ⟨by rw [hsx]; exact hx, by rw [hsx], fun k hk => ?_⟩
  obtain ⟨hk', h2⟩ := hΘ x hx k hk
  exact eq_trans 𝒬 i j (𝒬.T.map i.unif j.unif a x) k (Θ k) hk hk' h2

omit 𝒬 in
/-- Every class contains a member of one of the charts. -/
theorem exists_chart [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (a : (buildings δ).Obj) : ∃ (i : CRChart δ 𝒞) (x : i.X.Space), (buildings δ).π (ChartData.obj x) = (buildings δ).π a := by
  obtain ⟨X, ⟨hX, h1, ⟨D⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart a.1
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  exact ⟨⟨X, hX, h1, D⟩, X.centerPt, (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨Φ.symm.trans e⟩⟩

theorem isCovering [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) : IsCovering fun i : CRChart δ 𝒞 => i.pUnif 𝒬 := fun a => by
  obtain ⟨i, x, h⟩ := exists_chart h𝒞 a
  exact ⟨i, x, h.symm⟩

theorem mem_F (i : CRChart δ 𝒞) (q : (i.pUnif 𝒬).1.O) : (i.pUnif 𝒬).1 ∈ 𝒬.construction.F ((i.pUnif 𝒬).1.obj q) :=
  ⟨ChartData.uniformizer_isAt i.full q, i.X, i.full, i.cond, rfl⟩

end CRChart

/-! ## 3. The strong bundle -/

section Bundle

variable [CompactSpace Q] (h𝒞 : HoldsForSmall 𝒞) (H₃ : FibreTransitions δ 𝒞)

/-- **The topology of `|ℰ_J|`**, the set of the isomorphism classes of pairs `(α, e)`: the finest one for which all the maps `K → |ℰ_J|`, `(p, ξ) ↦ [Ψ(p), Ψ̄(p, ξ)]`, are continuous. -/
@[reducible] def bundleTop : TopologicalSpace (formsFunctor δ).groupoid.OrbitSpace := topE (C := 𝒬.gct) fun i : CRChart δ 𝒞 => i.bundleChart 𝒬

include H₃ in
/-- **The maps `G\K → |ℰ_J|` are open embeddings.** -/
theorem isOpenEmbedding_bundleTop (i : CRChart δ 𝒞) : @IsOpenEmbedding _ _ _ (bundleTop 𝒬) (quotE (C := 𝒬.gct) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) i) :=
  isOpenEmbedding_quotE (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans i

include h𝒞 H₃ in
/-- **The topology is unique**: it is the only one for which all the maps `K → |ℰ_J|` are continuous and open. -/
theorem bundleTop_unique {𝒯 : TopologicalSpace (formsFunctor δ).groupoid.OrbitSpace}
    (h1 : ∀ i : CRChart δ 𝒞, @Continuous _ _ _ 𝒯 (mapE (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) i))
    (h2 : ∀ i : CRChart δ 𝒞, @IsOpenMap _ _ _ 𝒯 (mapE (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) i)) : 𝒯 = bundleTop 𝒬 :=
  topE_unique (CRChart.isCovering 𝒬 h𝒞) h1 h2

include h𝒞 H₃ in
/-- **`|ℰ_J|` is metrizable.** -/
theorem metrizable_bundleTop : @TopologicalSpace.MetrizableSpace _ (bundleTop 𝒬) :=
  metrizable_topE (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans (CRChart.isCovering 𝒬 h𝒞)

/-- The GCT of the pairs `(α, e)`, over that of the stable buildings. -/
def crBundleGCT := bundleGCT (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans (CRChart.isCovering 𝒬 h𝒞)

/-- **The strong bundle `ℰ_J → 𝒮`** (Theorems 11.2 and 11.3 of the Lectures): the strong polyfold bundle `|ℰ_J| → |𝒮|`, `[α, e] ↦ [α]`, given by the uniformizers `G ⋉ K → ℰ_J`. -/
def crBundle : StrongPolyfoldBundle (crBundleGCT 𝒬 h𝒞 H₃).proj.orbitMap :=
  bundleClass (C := 𝒬.gct) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans (CRChart.isCovering 𝒬 h𝒞) 𝒬.isZhou_isEffective.2.1
    𝒬.isZhou_isEffective.2.2.1 (CRChart.mem_F 𝒬)

/-- **It lies over the polyfold of stable buildings.** -/
theorem polyfold_crBundle : (crBundle 𝒬 h𝒞 H₃).polyfold = 𝒬.construction.polyfoldClass 𝒬.isZhou_isEffective.2.1 := polyfold_bundleClass _ _ _ _ _

end Bundle

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there is a chart as above at a building of height two. -/
theorem exists_crChart_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (i : CRChart δ fun _ => True), i.X.B.top = 1 := by
  obtain ⟨δ, X, h1, h2, ⟨D⟩⟩ := exists_crUniformizer_ellipsoid hb hirr
  exact ⟨δ, ⟨X, h1, trivial, D⟩, h2⟩

end SFT
