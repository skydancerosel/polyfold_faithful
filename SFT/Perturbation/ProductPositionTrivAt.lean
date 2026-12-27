import SFT.Perturbation.ProductPositionTrivChart
import SFT.Perturbation.ProductPositionGerm
import SFT.Perturbation.PieceLimitsTrivial
import SFT.Perturbation.EndBlindBuildings

/-!
# Trivializations by the compatible charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1 and §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 2.3.2.

* **`PieceSystem.exists_parts_area`**: compatible charts at a building and at all its pieces, with small discs: the areas of the parts of the glued buildings near the centre are the areas of the parts of the building at the centre (`ChartData.AreaNear`);
* `PreChart.Dom.exists_good`: neighbourhoods for which the chart is a chart of the bundle;
* `TrivAt a i x`: a trivialization of `A` near `x` by a given chart `i`, with `x` at the centre; **`exists_trivAt`**: it exists for every object over the building at the centre;
* `ChartTriv.degIndex_eq_top_iff`: the degeneracy index of `y` is the number of the interfaces of the centre if and only if all `r_m` are `0` at `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Compatible charts with small discs -/

/-- **Compatible charts at a building and at all its pieces**, with constant areas of the parts near the centre. -/
theorem PieceSystem.exists_parts_area [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)),
      D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∀ b, Nonempty ((𝔮 b).D'.Dom hβ) := by
  obtain ⟨V₀, hV₀, h1⟩ := PreChart.exists_dom hB
  obtain ⟨V₁, hV₁, ha⟩ := exists_areas_near hB
  choose V' hV' h1' using fun b => PreChart.exists_dom (𝔓.hC b)
  let U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => (V₀ z ∩ V₁ z) ∩ {x | ∀ b y, 𝔓.e b y = z → x ∈ 𝔓.e b '' V' b y}
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    refine inter_mem (inter_mem (hV₀ z) (hV₁ z)) (eventually_all.2 fun b => ?_)
    by_cases h : ∃ y, 𝔓.e b y = z
    · obtain ⟨y, rfl⟩ := h
      filter_upwards [(𝔓.hR b).emb.emb.isOpenMap.image_mem_nhds (hV' b y)] with x hx y' hy'
      rw [(𝔓.hR b).emb.injective hy']
      exact hx
    · exact Eventually.of_forall fun x y hy => absurd ⟨y, hy⟩ h
  obtain ⟨N, L, R, D, ρ, h2, h3, h4⟩ := 𝔓.exists_adapted hU
  choose D' hD' using fun b => D.exists_restr h2 (𝔓.hR b) (𝔓.agree b) (h4 b) D.hL
  refine ⟨N, L, R, D, ρ, fun b => ⟨𝔓.hR b, 𝔓.i b, 𝔓.agree b, 𝔓.part b, 𝔓.top b, fun y => (𝔓.not_cyl b y).2, D' b, hD' b, (hD' b).par.choose, (hD' b).par.choose_spec.choose, (hD' b).par.choose_spec.choose_spec.choose, (hD' b).par.choose_spec.choose_spec.choose_spec⟩, h2,
    h1 D (fun z hz => (h3 z hz).trans fun x hx => hx.1.1) hβ, fun S => ?_, fun b => h1' b (D' b) (fun y hy => ?_) hβ⟩
  · refine (ha D.𝓕 (fun z hz => (h3 z hz).trans fun x hx => hx.1.2) L hβ D.h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.isMember (X := D.chart S) hpO)
  · rintro _ ⟨w, hw, rfl⟩
    have h5 := (hD' b).disc y hy w hw
    obtain ⟨x, hx, h6⟩ := (h3 _ ((𝔓.hR b).mem_ends (𝔓.hC b) hy) ⟨w, hw, rfl⟩).2 b y rfl
    exact (𝔓.hR b).emb.injective (h6.trans h5.symm) ▸ hx

/-- **Neighbourhoods for which the chart is a chart of the bundle.** -/
theorem PreChart.Dom.exists_good [CompactSpace Q] {𝒞 : ChartData δ → Prop} (h𝒞 : HoldsForSmall 𝒞) {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
    {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) : ∃ S' : D.Dom hβ, (D.chart S').IsFull ∧ 𝒞 (D.chart S') ∧ Nonempty (D.chart S').CRData := by
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) (D.chart S)
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := (D.chart S).exists_isFull hW
  have h4 := h1 U a1 a2 a3 a4 h2
  exact ⟨⟨S.g, U, a1, a2, a3, fun p hp => S.near p (a4 hp), fun p hp => S.good p (a4 hp), fun p hp => S.building p (a4 hp)⟩, h3, h4.1, h4.2⟩

/-! ## 2. Trivializations centred at a point -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A trivialization of `A` near `x` by the chart `i`**, with `x` at the centre of the chart. -/
structure TrivAt (i : CRChart δ 𝒞) (x : a.S.A.Obj) where
  ψ : a.S.A.Obj → i.X.Space
  ψinv : i.X.Space → a.S.A.Obj
  Φ : a.S.A.W → i.D.Total
  Φinv : i.D.Total → a.S.A.W
  V : Set a.S.A.Obj
  V' : Set i.X.Space
  iso : a.S.A.B.IsLocalIso₂ i.D.bundle ψ ψinv Φ Φinv V V'
  mem : x ∈ V
  orbit : ∀ w, a.S.A.P w ∈ V → a.S.Γ (a.S.A.E.toEpGroupoid.π w) = (formsFunctor δ).groupoid.π ((i.bundleChart 𝒬).obj (show (i.bundleChart 𝒬).K from Φ w))
  center : ψ x = i.X.centerPt

variable {a}

/-- The trivialization. -/
abbrev TrivAt.toTriv {i : CRChart δ 𝒞} {x : a.S.A.Obj} (t : TrivAt a i x) : ChartTriv a x := ⟨i, t.ψ, t.ψinv, t.Φ, t.Φinv, t.V, t.V', t.iso, t.mem, t.orbit⟩

/-- **It exists for every object over the building at the centre of `i`.** -/
theorem exists_trivAt {i : CRChart δ 𝒞} {x : a.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (h : Rep a x α) (e : Building.Iso α (bld i.X.hB)) : Nonempty (TrivAt a i x) := by
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h2 : zcls a x = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h2, ⟨e'⟩⟩ := h
    exact h2.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e).trans Φ⟩)
  obtain ⟨T, rfl⟩ := exists_triv_of_mem h2
  refine ⟨⟨T.ψ, T.ψinv, T.Φ, T.Φinv, T.V, T.V', T.iso, T.mem, T.orbit, ?_⟩⟩
  obtain ⟨g, hg⟩ := clsAt_eq (h2.symm.trans (T.zcls_eq T.mem))
  rw [← hg]; exact smul_centerPt _ g

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x)

theorem degIndex_eq {y : a.S.A.Obj} (hy : y ∈ T.V) : a.S.A.X.PObj.degIndex y = T.i.X.polyfold.degIndex (T.ψ y) := proposition_2_4_4 T.iso.base hy

/-- **The degeneracy index is the number of the interfaces of the centre if and only if nothing is glued at the interfaces.** -/
theorem degIndex_eq_top_iff {y : a.S.A.Obj} (hy : y ∈ T.V) : a.S.A.X.PObj.degIndex y = T.i.X.B.top ↔ ∀ m, (T.pt y).1.1.1 m = 0 := by
  rw [T.degIndex_eq hy, T.i.X.polyfold_isTame.2]
  constructor
  · intro h m
    have h1 : (Finset.univ.filter fun m => (T.ψ y).down.1.1.1 m = 0) = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (h.trans (Fintype.card_fin _).symm)
    exact (Finset.mem_filter.1 (h1.symm.subset (Finset.mem_univ m))).2
  · intro h
    rw [Finset.filter_true_of_mem fun m _ => h m, Finset.card_univ, Fintype.card_fin]

end ChartTriv

/-- **An object at the centre of a chart is smooth**, if the building at the centre has all levels. -/
theorem TrivAt.mem_smoothSet {i : CRChart δ 𝒞} {x : a.S.A.Obj} (t : TrivAt a i x) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) : x ∈ a.S.A.X.PObj.smoothSet := by
  refine mem_iInter.2 fun m => ?_
  have h1 := t.iso.base.symm.isScSmoothOn.mapsTo_levelSet m ⟨t.iso.base.mapsTo t.mem, (congrArg (· ∈ i.X.polyfold.levelSet m) t.center).mpr (center_mem_levelSet (hl m))⟩
  rwa [t.iso.base.left_inv _ t.mem] at h1

end SFT
