import SFT.Orientation.VariationsNearFace
import SFT.Orientation.BreakConstraints

/-!
# The constraints and the variations at a building near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

* `CentreSetup.NearFaceCon`: the conditions under which the variations and the constants of the glued building are functions of those of the floors: transversality, the marked points, no holomorphic vector fields, and the compensation of the values at the anchors.
* **`eventually_nearFaceCon`**: they hold for all `p₀'` near the centre of the chart at the face with `r_l ≠ 0`, whose maps off the discs and deformation parameters are those of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



variable (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1))

/-! ## 1. The data at a point near the face -/

/-- **The conditions on the constraints and the variations at the glued building `y`.** The constraints `𝒦` which are kept are those at the points of `X'` which are not on trivial cylinders (`glCon`), the constraints `𝒦'` which are given up are those at the points on trivial cylinders, relative to the anchors of their floors in `X'` (`glFree`). -/
structure CentreSetup.NearFaceCon [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] : Prop where
  /-- the maps of `y` are transversal to the constraints which are kept -/
  trans : (S.glCon C hc X'.keptF_subset X'.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u
  /-- and to the others -/
  transFree : (S.glFree C X'.cylF X'.cylF_subset).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u
  finite : (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt).Finite
  /-- the marked points of the variations of the glued surface -/
  marked : C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} = S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt ∪ range (S.glFree C X'.cylF X'.cylF_subset).pt
  notMem : ∀ p, (S.glFree C X'.cylF X'.cylF_subset).pt p ∉ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt
  /-- the special points and the points which are kept stabilize `y` -/
  hol : holFields S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) = ⊥
  keptCyl : ∀ p, (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt p ∉ (S.glLevels C hc j).cyl
  freeCyl : ∀ p, (S.glFree C X'.cylF X'.cylF_subset).pt p ∉ (S.glLevels C hc j).cyl
  freeAnchor : ∀ p, ∀ x ∈ (S.glFree C X'.cylF X'.cylF_subset).Υ p, x ∉ (S.glLevels C hc j).cyl ∧ (S.glLevels C hc j).fl x = (S.glLevels C hc j).fl ((S.glFree C X'.cylF X'.cylF_subset).pt p)
  /-- **the compensation `R` of the values at the anchors exists, and `1 + t R` is injective for `0 ≤ t ≤ 1`** -/
  anchor : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V),
    ∃ R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀', IsAnchorMap 𝒱 C.glVar (S.glFree C X'.cylF X'.cylF_subset) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, v + t • R v = 0 → v = 0
  /-- the change of the difference of the levels of two floors is a linear function of the variation -/
  level : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V) (ju jv : Fin (X'.B.top + 1)),
    ∃ μ : NeckVars X'.𝓕 p₀' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ), IsLevelMap 𝒱 C.glVar (S.glLevels C hc ju) (S.glLevels C hc jv) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u μ

/-- **The conditions hold near the face.** Let `X'` be a chart whose centre is smooth, with deformations chosen component by component, and let each trivial cylinder of its centre meet a component which is not a trivial cylinder at an interface. For all `p₀'` near the centre with `r_l ≠ 0`, whose maps off the discs and deformation parameters are those of the centre, and every building `y ≅ Ψ'(p₀')` with one floor, without nodes and without trivial cylinders: the conditions `NearFaceCon` hold. The neighbourhood depends only on `X'`. -/
theorem eventually_nearFaceCon (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) (hs : X'.B.CylSeparated) :
    ∀ᶠ p₀' in 𝓝 X'.center, (∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) → p₀'.2 = 0 → (∀ l, p₀'.1.1 l ≠ 0) → ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
      (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1)) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S], S.NearFaceCon C hc j := by
  classical
  filter_upwards [eventually_near_injective (a := a) (bp := bp) (𝔉 := 𝔉) X' h' hsp X'.cylF X'.cylF_subset fun z hz => (Finset.mem_filter.1 hz).2] with p₀' hp hv h0 hr y₀ hy₀ S hp' Φ₀ C hc j _ _
  have a1 : (S.glCon C hc X'.keptF_subset X'.lev_keptF j).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u := fun z => S.bijective_glConL C hr hv h0 h' (X'.keptF_subset z.2)
  have a2 := S.glFree_isTransversal C X'.cylF_subset hr hv h0 h'
  have a3 : (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt).Finite := S.T.i.X.finite_specialPts.union (finite_range _)
  have a4 := S.glVar_marked_split C X'.pts_eq_keptF_union
  have a5 := S.glPoint_notMem C X'.keptF_subset X'.cylF_subset X'.disjoint_keptF_cylF
  have a6 := S.holFields_glCon C hs hr
  refine ⟨a1, a2, a3, a4, a5, a6, fun p => S.notMem_glLevels_cyl C hc j _, fun p => (S.glFree_anchor C hc X'.cylF_subset j p).1, fun p => (S.glFree_anchor C hc X'.cylF_subset j p).2, fun {V} _ _ _ _ 𝒱 => ?_, fun {V} _ _ _ _ 𝒱 ju jv => exists_levelMap (𝒦' := S.glFree C X'.cylF X'.cylF_subset) _ _ a3 a4 a5 a6⟩
  obtain ⟨R, hR⟩ := exists_anchorMap (𝒱 := 𝒱) (𝒱' := C.glVar) (𝒦' := S.glFree C X'.cylF X'.cylF_subset) (Φ := emC S.T.i.X.L) (a := S.T.i.X.B.a) (u := S.T.i.X.B.u) a3 a4 a5 a6 a2
  exact ⟨R, hR, hp hv h0 hr S C hR a3 a4 a5⟩

end All

end SFT
