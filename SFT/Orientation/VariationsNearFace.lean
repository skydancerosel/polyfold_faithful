import SFT.Orientation.VariationsThin

/-!
# `1 + t R` near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

* `ChartData.eventually_const_le`: near the centre of a chart the constants of the plumbing are small.
* `CentreSetup.hasThinNecks`: at a building with one floor and without nodes they are different from `0`.
* **`eventually_near_injective`**: the compensation of the values at the anchors keeps the orientation class: `1 + t R` is injective for `0 ≤ t ≤ 1`, for all `p₀'` near the centre with `r_l ≠ 0`, whose maps off the discs and deformation parameters are those of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The constants of the necks near the centre -/

/-- **The constants of the plumbing are small near the centre** of the chart. -/
theorem ChartData.eventually_const_le (X' : ChartData δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 X'.center, ∀ c' x, ‖(frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p c')).c₀.at' x‖ ≤ ε := by
  refine eventually_all.2 fun c' => eventually_all.2 fun x => ?_
  have h1 : Tendsto (fun p : X'.Sp 0 => X'.𝓕.parO p c') (𝓝 X'.center) (𝓝 0) := (tendsto_pi_nhds.1 (BuildingFamily.tendsto_parO X'.v₀)) c'
  have h2 : Continuous fun o : (X'.𝓕.T.F c').O => (twoScale.1 : ℂ) ^ 2 * gluingConst (o.1.1 (nodeOf x)) :=
    continuous_const.mul (contDiff_gluingConst.continuous.comp ((continuous_apply (nodeOf x)).comp (continuous_fst.comp continuous_subtype_val)))
  have h3 := (h2.tendsto 0).comp h1
  have h4 : (twoScale.1 : ℂ) ^ 2 * gluingConst ((0 : (X'.𝓕.T.F c').O).1.1 (nodeOf x)) = 0 := by
    change (twoScale.1 : ℂ) ^ 2 * gluingConst 0 = 0
    rw [gluingConst_zero, mul_zero]
  rw [h4] at h3
  have h5 := h3.norm
  rw [norm_zero] at h5
  filter_upwards [h5.eventually (gt_mem_nhds hε)] with p hp
  have e : (frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p c')).c₀.at' x = (twoScale.1 : ℂ) ^ 2 * gluingConst ((X'.𝓕.parO p c').1.1 (nodeOf x)) := by
    refine (innerPar_val (short_exponential (X'.𝓕.T.F c') (X'.𝓕.parO p c')) (nodeOf x)).trans ?_
    rw [LocalFamily.c, GluingProfile.par_val]; rfl
  rw [e]; exact hp.le

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



include S in
/-- **The necks of `p₀'` are thin**: `y` has no nodes, so all constants of the plumbing are different from `0`. -/
theorem CentreSetup.hasThinNecks (C : Perturbation.Change S.T.i.X X' hp' Φ₀) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) {ε : ℝ}
    (hε : ∀ c' x, ‖(frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')).c₀.at' x‖ ≤ ε) : X'.HasThinNecks p₀' ε := by
  have := S.node; have := S.iface
  refine ⟨hv, h0, fun c' x => ⟨fun h => ?_, hε c' x⟩⟩
  obtain ⟨c, rfl⟩ := C.D.e.surjective c'
  exact Perturbation.Change.par_ne_zero_of_nodalPts (C.nodalPts_glued S.T.i.X.nodalPts_eq_empty c) (nodeOf x) (gluingConst_eq_zero_iff.1 ((frozenBase_at_eq_zero (short_exponential (X'.𝓕.T.F (C.D.e c))) (X'.𝓕.parO p₀' (C.D.e c))).1 h))

/-- **`1 + t R` is injective near the face.** Let `F` be a set of points with constraints on the trivial cylinders of `X'`. For all `p₀'` near the centre of `X'` whose maps off the discs and deformation parameters are those of the centre and whose parameters `r_l` are different from `0`: `1 + t R` is injective for `0 ≤ t ≤ 1`, `R` the compensation of the values at the anchors at the building `y ≅ Ψ'(p₀')`. The neighbourhood depends only on `X'` and `F`. -/
theorem eventually_near_injective (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) (F : Finset (NodedSurface.sigma X'.Y).S) (hF : F ⊆ X'.K.pts) (hFc : ∀ z ∈ F, X'.B.IsTrivialCyl z) :
    ∀ᶠ p₀' in 𝓝 X'.center, (∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) → p₀'.2 = 0 → (∀ l, p₀'.1.1 l ≠ 0) → ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
      [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S],
      ∀ {Z : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j Z V} {R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀'},
      IsAnchorMap 𝒱 C.glVar (S.glFree C F hF) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R → Z.Finite → C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} = Z ∪ range (S.glFree C F hF).pt → (∀ p, (S.glFree C F hF).pt p ∉ Z) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, v + t • R v = 0 → v = 0 := by
  obtain ⟨ε₀, hε, h⟩ := exists_thin_injective (a := a) (bp := bp) (𝔉 := 𝔉) X' h' hsp F hF hFc
  filter_upwards [X'.eventually_const_le hε] with p₀' hp hv h0 hr y₀ hy₀ S hp' Φ₀ C _ _ Z V _ _ _ _ 𝒱 R hR hZ hZ' hoff
  exact h S C hr (S.hasThinNecks C hv h0 hp) hR hZ hZ' hoff

end All

end SFT
