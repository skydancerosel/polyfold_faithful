import GWMemoir.General.DeligneMumford
import GWMemoir.General.InvariantDisks
import GWMemoir.General.TargetCharts
import GWMemoir.General.ExponentialData
import GWMemoir.General.FiniteAutStableMap
import GWMemoir.General.GluedArea
import GWMemoir.General.HolAtlasExists

/-!
# Good data, I: the stabilization, the discs, the charts of `Q` and the slices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 62–66:
Definition 3.6 (1)–(4), (6), (7).

Let `α = (S, j, M, D, u)` be a stable map with a stabilization `Σ`, and `(S, j, M ∪ Σ, D)` the stable
noded surface with the unordered marked points `M ∪ Σ`; its automorphism group is `G*`.

* `stabSurface α Σ`: the marked surface `(S, j, M ∪ Σ, D)`; `stabAut`: the inclusion `G → G*`.
* `SmallDiskStructure.remark`: a small disk structure of `(S, j, D)` whose discs do not meet `M`, as
  one of `(S, j, M, D)`.
* **`eventually_preservesOrientation`**: `j(v)` induces the orientation of `j` for small `v`.
* `exists_invariant_charts_two`: coordinate discs of radius `2` about the points of a finite set,
  permuted by a finite group of automorphisms.
* **`GoodDiscs α`**: the data of Definition 3.6 (1)–(4), (6), (7).

The union of the discs `D_z`, `z ∈ Σ`, is invariant under `G`, and an element `g ∈ G*` maps `D_z` onto
`D_{g(z)}` whenever `z` and `g(z)` lie in `Σ`; since the marked points `M ∪ Σ` are not ordered, an
element of `G*` may exchange points of `Σ` and of `M`.  The memoir notes that invariance under `G` is
sufficient (p. 63).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. The orientation of `j(v)` -/

section Orientation

variable {m : ℕ} {X : NodalSurface m}

lemma areaJ_eq_inTangentCoordinates (x₀ : X.S) {p : X.S} (hp : p ∈ (chartAt E2 x₀).source) :
    X.areaJ x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₀ p := by
  have hp' : p ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := by rwa [extChartAt_source]
  rw [inTCL_apply hp, NodalSurface.areaJ, NodalSurface.areaT, NodalSurface.areaPt_extChartAt hp']
  rfl

/-- **For small `v` the structure `j(v)` induces the orientation of `j(0) = j`.** -/
theorem eventually_preservesOrientation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : W → AlmostComplexStructure E2 X.S} (h : SmoothJ j 0) (h0 : j 0 = X.j) :
    ∀ᶠ v in 𝓝 (0 : W), PreservesOrientation X (j v) := by
  -- near a point, in the chart at that point
  have key : ∀ x₀ : X.S, ∀ᶠ z : W × X.S in 𝓝 (0, x₀), z.2 ∈ (chartAt E2 x₀).source ∧
      (withJ X (j z.1)).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ z.2) =
        X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ z.2) := by
    intro x₀
    set F : W × X.S → ℝ := fun z =>
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (j z.1).J x₀ z.2 (areaE 0) 1
    have hF : ContinuousAt F (0, x₀) := by
      have h1 : ContinuousAt (fun z : W × X.S =>
          inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (j z.1).J x₀ z.2) (0, x₀) :=
        (h x₀).continuousAt
      have h2 := h1.clm_apply (continuousAt_const (y := areaE 0))
      exact ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.continuousAt.comp h2 :)
    have hx₀ := mem_chart_source E2 x₀
    have e1 : ∀ v, ∀ p ∈ (chartAt E2 x₀).source,
        (withJ X (j v)).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) = SignType.sign (F (v, p)) :=
      fun v p hp => by
        rw [NodalSurface.areaSgn, areaJ_eq_inTangentCoordinates (X := withJ X (j v)) x₀ hp]
    have e2 : ∀ p ∈ (chartAt E2 x₀).source,
        X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) = SignType.sign (F (0, p)) := fun p hp => by
      rw [NodalSurface.areaSgn, areaJ_eq_inTangentCoordinates (X := X) x₀ hp, ← h0]
    have hne : F (0, x₀) ≠ 0 := by
      have h1 := NodalSurface.areaJ_ne (X := X) (x₀ := x₀) (mem_extChartAt_target x₀)
      rw [areaJ_eq_inTangentCoordinates (X := X) x₀ hx₀, ← h0] at h1
      exact h1
    have hsg : ∀ᶠ z in 𝓝 ((0 : W), x₀), SignType.sign (F z) = SignType.sign (F (0, x₀)) := by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · filter_upwards [hF.eventually_lt continuousAt_const h1] with z hz
        rw [sign_neg hz, sign_neg h1]
      · filter_upwards [continuousAt_const.eventually_lt hF h1] with z hz
        rw [sign_pos hz, sign_pos h1]
    have hc : ContinuousAt (fun z : W × X.S => ((0 : W), z.2)) (0, x₀) := by fun_prop
    have hsg' : ∀ᶠ z : W × X.S in 𝓝 ((0 : W), x₀),
        SignType.sign (F (0, z.2)) = SignType.sign (F (0, x₀)) := hc.eventually hsg
    have hs : ∀ᶠ z in 𝓝 ((0 : W), x₀), z.2 ∈ (chartAt E2 x₀).source :=
      continuousAt_snd.preimage_mem_nhds ((chartAt E2 x₀).open_source.mem_nhds hx₀)
    filter_upwards [hsg, hsg', hs] with z h1 h2 h3
    exact ⟨h3, by rw [e1 _ _ h3, e2 _ h3, Prod.mk.eta, h1, h2]⟩
  have hall : ∀ᶠ v in 𝓝 (0 : W), ∀ p ∈ (univ : Set X.S), ∃ x₀, p ∈ (chartAt E2 x₀).source ∧
      (withJ X (j v)).areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) =
        X.areaSgn x₀ (extChartAt 𝓘(ℝ, E2) x₀ p) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    filter_upwards [key p] with z hz using ⟨p, hz⟩
  filter_upwards [hall] with v hv i y hy
  obtain ⟨x₀, h1, h2⟩ := hv (X.areaPt i y) (mem_univ _)
  have h1' : X.areaPt i y ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := by rwa [extChartAt_source]
  rw [NodalSurface.areaSgn_change (X := X) hy h1',
    NodalSurface.areaSgn_change (X := withJ X (j v)) hy h1']
  exact congrArg _ h2

end Orientation

/-! ## 2. Marked points and discs -/

section Discs

variable {m : ℕ} {X : NodalSurface m}

/-- **A small disk structure of `(S, j, D)`, whose discs do not meet `M`, is one of
`(S, j, M, D)`.** -/
def SmallDiskStructure.remark (𝒟 : SmallDiskStructure X.unmarked)
    (h : Disjoint 𝒟.union (range X.marked)) : SmallDiskStructure X where
  chart := 𝒟.chart
  hol x := ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  mem := 𝒟.mem
  zero := 𝒟.zero
  target := 𝒟.target
  disjoint := 𝒟.disjoint
  marked x i hi := by
    obtain ⟨z, hz, hzi⟩ := hi
    refine disjoint_left.1 h (SmallDiskStructure.mem_union.2 ⟨x, ?_⟩) (mem_range_self i)
    rw [← hzi]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    exact SmallDiskStructure.pt_mem_cdisk hz1 hz1

/-- A holomorphic chart of `(S, j, ∅, D)` is one of `(S, j, M, D)`. -/
lemma P1soHolChart_of_unmarked {φ : OpenPartialHomeomorph X.S ℂ}
    (h : P1soHolChart X.unmarked φ) : P1soHolChart X φ :=
  ⟨h.smooth, h.smooth_symm, h.holo⟩

/-- **Coordinate discs of radius `2` about the points of a finite set, permuted by a finite group.**
The domains of the coordinates lie in given neighbourhoods. -/
theorem exists_invariant_charts_two {P : Set X.S} (hPf : P.Finite) (G : Set (PermIso P))
    (hfin : G.Finite) (h1 : PermIso.refl P ∈ G) (hmul : ∀ g ∈ G, ∀ h ∈ G, g.trans h ∈ G)
    (hinv : ∀ g ∈ G, g.symm ∈ G) {N : P → Set X.S} (hN : ∀ x, N x ∈ 𝓝 x.1) :
    ∃ κ : P → OpenPartialHomeomorph X.S ℂ, (∀ x, P1soHolChart X (κ x) ∧ x.1 ∈ (κ x).source ∧
      κ x x.1 = 0 ∧ closedBall 0 2 ⊆ (κ x).target ∧ (κ x).source ⊆ N x) ∧
      ∀ g ∈ G, ∀ x, ∀ p ∈ (κ x).symm '' closedBall 0 2,
        g.1.φ p ∈ (κ (g.map x)).source ∧ ‖κ (g.map x) (g.1.φ p)‖ = ‖κ x p‖ := by
  obtain ⟨κ, h2, -, h3⟩ := exists_invariant_charts hPf G hfin h1 hmul hinv
    (N := fun x => interior (N x)) fun x => interior_mem_nhds.2 (hN x)
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  set κ' : P → OpenPartialHomeomorph X.S ℂ := fun x =>
    scaledChart (κ x) (1 / 2) hh (interior (N x)) isOpen_interior
  have hball : ∀ z ∈ closedBall (0 : ℂ) 2, (1 / 2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hh.le]
    linarith [mem_closedBall_zero_iff.1 hz]
  have htar : ∀ x, closedBall 0 2 ⊆ (κ' x).target := fun x z hz =>
    mem_scaledChart_target.2 ⟨(h2 x).2.2.2.1 (hball z hz),
      (h2 x).2.2.2.2 (mem_image_of_mem _ (hball z hz))⟩
  refine ⟨κ', fun x => ⟨isHol_scaledChart (h2 x).1, ?_, ?_, htar x, ?_⟩, fun g hg x p hp => ?_⟩
  · rw [scaledChart_source]
    refine ⟨(h2 x).2.1, (h2 x).2.2.2.2 ⟨0, mem_closedBall_self zero_le_one, ?_⟩⟩
    rw [← (h2 x).2.2.1, (κ x).left_inv (h2 x).2.1]
  · rw [scaledChart_apply, (h2 x).2.2.1, smul_zero]
  · rw [scaledChart_source]; exact inter_subset_right.trans interior_subset
  · obtain ⟨z, hz, rfl⟩ := hp
    have hz' := hball z hz
    rw [scaledChart_symm]
    obtain ⟨h4, h5⟩ := h3 g hg x _ (mem_image_of_mem _ hz')
    have h6 : ‖κ (g.map x) (g.1.φ ((κ x).symm ((1 / 2 : ℝ) • z)))‖ ≤ 1 := by
      refine (show _ = _ from h5).le.trans ?_
      rw [(κ x).right_inv ((h2 x).2.2.2.1 hz')]
      exact mem_closedBall_zero_iff.1 hz'
    refine ⟨?_, ?_⟩
    · rw [scaledChart_source]
      exact ⟨h4, (h2 (g.map x)).2.2.2.2 ⟨_, mem_closedBall_zero_iff.2 h6,
        (κ (g.map x)).left_inv h4⟩⟩
    · rw [scaledChart_apply, scaledChart_apply, norm_smul, norm_smul]
      exact congrArg _ h5

end Discs

/-! ## 3. The data -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

section Stab

variable {k : ℕ} {δ : ℝ} (α : StableMap om m k δ) (A : Set α.dom.S)

/-- **The noded surface `(S, j, M ∪ Σ, D)`**, with unordered marked points. -/
abbrev stabSurface : MarkedSurface Unit := MarkedSurface.ofUnordered α.dom (range α.dom.marked ∪ A)

lemma marks_stabSurface : (stabSurface α A).marks = range α.dom.marked ∪ A := iUnion_const _

variable {α A}

lemma IsPartialStabilization.finite_marks (h : IsPartialStabilization α A) :
    (range α.dom.marked ∪ A).Finite := (finite_range _).union h.finite

lemma admissible_stabSurface (h : IsPartialStabilization α A) : (stabSurface α A).Admissible :=
  MarkedSurface.admissible_ofUnordered α.dom h.finite_marks h.disjoint_nodalPts

lemma isStable_stabSurface (h : IsStabilization α A) : (stabSurface α A).IsStable := by
  refine MarkedSurface.isStable_of_components (admissible_stabSurface h.toIsPartialStabilization) ?_
  rw [marks_stabSurface]
  exact h.stable

/-- **The inclusion `G → G*`** (memoir p. 62). -/
def stabAut (h : IsPartialStabilization α A) : StableMap.Iso α α →* (stabSurface α A).Aut where
  toFun g := ⟨(h.toMarkedAut g).1, fun _ => (h.toMarkedAut g).2⟩
  map_one' := Subtype.ext (NodalSurface.Iso.ext fun _ => rfl)
  map_mul' f g := Subtype.ext (NodalSurface.Iso.ext fun _ => rfl)

lemma stabAut_apply (h : IsPartialStabilization α A) (g : StableMap.Iso α α) (x : α.dom.S) :
    (stabAut h g).1.φ x = g.φ.φ x := rfl

lemma stabAut_injective (h : IsPartialStabilization α A) : Injective (stabAut h) := fun f g hfg =>
  h.toMarkedAut_injective (Subtype.ext (congrArg (fun a => a.1) hfg))

lemma finite_sliceValues (h : IsPartialStabilization α A) : (sliceValues α A).Finite :=
  ((finite_nodalPts α.dom).union h.finite).image _

end Stab

/-- **Memoir Definition 3.6 (1)–(4), (6), (7)** for the stable map `α = (S, j, M, D, u)`. -/
structure GoodDiscs {δ₀ : ℝ} (α : StableMap om m 3 δ₀) where
  /-- (1) the stabilization `Σ` -/
  stabSet : Set α.dom.S
  stab : IsStabilization α stabSet
  /-- (1) the family `(a, v) ↦ (S_a, j(a, v), (M ∪ Σ)_a, D_a)`, `(a, v) ∈ O`, with its small disk
  structure and the action of `G*` -/
  family : LocalFamily (stabSurface α stabSet)
  /-- it is a good uniformizing family, for the exponential gluing profile -/
  uniformizing : IsUniformizing .exponential family
  /-- `j(v)` induces the orientation of `j` -/
  orient : ∀ v ∈ family.𝔡.V, PreservesOrientation α.dom (family.𝔡.j v)
  /-- (2), (4) the charts `ψ_w` and the slices `M_w` for `w ∈ u(|D| ∪ Σ)` -/
  T : TargetCharts α stabSet
  /-- (3) the metric, equal to the Euclidean metric of `ψ_w` over `R₄(w)` -/
  g : RiemMetric E Q
  flat : ∀ w ∈ sliceValues α stabSet, IsFlatOver g (T.chart w) 4
  /-- (3) the exponential map and the neighbourhood `Õ ⊂ TQ` -/
  L : LocalAddition E Q
  /-- over `R₄(w)` the exponential map is the addition in the chart `ψ_w` -/
  ex_eq : ∀ w ∈ sliceValues α stabSet, ∀ x : TangentBundle 𝓘(ℝ, E) Q, x.proj ∈ (T.chart w).source →
    ‖T.chart w x.proj‖ < 4 → L.ex x = chartAdd (T.chart w) x
  affine : ∀ w ∈ sliceValues α stabSet, L.IsAffineIn (T.chart w)
  /-- (1) coordinates `κ_z` centred at the points `z ∈ Σ` -/
  κ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ
  κ_hol : ∀ z ∈ stabSet, P1soHolChart α.dom (κ z)
  κ_mem : ∀ z ∈ stabSet, z ∈ (κ z).source
  κ_zero : ∀ z ∈ stabSet, κ z z = 0
  κ_target : ∀ z ∈ stabSet, closedBall 0 2 ⊆ (κ z).target
  κ_special : ∀ z ∈ stabSet, Disjoint (κ z).source α.dom.special
  κ_image : ∀ z ∈ stabSet, MapsTo α.u (κ z).source (T.chart (α.u z)).source
  /-- (1), (6) the radii of the discs `D_z = {|κ_z| ≤ r}` and of the concentric subdiscs
  `SD_z = {|κ_z| ≤ r'}` -/
  r : ℝ
  r' : ℝ
  r'_pos : 0 < r'
  r'_lt : r' < r
  r_le : r ≤ 1
  /-- (1) the discs are mutually disjoint -/
  disc_disjoint : stabSet.PairwiseDisjoint fun z => chartDisc (κ z) r
  disc_off : ∀ z ∈ stabSet, Disjoint (chartDisc (κ z) r) family.𝒟.union
  /-- (1), (6) the unions of the discs `D_z` and of the discs `SD_z` are invariant: an element
  `g ∈ G*` with `z, g(z) ∈ Σ` maps `{|κ_z| ≤ ρ}` into `{|κ_{g(z)}| ≤ ρ}`, `ρ ≤ r` -/
  disc_invariant : ∀ g : (stabSurface α stabSet).Aut, ∀ z ∈ stabSet, g.1.φ z ∈ stabSet →
    ∀ p ∈ chartDisc (κ z) r, g.1.φ p ∈ (κ (g.1.φ z)).source ∧ ‖κ (g.1.φ z) (g.1.φ p)‖ = ‖κ z p‖
  /-- (2) `u(D_x) ⊂ R₁(u(x))` -/
  nodal_image : ∀ x : nodalPts α.dom, MapsTo α.u (family.𝒟.chart x).source
    (chartBall (T.chart (α.u x.1)) 1)
  /-- the coordinate discs at different nodal points are separated -/
  nodal_sep : ∀ x y : nodalPts α.dom, y.1 ∈ (family.𝒟.chart x).source → y = x
  disc_image : ∀ z ∈ stabSet, MapsTo α.u (chartDisc (κ z) r) (chartBall (T.chart (α.u z)) 1)
  /-- (7) `u|D_z` is an embedding transversal to `M_{u(z)}`, which it meets only at `z` -/
  slice : ∀ z ∈ stabSet, IsSliceDisc T (κ z) z α.u r ∧
    ∀ y ∈ chartDisc (κ z) r, α.u y ∈ T.slice (α.u z) → y = z
  /-- (7), (8) the discs are so small that the maps which are `C¹`-close to `u` on `D_z` map `D_z`
  into `R₂(u(z))`, are embeddings of `D_z` transversal to `M_{u(z)}`, and meet `M_{u(z)}` in exactly
  one point of `D_z`, which lies in the interior of `SD_z` -/
  slice_near : ∃ ε > 0, ∀ z ∈ stabSet, ∀ v : α.dom.S → Q, IsCloseOn T (κ z) z v r ε →
    IsSliceDisc T (κ z) z v r ∧ MapsTo v (chartDisc (κ z) r) (chartBall (T.chart (α.u z)) 2) ∧
      ∃ y ∈ (κ z).symm '' ball 0 r', v y ∈ T.slice (α.u z) ∧
        ∀ y' ∈ chartDisc (κ z) r, v y' ∈ T.slice (α.u z) → y' = y

namespace GoodDiscs

variable {δ₀ : ℝ} {α : StableMap om m 3 δ₀} (G : GoodDiscs α)

/-- The small disk structure, for the surface `(S, j, M, D)` with its ordered marked points. -/
def 𝒟 : SmallDiskStructure α.dom := G.family.𝒟.remark
  (G.family.off_marks.mono_right (by rw [marks_stabSurface]; exact subset_union_left))

lemma union_𝒟 : G.𝒟.union = G.family.𝒟.union := rfl

/-- The chart of `Q` at the nodal value `u(x)`. -/
def ψ (x : nodalPts α.dom) : OpenPartialHomeomorph Q E := G.T.chart (α.u x.1)

/-- The inclusion `G → G*`. -/
def incl : StableMap.Iso α α →* (stabSurface α G.stabSet).Aut :=
  stabAut G.stab.toIsPartialStabilization

lemma incl_apply (h : StableMap.Iso α α) (x : α.dom.S) : (G.incl h).1.φ x = h.φ.φ x := rfl

/-- The union of the discs `D_x` is invariant under `G`. -/
lemma mapsDisks (h : StableMap.Iso α α) : MapsDisks h.φ G.𝒟 G.𝒟 := G.family.mapsDisks (G.incl h)

end GoodDiscs

end GWMemoir.General
