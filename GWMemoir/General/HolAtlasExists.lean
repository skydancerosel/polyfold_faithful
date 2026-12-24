import GWMemoir.General.SectionReading

/-!
# Existence of holomorphic atlases along a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66: the choice of the
holomorphic polar coordinates at the nodal points, of the finitely many holomorphic discs off the
nodes, and of the charts of `Q` over them.

* `scaledChart φ r S`: the holomorphic chart `r⁻¹ φ` on the open set `S ∩ dom φ`.
* `exists_scaled`: at a point `x` with `φ(x) = 0` and in every neighbourhood of `x` there is such a
  chart whose image contains the closed disc of radius `2`.
* **`HolAtlas.exists_extending`**: for a continuous `u`, given holomorphic coordinates at the nodal
  points and charts of `Q` over them (the same at the two points of a nodal pair), there is an atlas
  with these; the discs can be taken as small as one likes, and with prescribed charts of `Q`.
* **`HolAtlas.exists_of_nodal`**: for every choice of holomorphic coordinates `φ_x` at the nodal
  points and of charts of `Q` around the nodal values there is an atlas with the coordinates
  `r_x⁻¹ φ_x` on small neighbourhoods.
* **`HolAtlas.nonempty`**: every continuous map with equal values at nodal pairs has an atlas;
  **`exists_holAtlas_stableMap`**: so has every stable map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Scaled holomorphic charts -/

section Scale

variable (φ : OpenPartialHomeomorph X.S ℂ) (r : ℝ) (hr : 0 < r) (S : Set X.S) (hS : IsOpen S)

/-- The chart `r⁻¹ φ` on `S ∩ dom φ`. -/
def scaledChart : OpenPartialHomeomorph X.S ℂ :=
  (φ.restrOpen S hS).trans
    (Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr.ne')).toOpenPartialHomeomorph

variable {φ r S hr hS}

lemma scaledChart_apply (y : X.S) : scaledChart φ r hr S hS y = r⁻¹ • φ y := rfl

lemma scaledChart_symm (z : ℂ) : (scaledChart φ r hr S hS).symm z = φ.symm (r • z) := by
  change φ.symm ((r⁻¹)⁻¹ • z) = _
  rw [inv_inv]

lemma scaledChart_source : (scaledChart φ r hr S hS).source = φ.source ∩ S := by
  simp [scaledChart]

lemma mem_scaledChart_target {z : ℂ} : z ∈ (scaledChart φ r hr S hS).target ↔
    r • z ∈ φ.target ∧ φ.symm (r • z) ∈ S := by
  constructor
  · intro hz
    have h1 := (scaledChart φ r hr S hS).map_target hz
    have h2 := (scaledChart φ r hr S hS).right_inv hz
    rw [scaledChart_symm, scaledChart_source] at h1
    rw [scaledChart_symm, scaledChart_apply] at h2
    have h3 : φ (φ.symm (r • z)) = r • z := by
      conv_rhs => rw [← h2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact ⟨h3 ▸ φ.map_source h1.1, h1.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : φ.symm (r • z) ∈ (scaledChart φ r hr S hS).source := by
      rw [scaledChart_source]; exact ⟨φ.map_target h1, h2⟩
    have h4 := (scaledChart φ r hr S hS).map_source h3
    rwa [scaledChart_apply, φ.right_inv h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h4

theorem isHol_scaledChart (h : P1soHolChart X φ) :
    P1soHolChart X (scaledChart φ r hr S hS) := by
  set L : ℂ →L[ℝ] ℂ := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ with hL
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · rw [scaledChart_source] at hy
    exact L.contMDiff.contMDiffAt.comp y (h.smooth y hy.1)
  · have h1 := (mem_scaledChart_target.1 hz).1
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => r • z) z :=
      (contDiff_const_smul r).contMDiff.contMDiffAt
    refine (ContMDiffAt.comp z (h.smooth_symm _ h1) h2).congr_of_eventuallyEq
      (Eventually.of_forall fun w => scaledChart_symm w)
  · rw [scaledChart_source] at hy
    have h1 : X.areaMD (scaledChart φ r hr S hS) y = L.comp (X.areaMD φ y) := by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L (φ y) L := L.hasMFDerivAt
      exact (h2.comp y ((h.smooth y hy.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, h.holo y hy.1, hL,
      _root_.smul_apply, ContinuousLinearMap.id_apply]
    rw [mul_smul_comm]

/-- **Small coordinate discs**: at a point `x` with `φ(x) = 0`, for every neighbourhood `W`, the
chart `r⁻¹ φ` on `W° ∩ dom φ` contains the closed disc of radius `2` in its image, `r` small. -/
theorem exists_scaled {x : X.S} (hx : x ∈ φ.source) (hx0 : φ x = 0) {W : Set X.S} (hW : W ∈ 𝓝 x) :
    ∃ r₀ > 0, ∀ (r : ℝ) (hr : 0 < r), r ≤ r₀ →
      closedBall 0 2 ⊆ (scaledChart φ r hr (interior W) isOpen_interior).target := by
  have h0 : (0 : ℂ) ∈ φ.target := hx0 ▸ φ.map_source hx
  have h1 : φ.symm 0 = x := by rw [← hx0, φ.left_inv hx]
  have h2 : φ.target ∩ φ.symm ⁻¹' (interior W) ∈ 𝓝 (0 : ℂ) :=
    inter_mem (φ.open_target.mem_nhds h0) ((φ.continuousAt_symm h0).preimage_mem_nhds
      (by rw [h1]; exact interior_mem_nhds.2 hW))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨ε / 3, by positivity, fun r hr hrε z hz => mem_scaledChart_target.2 (hb ?_)⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
  have := mem_closedBall_zero_iff.1 hz
  nlinarith [norm_nonneg z]

end Scale

/-! ## 2. Atlases with given coordinates at the nodal points -/

namespace HolAtlas

/-- **Existence of an atlas with prescribed necks.**  `φ x` are holomorphic coordinates at the
nodal points and `κ x` charts of `Q` over them; `W y` are neighbourhoods and `κ' y` charts of `Q`
at the values `u(y)` for the points off the nodes: every disc lies in some `W y`, with the
chart `κ' y`. -/
theorem exists_extending (hu : Continuous u)
    (φ : nodalPts X → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ x, P1soHolChart X (φ x))
    (hφm : ∀ x : nodalPts X, x.1 ∈ (φ x).source) (hφ0 : ∀ x : nodalPts X, φ x x.1 = 0)
    (hφt : ∀ x, closedBall 0 1 ⊆ (φ x).target)
    (κ : nodalPts X → OpenPartialHomeomorph Q E)
    (hκ : ∀ x, κ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hκu : ∀ x, ∀ y ∈ (φ x).source, u y ∈ (κ x).source)
    (hκp : ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → κ x = κ y)
    (κ' : X.S → OpenPartialHomeomorph Q E)
    (hκ' : ∀ y ∉ nodalPts X, κ' y ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧ u y ∈ (κ' y).source)
    (W : X.S → Set X.S) (hW : ∀ y ∉ nodalPts X, W y ∈ 𝓝 y) :
    ∃ A : HolAtlas (E := E) X u, A.neck = φ ∧ A.neckQ = κ ∧
      ∀ i, ∃ y ∉ nodalPts X, A.discQ i = κ' y ∧ (A.disc i).source ⊆ W y := by
  classical
  have hNc : IsClosed (nodalPts X) := (finite_nodalPts X).isClosed
  -- the small discs around the nodal points
  set O : nodalPts X → Set X.S := fun x =>
    (φ x).source ∩ φ x ⁻¹' ball 0 (Real.exp (-2 * Real.pi))
  have hOo : ∀ x, IsOpen (O x) := fun x => (φ x).isOpen_inter_preimage isOpen_ball
  have hxO : ∀ x, x.1 ∈ O x := fun x =>
    ⟨hφm x, by rw [mem_preimage, hφ0]; exact mem_ball_self (Real.exp_pos _)⟩
  set K : Set X.S := (⋃ x, O x)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hOo).isClosed_compl.isCompact
  have hKN : ∀ z ∈ K, z ∉ nodalPts X := fun z hz hzN =>
    hz (mem_iUnion.2 ⟨⟨z, hzN⟩, hxO ⟨z, hzN⟩⟩)
  -- the discs away from the nodal points
  have hD : ∀ z ∈ K, ∃ ψ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X ψ ∧ z ∈ ψ.source ∧
      ψ z = 0 ∧ closedBall 0 2 ⊆ ψ.target ∧
      ψ.source ⊆ W z ∩ (u ⁻¹' (κ' z).source ∩ (nodalPts X)ᶜ) := by
    intro z hz
    obtain ⟨ψ, h1, h2, h3⟩ := p1so_exists_holChart X z
    have hV : W z ∩ (u ⁻¹' (κ' z).source ∩ (nodalPts X)ᶜ) ∈ 𝓝 z :=
      inter_mem (hW z (hKN z hz)) (inter_mem (hu.continuousAt.preimage_mem_nhds
        ((κ' z).open_source.mem_nhds (hκ' z (hKN z hz)).2)) (hNc.isOpen_compl.mem_nhds (hKN z hz)))
    obtain ⟨r, hr, h4⟩ := exists_scaled h2 h3 hV
    refine ⟨_, isHol_scaledChart h1, ?_, ?_, h4 r hr le_rfl, ?_⟩
    · rw [scaledChart_source]; exact ⟨h2, mem_interior_iff_mem_nhds.2 hV⟩
    · rw [scaledChart_apply, h3, smul_zero]
    · rw [scaledChart_source]; exact inter_subset_right.trans interior_subset
  choose ψ hψ hψm hψ0 hψt hψs using hD
  set U : K → Set X.S := fun z => (ψ z.1 z.2).source ∩ ψ z.1 z.2 ⁻¹' ball 0 1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun z => (ψ z.1 z.2).isOpen_inter_preimage isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hψm y hy, by
      rw [mem_preimage, hψ0]; exact mem_ball_self one_pos⟩)
  refine ⟨{
    ι := t
    disc := fun i => ψ i.1.1 i.1.2
    disc_hol := fun i => hψ _ _
    disc_target := fun i => hψt _ _
    disc_avoid := fun i => Set.disjoint_left.2 fun y hy => (hψs _ i.1.2 hy).2.2
    discQ := fun i => κ' i.1.1
    discQ_mem := fun i => (hκ' _ (hKN _ i.1.2)).1
    disc_image := fun i y hy => (hψs _ i.1.2 hy).2.1
    neck := φ
    neck_hol := hφ
    neck_mem := hφm
    neck_zero := hφ0
    neck_target := hφt
    neckQ := κ
    neckQ_mem := hκ
    neck_image := hκu
    neckQ_pair := hκp
    cover := fun y => ?_ }, rfl, rfl, fun i => ⟨i.1.1, hKN _ i.1.2, rfl,
      fun y hy => (hψs _ i.1.2 hy).1⟩⟩
  by_cases hy : y ∈ K
  · left
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨⟨z, hz⟩, hyz.1, (mem_ball_zero_iff.1 hyz.2).le⟩
  · right
    obtain ⟨x, hx⟩ := mem_iUnion.1 (not_not.1 hy)
    exact ⟨x, hx.1, (mem_ball_zero_iff.1 hx.2).le⟩

/-- **Existence of an atlas from holomorphic coordinates at the nodal points.**  For every choice of
holomorphic coordinates `φ x`, of charts `κ x` of `Q` around the nodal values (the same at a nodal
pair), and of neighbourhoods, there is an atlas whose necks are the scaled coordinates
`r_x⁻¹ φ x`, with `r_x` as small as one likes. -/
theorem exists_of_nodal (hu : Continuous u)
    (φ : nodalPts X → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ x, P1soHolChart X (φ x))
    (hφm : ∀ x : nodalPts X, x.1 ∈ (φ x).source) (hφ0 : ∀ x : nodalPts X, φ x x.1 = 0)
    (κ : nodalPts X → OpenPartialHomeomorph Q E)
    (hκ : ∀ x, κ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hκu : ∀ x : nodalPts X, u x.1 ∈ (κ x).source)
    (hκp : ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → κ x = κ y)
    (κ' : X.S → OpenPartialHomeomorph Q E)
    (hκ' : ∀ y ∉ nodalPts X, κ' y ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧ u y ∈ (κ' y).source)
    (W : X.S → Set X.S) (hW : ∀ y, W y ∈ 𝓝 y) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : HolAtlas (E := E) X u, A.neckQ = κ ∧
      (∀ x : nodalPts X, (A.neck x).source ⊆ (φ x).source ∩ W x.1 ∧
        ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ∀ y, A.neck x y = r⁻¹ • φ x y) ∧
      ∀ i, ∃ y ∉ nodalPts X, A.discQ i = κ' y ∧ (A.disc i).source ⊆ W y := by
  have hV : ∀ x : nodalPts X, W x.1 ∩ u ⁻¹' (κ x).source ∈ 𝓝 x.1 := fun x =>
    inter_mem (hW _) (hu.continuousAt.preimage_mem_nhds ((κ x).open_source.mem_nhds (hκu x)))
  choose r₀ hr₀ hr₀' using fun x => exists_scaled (hφm x) (hφ0 x) (hV x)
  have hr : ∀ x, 0 < min (r₀ x) ε := fun x => lt_min (hr₀ x) hε
  obtain ⟨A, h1, h2, h3⟩ := exists_extending hu
    (fun x => scaledChart (φ x) _ (hr x) _ (isOpen_interior (s := W x.1 ∩ u ⁻¹' (κ x).source)))
    (fun x => isHol_scaledChart (hφ x))
    (fun x => by rw [scaledChart_source]; exact ⟨hφm x, mem_interior_iff_mem_nhds.2 (hV x)⟩)
    (fun x => by rw [scaledChart_apply, hφ0, smul_zero])
    (fun x => (closedBall_subset_closedBall one_le_two).trans (hr₀' x _ (hr x) (min_le_left _ _)))
    κ hκ (fun x y hy => by rw [scaledChart_source] at hy; exact (interior_subset hy.2).2) hκp
    κ' hκ' W (fun y _ => hW y)
  refine ⟨A, h2, fun x => ⟨?_, _, hr x, min_le_right _ _, fun y => ?_⟩, h3⟩
  · rw [h1, scaledChart_source]
    exact fun y hy => ⟨hy.1, (interior_subset hy.2).1⟩
  · rw [h1, scaledChart_apply]

/-- **Every continuous map with equal values at the nodal pairs has an atlas**, with the discs and
the necks in given neighbourhoods, and all charts of `Q` standard charts at values of `u`. -/
theorem exists_subordinate (hu : Continuous u) (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (W : X.S → Set X.S) (hW : ∀ y, W y ∈ 𝓝 y) :
    ∃ A : HolAtlas (E := E) X u, (∀ x : nodalPts X, A.neckQ x = chartAt E (u x.1) ∧
        (A.neck x).source ⊆ W x.1) ∧
      ∀ i, ∃ y ∉ nodalPts X, A.discQ i = chartAt E (u y) ∧ (A.disc i).source ⊆ W y := by
  choose φ h1 h2 h3 using fun x : nodalPts X => p1so_exists_holChart X x.1
  obtain ⟨A, k1, k2, k3⟩ := exists_of_nodal (E := E) hu φ h1 h2 h3
    (fun x => chartAt E (u x.1)) (fun x => chartAt_mem _) (fun x => mem_chart_source E _)
    (fun x y hxy => by simp only [hn _ _ hxy]) (fun y => chartAt E (u y))
    (fun y _ => ⟨chartAt_mem _, mem_chart_source E _⟩) W hW one_pos
  exact ⟨A, fun x => ⟨by rw [k1], (k2 x).1.trans inter_subset_right⟩, k3⟩

/-- Every continuous map with equal values at the nodal pairs has an atlas. -/
theorem nonempty (hu : Continuous u) (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    Nonempty (HolAtlas (E := E) X u) :=
  let ⟨A, _⟩ := exists_subordinate (E := E) hu hn (fun _ => univ) (fun _ => univ_mem)
  ⟨A⟩

end HolAtlas

/-- **Every stable map has a holomorphic atlas** (memoir p. 66). -/
theorem exists_holAtlas_stableMap {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
    (α : StableMap om m k δ) : Nonempty (HolAtlas (E := E) α.dom α.u) :=
  HolAtlas.nonempty α.continuous α.matching

end GWMemoir.General
