import SFT.Filler.LocalAddition
import SFT.Fredholm.OrbitTube
import SFT.Building.BuildingLinearized

/-!
# Maps near a building in terms of sections along it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 11.1; *Polyfold and SFT Notes II* (arXiv 1808.04939),
Theorem 3.20 and Section 3.8.

`ũ₀ = (a, u) : S → ℝ × Q` is a map which is asymptotic to cylinders over periodic orbits at the points of `W.Γ`, with nodal pairs `W.D`; `Φ : Q → ℝ^ι` is a proper embedding. At every point
`x` with a weight, and at finitely many further points, a chart `κ_x` of `Q` is given whose domain contains the limit of `u` at `x`: a tube of the orbit, a chart at the nodal value, or, at a
further point, a chart in which a given submanifold is linear. The two points of a node have the same chart. `P` is the set of all these points.

* `eventually_mem_of_cylEnd`, `eventually_mem_of_endRep`: `u` is in a compact part of the domain near `x`.
* **`SectionChart`**: smooth maps `e_y : (b, w) ↦ (a(y) + b, F(χ(y), Φ(u(y)), w))`, so that `F(χ(y), Φ(u(y)), DΦ v) = Φ(κ_x⁻¹(κ_x(u(y)) + Dκ_x v))` for `y` near `x`. The domains of the `κ_x` may overlap in
  `Q`; the map depends on the point `y`, and not only on `u(y)`.
* `SectionChart.map_zero`, **`fderiv_map`**: the value `ũ₀(y)` at `0` and the derivative `id` on the fibre of `ũ₀^* T(ℝ × Q)`; `map_shift`: invariance under `ℝ`; **`contMDiffAt_map`**;
  **`map_near`**: the form near the points with weights.
* **`exists_ball`**, **`exists_inverse`**: values in `ℝ × Q` for small `w`, uniformly on `S`, and a smooth inverse, defined for all maps which are uniformly near `ũ₀`.
* **`exists_sectionChart`**: existence for all charts `κ_x`. **`Building.exists_sectionChart`**: for every building in all levels, with tubes of the periodic orbits at the punctures, the same at both points
  of an interface pair, and the same chart at both points of a node.
  Further points with given charts are allowed.
* `exists_sectionChart_height_two`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap OrbitChart)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {W : EndSystem X}
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-! ## 1. The map near the points with weights -/

variable (W u) in
/-- `u` is in a compact part of the domain of the chart `κ` near `x`. -/
def IsNear (κ : OpenPartialHomeomorph Q F) (x : X.S) : Prop := ∃ K ⊆ κ.source, IsCompact K ∧ ∀ᶠ y in 𝓝 x, y ∉ W.Γ → u y ∈ K

/-- **Near an end the map is near the limit loop.** -/
theorem eventually_mem_of_cylEnd (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (h1 : CylEndAt W J.Jtilde a u x φ A c q) {U : Set Q} (hU : IsOpen U) (hq : ∀ t, q t ∈ U) : ∀ᶠ y in 𝓝[≠] x, u y ∈ U := by
  classical
  obtain ⟨V, hV, hVU⟩ := 𝒜.emb.isClosedEmbedding.isInducing.isOpen_iff.1 hU
  have hr : range (fun t => Φ (q t)) = (fun t => Φ (q t)) '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    have hp : Function.Periodic (fun t => Φ (q t)) 1 := fun t => congrArg Φ (h1.per t)
    obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ one_pos t
    exact ⟨s, ⟨hs.1, hs.2.le⟩, e.symm⟩
  have hC : IsCompact (range fun t => Φ (q t)) := by
    rw [hr]; exact isCompact_Icc.image (𝒜.emb.contMDiff.continuous.comp h1.smooth.continuous)
  obtain ⟨r, hr0, hrV⟩ := hC.exists_thickening_subset_open hV (by rintro _ ⟨t, rfl⟩; have := hq t; rwa [← hVU] at this)
  have h2 := (h1.asy_emb 𝒜 (h.eventually x).2).cls 3 0
  obtain ⟨s, hs⟩ := (show EndClass 3 (W.w 0 x) (fun p => Φ (u (X.polar φ p)) - Φ (q p.2)) 0 from
    P1WiEnd.congr h2 (s₁ := 0) fun p _ => (sub_zero _).symm).eventually le_rfl (ball_mem_nhds 0 hr0)
  refine NodedSurface.IsHolChart.eventually_of_polar_ge h1.hol (s := s) fun p hp => ?_
  rw [← hVU]
  refine hrV (mem_thickening_iff.2 ⟨_, ⟨p.2, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  exact mem_ball_zero_iff.1 (hs p hp)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
variable (E) in
include E in
lemma exists_compact_nhd {C U : Set Q} (hC : IsCompact C) (hU : IsOpen U) (h : C ⊆ U) : ∃ L, IsCompact L ∧ C ⊆ interior L ∧ L ⊆ U := by
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  exact exists_compact_between hC hU h

/-- **The condition holds for all charts which contain the limit.** -/
theorem isNear_of_cylEnd (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (h1 : CylEndAt W J.Jtilde a u x φ A c q) {κ : OpenPartialHomeomorph Q F} (hq : ∀ t, q t ∈ κ.source) (hx : x ∉ W.Γ → u x ∈ range q) : IsNear W u κ x := by
  have hr : range q = q '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    have hp : Function.Periodic q 1 := h1.per
    obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ one_pos t
    exact ⟨s, ⟨hs.1, hs.2.le⟩, e.symm⟩
  have hC : IsCompact (range q) := by rw [hr]; exact isCompact_Icc.image h1.smooth.continuous
  obtain ⟨L, h2, h3, h4⟩ := exists_compact_nhd E hC κ.open_source (by rintro _ ⟨t, rfl⟩; exact hq t)
  refine ⟨L, h4, h2, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_mem_of_cylEnd 𝒜 h h1 isOpen_interior fun t => h3 ⟨t, rfl⟩)] with y hy hyΓ
  by_cases e : y = x
  · subst e; exact interior_subset (h3 (hx hyΓ))
  · exact interior_subset (hy e)

/-- The same for the ends of a building. -/
theorem isNear_of_endRep [T2Space Q] {k : ℕ} (hk : 3 ≤ k) {δ ε c : ℝ} {P : PeriodicOrbit E Q} {φ : OpenPartialHomeomorph X.S ℂ} {γ : EmbeddedLoop E Q}
    (h : X.EndRep k δ ε P a u φ c γ) (hφ : X.IsHolChart φ x) (hx : x ∈ W.Γ) {κ : OpenPartialHomeomorph Q F} (hq : ∀ t, γ.1 t ∈ κ.source) : IsNear W u κ x := by
  obtain ⟨L, h2, h3, h4⟩ := exists_compact_nhd E (isCompact_range γ.2.continuous) κ.open_source (by rintro _ ⟨t, rfl⟩; exact hq t)
  obtain ⟨s, hs⟩ := h.eventually_mem hk (W := fun _ => interior L) (isOpen_interior.preimage continuous_snd) (fun _ => rfl) fun t => h3 ⟨_, rfl⟩
  refine ⟨L, h4, h2, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (NodedSurface.IsHolChart.eventually_of_polar_ge (P := fun y => u y ∈ interior L) hφ hs)] with y hy hyΓ
  exact interior_subset (hy fun e => hyΓ (e ▸ hx))

variable (E) in
include E in
/-- At a point where `u` is continuous the condition holds for all charts which contain the value. -/
theorem isNear_of_continuousAt {κ : OpenPartialHomeomorph Q F} (hu : ContinuousAt u x) (hq : u x ∈ κ.source) : IsNear W u κ x := by
  obtain ⟨L, h2, h3, h4⟩ := exists_compact_nhd E (isCompact_singleton (x := u x)) κ.open_source (singleton_subset_iff.2 hq)
  exact ⟨L, h4, h2, (hu.eventually_mem (isOpen_interior.mem_nhds (h3 rfl))).mono fun y hy _ => interior_subset hy⟩

/-- The values of `u` off the punctures are in a compact set. -/
theorem exists_compact_values (h : W.IsSmoothCylMap J.Jtilde a u) (hn : ∀ x ∈ W.pts, ∃ κ : OpenPartialHomeomorph Q F, IsNear W u κ x) :
    ∃ K, IsCompact K ∧ ∀ y ∉ W.Γ, u y ∈ K := by
  have h1 : ∀ x : X.S, ∃ K, IsCompact K ∧ ∀ᶠ y in 𝓝 x, y ∉ W.Γ → u y ∈ K := fun x => by
    by_cases hx : x ∈ W.pts
    · obtain ⟨κ, K, -, h2, h3⟩ := hn x hx; exact ⟨K, h2, h3⟩
    · obtain ⟨L, h2, h3, -⟩ := exists_compact_nhd E (isCompact_singleton (x := u x)) isOpen_univ (subset_univ _)
      refine ⟨L, h2, ?_⟩
      filter_upwards [(h.smooth x hx).2.continuousAt.eventually_mem (isOpen_interior.mem_nhds (h3 rfl))] with y hy _ using interior_subset hy
  choose K hK hKu using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | y ∉ W.Γ → u y ∈ K x}) fun x _ => hKu x
  refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ => hK x, fun y hy => ?_⟩
  obtain ⟨x, hx, h2⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_iUnion₂.2 ⟨x, hx, h2 hy⟩

/-! ## 2. The maps `e_y` -/

variable (E W) in
/-- **The map `e : ũ₀^* T(ℝ × Q) → ℝ × Q`**, given by a map `F` on `ℝ^P × ℝ^ι × ℝ^ι`, `P` a finite set which contains the points with weights, and cut-off functions `χ` on the surface, which agree at the
two points of a node. Near `x ∈ P` it is linear in the chart `κ_x`. -/
structure SectionChart (P : Finset X.S) (Φ : Q → ι → ℝ) (u : X.S → Q) (κ : X.S → OpenPartialHomeomorph Q F) where
  sub : ∀ x ∈ W.pts, x ∈ P
  F : FibreAdd E Φ P
  χ : X.S → P → ℝ
  smooth_χ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, P → ℝ) ∞ χ
  χ_const : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, χ y = χ x
  χ_pair : ∀ x y, s(x, y) ∈ W.D → χ x = χ y
  near : ∀ x ∈ P, ∃ K ⊆ (κ x).source, IsCompact K ∧ (∀ᶠ y in 𝓝 x, y ∉ W.Γ → u y ∈ K) ∧ ∃ ρ > 0, ∀ q ∈ K, ∀ v : E, ‖tanMap E Φ q v‖ < ρ →
    κ x q + chartD E (κ x) q v ∈ (κ x).target ∧ F.e (χ x, Φ q, tanMap E Φ q v) = Φ ((κ x).symm (κ x q + chartD E (κ x) q v))

namespace SectionChart

variable {P : Finset X.S} {κ : X.S → OpenPartialHomeomorph Q F} (S : SectionChart E W P Φ u κ)

/-- `e_y(b, w) = (a(y) + b, F(χ(y), Φ(u(y)), w))`. -/
def map (a : X.S → ℝ) (y : X.S) (h : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) := (a y + h.1, S.F.e (S.χ y, Φ (u y), h.2))

theorem map_zero (y : X.S) : S.map a y 0 = (a y, Φ (u y)) := Prod.ext (add_zero _) (S.F.zero _ _)

/-- **Invariance under `ℝ`.** -/
theorem map_shift (r : ℝ) (y : X.S) (h : ℝ × (ι → ℝ)) : S.map (fun y => a y + r) y h = ((S.map a y h).1 + r, (S.map a y h).2) :=
  Prod.ext (add_right_comm _ _ _) rfl

/-- **The derivative at `0` is the identity on the fibre of `ũ₀^* T(ℝ × Q)`.** -/
theorem fderiv_map (y : X.S) (b : ℝ) (v : E) : fderiv ℝ (S.map a y) 0 (b, tanMap E Φ (u y) v) = (b, tanMap E Φ (u y) v) := by
  let L : ℝ × (ι → ℝ) →L[ℝ] (P → ℝ) × (ι → ℝ) × (ι → ℝ) := (0 : ℝ × (ι → ℝ) →L[ℝ] (P → ℝ)).prod
    ((0 : ℝ × (ι → ℝ) →L[ℝ] (ι → ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)))
  have h1 : HasFDerivAt (fun h : ℝ × (ι → ℝ) => (S.χ y, Φ (u y), h.2)) L 0 := (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  have h2 : HasFDerivAt S.F.e (fderiv ℝ S.F.e (S.χ y, Φ (u y), 0)) (S.χ y, Φ (u y), (0 : ℝ × (ι → ℝ)).2) := (S.F.smooth.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (S.map a y) ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).prod ((fderiv ℝ S.F.e (S.χ y, Φ (u y), 0)).comp L)) 0 :=
    (hasFDerivAt_fst.const_add (a y)).prodMk (h2.comp (0 : ℝ × (ι → ℝ)) h1)
  rw [h3.fderiv]
  exact Prod.ext rfl (S.F.deriv _ _ v)

/-- The same for the elements of the fibre of `mapBundle`. -/
theorem fderiv_map_fib [DecidableEq ι] (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) {y : X.S} (hy : y ∉ W.pts) {w : ℝ × (ι → ℝ)} (hw : w ∈ (mapBundle 𝒜 h).fib y) :
    fderiv ℝ (S.map a y) 0 w = w := by
  obtain ⟨v, rfl⟩ := (mem_fib_mapBundle 𝒜 h hy w).1 hw
  exact S.fderiv_map y v.1 v.2

/-- **The map is smooth in the point and the vector.** -/
theorem contMDiffAt_map (hΦ : IsProperEmbedding E Φ) (h : W.IsSmoothCylMap J.Jtilde a u) {y : X.S} (hy : y ∉ W.pts) (w : ℝ × (ι → ℝ)) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × (ι → ℝ))) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun p : X.S × (ℝ × (ι → ℝ)) => S.map a p.1 p.2) (y, w) := by
  have h1 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × (ι → ℝ))) 𝓘(ℝ, E2) ∞ (Prod.fst : X.S × (ℝ × (ι → ℝ)) → X.S) (y, w) := contMDiffAt_fst
  have h2 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × (ι → ℝ))) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (Prod.snd : X.S × (ℝ × (ι → ℝ)) → ℝ × (ι → ℝ)) (y, w) := contMDiffAt_snd
  have h3 := (h.smooth y hy).1.comp (y, w) h1
  have h4 := (hΦ.contMDiff.contMDiffAt.comp y (h.smooth y hy).2).comp (y, w) h1
  have h5 := (S.smooth_χ y).comp (y, w) h1
  have h6 := (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ι → ℝ) (n := ∞)).contMDiff.contMDiffAt.comp (y, w) h2
  have h7 := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ι → ℝ) (n := ∞)).contMDiff.contMDiffAt.comp (y, w) h2
  exact (h3.add h6).prodMk_space (S.F.smooth.contMDiff.contMDiffAt.comp (y, w) (h5.prodMk_space (h4.prodMk_space h7)))

/-- **Near a point of `P` the map is linear in the chart `κ_x`**: a tube of the orbit, or a chart at the nodal value. -/
theorem map_near (hx : x ∈ P) : ∃ ρ > 0, ∀ᶠ y in 𝓝 x, y ∉ W.Γ → ∀ (b : ℝ) (v : E), ‖tanMap E Φ (u y) v‖ < ρ →
    ∃ q ∈ (κ x).source, S.map a y (b, tanMap E Φ (u y) v) = (a y + b, Φ q) ∧ κ x q = κ x (u y) + chartD E (κ x) (u y) v := by
  obtain ⟨K, -, -, h0, ρ, hρ, h1⟩ := S.near x hx
  refine ⟨ρ, hρ, (h0.and (S.χ_const x hx)).mono fun y hy hyΓ b v hv => ?_⟩
  obtain ⟨h2, h3⟩ := h1 _ (hy.1 hyΓ) v hv
  exact ⟨_, (κ x).map_target h2, Prod.ext rfl (by change S.F.e _ = _; rw [hy.2]; exact h3), (κ x).right_inv h2⟩

lemma isCompact_range : IsCompact (range S.χ) := by
  rw [← image_univ]; exact isCompact_univ.image S.smooth_χ.continuous

/-- **The values are in `ℝ × Q` for small `w`**, uniformly on the surface. -/
theorem exists_ball (hΦ : IsProperEmbedding E Φ) {K : Set Q} (hK : IsCompact K) (hu : ∀ y ∉ W.Γ, u y ∈ K) :
    ∃ ρ > 0, ∀ y ∉ W.Γ, ∀ h : ℝ × (ι → ℝ), ‖h.2‖ < ρ → (S.map a y h).2 ∈ range Φ := by
  obtain ⟨ρ, hρ, h1⟩ := S.F.exists_ball hΦ S.isCompact_range hK
  exact ⟨ρ, hρ, fun y hy h hh => h1 _ ((mem_range_self y)) _ (hu y hy) _ hh⟩

/-- **The inverse**: there is a smooth map `inv` on an open set of `ℝ^I × ℝ^ι × ℝ^ι` such that, uniformly for all `y` off the punctures, every point `q'` of `Q` near `u(y)` is `F(χ(y), Φ(u(y)), w)` for the
tangent vector `w = inv(χ(y), Φ(u(y)), Φ(q'))`, and this is the only small one. -/
theorem exists_inverse (hΦ : IsProperEmbedding E Φ) {K : Set Q} (hK : IsCompact K) (hu : ∀ y ∉ W.Γ, u y ∈ K) :
    ∃ (Ω : Set ((P → ℝ) × (ι → ℝ) × (ι → ℝ))) (inv : (P → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ), IsOpen Ω ∧ ContDiffOn ℝ ∞ inv Ω ∧
      (∃ r > 0, ∀ y ∉ W.Γ, ∀ q', ‖Φ q' - Φ (u y)‖ < r → (S.χ y, Φ (u y), Φ q') ∈ Ω ∧ ∃ v : E, inv (S.χ y, Φ (u y), Φ q') = tanMap E Φ (u y) v ∧
        ∀ b, S.map a y (b, tanMap E Φ (u y) v) = (a y + b, Φ q')) ∧
      ∃ ρ > 0, ∀ y ∉ W.Γ, ∀ (b : ℝ) (v : E), ‖tanMap E Φ (u y) v‖ < ρ → (S.χ y, Φ (u y), (S.map a y (b, tanMap E Φ (u y) v)).2) ∈ Ω ∧
        inv (S.χ y, Φ (u y), (S.map a y (b, tanMap E Φ (u y) v)).2) = tanMap E Φ (u y) v := by
  obtain ⟨Ω, inv, h1, h2, h3, h4, ρ, hρ, h5⟩ := S.F.exists_inverse hΦ S.isCompact_range hK
  refine ⟨Ω, inv, h1, h2, ?_, ρ, hρ, fun y hy b v hv => h5 _ ((mem_range_self y)) _ (hu y hy) v hv⟩
  let T : ((P → ℝ) × (ι → ℝ)) × (ι → ℝ) → (P → ℝ) × (ι → ℝ) × (ι → ℝ) := fun p => (p.1.1, p.1.2, p.1.2 + p.2)
  have hT : Continuous T := by fun_prop
  obtain ⟨r, hr, h6⟩ := exists_radius (S.isCompact_range.prod (hK.image hΦ.contMDiff.continuous)) (h1.preimage hT)
    (by rintro ⟨c, _⟩ ⟨hc, q, hq, rfl⟩; change (c, Φ q, Φ q + 0) ∈ Ω; rw [add_zero]; exact h3 c hc q hq)
  refine ⟨r, hr, fun y hy q' hq' => ?_⟩
  have h7 : (S.χ y, Φ (u y), Φ (u y) + (Φ q' - Φ (u y))) ∈ Ω := h6 (S.χ y, Φ (u y)) ⟨(mem_range_self y), u y, hu y hy, rfl⟩ _ hq'
  rw [add_sub_cancel] at h7
  obtain ⟨v, h8, h9⟩ := h4 _ _ _ h7
  exact ⟨h7, v, h8, fun b => Prod.ext rfl h9⟩

end SectionChart

/-! ## 3. Existence -/

/-- Cut-off functions at finitely many points, with one function for all points with the same `r`. -/
theorem exists_cutoffs (P : Finset X.S) [DecidableEq P] (r : X.S → P) : ∃ χ : X.S → P → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, P → ℝ) ∞ χ ∧
    ∀ x ∈ P, ∀ᶠ y in 𝓝 x, χ y = Pi.single (r x) 1 := by
  classical
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  have h1 : ∀ i : P, ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ᶠ y in 𝓝 i.1, χ y = 1) ∧ ∀ y ∉ U i.1, χ y = 0 := fun i => by
    obtain ⟨χ, b0, b1, b2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) (hU i.1).2.isClosed_compl (isClosed_singleton (x := i.1))
      (disjoint_left.2 fun x hx hx' => hx (by rw [mem_singleton_iff.1 hx']; exact (hU i.1).1))
    exact ⟨χ, χ.contMDiff, by simpa using b1, fun y hy => b0.self_of_nhdsSet y hy⟩
  choose χ c1 c3 c4 using h1
  refine ⟨fun y i => ∑ j : P, if r j.1 = i then χ j y else 0, contMDiff_pi_space.2 fun i => ContMDiff.sum fun j _ => ?_, fun x hx => ?_⟩
  · by_cases h : r j.1 = i
    · simp only [h, if_true]; exact c1 j
    · simp only [h, if_false]; exact contMDiff_const
  · filter_upwards [c3 ⟨x, hx⟩, (hU x).2.mem_nhds (hU x).1] with y h2 h3
    funext i
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · rw [h2, Pi.single_apply]
      simp only [eq_comm]
    · intro j _ hj
      rw [c4 j y fun h4 => disjoint_left.1 (hd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 j.2) fun e => hj (Subtype.ext e.symm)) h3 h4, ite_self]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- One of the two points for every pair of `W.D`. -/
theorem exists_nodeRep (W : EndSystem X) : ∃ r : X.S → X.S, (∀ x, r x = x ∨ s(x, r x) ∈ W.D) ∧ ∀ x y, s(x, y) ∈ W.D → r x = r y := by
  classical
  let r : X.S → X.S := fun x => if h : ∃ p ∈ W.D, x ∈ p then (Quot.out h.choose).1 else x
  have h1 : ∀ (p : Sym2 X.S) (_ : p ∈ W.D) (x : X.S), x ∈ p → r x = (Quot.out p).1 := fun p hp x hx => by
    have h : ∃ p ∈ W.D, x ∈ p := ⟨p, hp, hx⟩
    have h2 : h.choose = p := X.disjoint _ (W.sub h.choose_spec.1) _ (W.sub hp) x h.choose_spec.2 hx
    change (if h : _ then _ else _) = _
    rw [dif_pos h, h2]
  refine ⟨r, fun x => ?_, fun x y hxy => by rw [h1 _ hxy x (Sym2.mem_mk_left _ _), h1 _ hxy y (Sym2.mem_mk_right _ _)]⟩
  by_cases h : ∃ p ∈ W.D, x ∈ p
  · obtain ⟨p, hp, hx⟩ := h
    rw [h1 p hp x hx]
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    have h2 : (Quot.out s(x, y)).1 ∈ s(x, y) := Sym2.out_fst_mem _
    rcases Sym2.mem_iff.1 h2 with h3 | h3
    · exact Or.inl h3
    · rw [h3]; exact Or.inr hp
  · exact Or.inl (dif_neg h)

/-- **Existence of the maps `e_y`** for all charts `κ_x`, `x ∈ P`, which agree at the two points of a node. -/
theorem exists_sectionChart (hΦ : IsProperEmbedding E Φ) {P : Finset X.S} (hP : ∀ x ∈ W.pts, x ∈ P) {κ : X.S → OpenPartialHomeomorph Q F} (hκ : ∀ x ∈ P, IsDiffeoChart E (κ x))
    (hn : ∀ x ∈ P, IsNear W u (κ x) x) (hD : ∀ x y, s(x, y) ∈ W.D → κ x = κ y) : Nonempty (SectionChart E W P Φ u κ) := by
  classical
  obtain ⟨r, hr, hr'⟩ := exists_nodeRep W
  have hrP : ∀ x ∈ P, r x ∈ P := fun x hx => by
    rcases hr x with h | h
    · rw [h]; exact hx
    · exact hP _ (W.mem_pts_right h)
  have hrκ : ∀ x, κ (r x) = κ x := fun x => by
    rcases hr x with h | h
    · rw [h]
    · exact (hD _ _ h).symm
  choose! K hKs hK hKu using hn
  let C : P → Set Q := fun i => ⋃ j : {j : P // r j.1 = i.1}, K j.1.1
  have hC : ∀ i, IsCompact (C i) := fun i => isCompact_iUnion fun j => hK _ j.1.2
  have hCs : ∀ i, C i ⊆ (κ i.1).source := fun i => iUnion_subset fun j => by
    have := hKs _ j.1.2
    rwa [← hrκ j.1.1, j.2] at this
  choose U A hU hKU hUs hA hA' using fun i : P => LocAdd.exists_ofChart hΦ (hκ i.1 i.2) (hC i) (hCs i)
  obtain ⟨G, hG⟩ := exists_fibreAdd hΦ hU A hC hKU
  rcases isEmpty_or_nonempty P with hPe | ⟨⟨p₀⟩⟩
  · exact ⟨⟨hP, G, fun _ => 0, contMDiff_const, fun x hx => (hPe.false ⟨x, hx⟩).elim, fun _ _ _ => rfl, fun x hx => (hPe.false ⟨x, hx⟩).elim⟩⟩
  obtain ⟨χ, c1, c3⟩ := exists_cutoffs P fun x => if h : r x ∈ P then ⟨r x, h⟩ else p₀
  have c4 : ∀ x (hx : x ∈ P), ∀ᶠ y in 𝓝 x, χ y = Pi.single ⟨r x, hrP x hx⟩ 1 := fun x hx => (c3 x hx).mono fun y hy => by rw [hy, dif_pos (hrP x hx)]
  refine ⟨⟨hP, G, χ, c1, fun x hx => (c4 x hx).mono fun y hy => by rw [hy, (c4 x hx).self_of_nhds], fun x y hxy => ?_, fun x hx => ?_⟩⟩
  · have hx := hP x (W.mem_pts_left hxy)
    have hy := hP y (W.mem_pts_right hxy)
    rw [(c4 x hx).self_of_nhds, (c4 y hy).self_of_nhds]
    simp only [hr' x y hxy]
  · let i : P := ⟨r x, hrP x hx⟩
    have hKC : K x ⊆ C i := subset_iUnion_of_subset ⟨⟨x, hx⟩, rfl⟩ subset_rfl
    obtain ⟨ρ, hρ, h1⟩ := hG i
    refine ⟨K x, hKs x hx, hK x hx, hKu x hx, ρ, hρ, fun q hq v hv => ?_⟩
    obtain ⟨h5, h6⟩ := h1 q (hKC hq) v hv
    rw [(c4 x hx).self_of_nhds, h6, ← hrκ x]
    exact ⟨hA i q (hKU i (hKC hq)) v h5, hA' i q (hKU i (hKC hq)) v⟩

/-! ## 4. The charts of a building -/

/-- A chart of `Q` with values in `ℝ^ι'`, `card ι' = dim Q`, at a given point. -/
theorem exists_smoothChart {ι' : Type} [Fintype ι'] (hι : Fintype.card ι' = finrank ℝ E) (q : Q) :
    ∃ κ : OpenPartialHomeomorph Q (ι' → ℝ), IsDiffeoChart E κ ∧ q ∈ κ.source := by
  let T : E ≃L[ℝ] (ι' → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fintype_fun_eq_card, hι])
  refine ⟨(chartAt E q).trans T.toHomeomorph.toOpenPartialHomeomorph, ⟨?_, ?_⟩, ?_⟩
  · refine (T.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := q) (n := ∞))).mono fun x hx => ?_
    simpa using hx
  · have h1 := contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := q) (n := ∞) (M := Q)
    refine (h1.comp (T.symm.contDiff.contMDiff.contMDiffOn (s := T.symm ⁻¹' (chartAt E q).target)) fun x hx => hx).mono fun x hx => ?_
    simpa using hx
  · simp

/-- An orbit chart along one representative is one along every other. -/
theorem _root_.SFT.Fredholm.OrbitChart.exists_of_mem {P : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P.reps) {ι' : Type} [Fintype ι']
    (c : OrbitChart E (γ.1 : S¹ → Q) ι') : ∃ c' : OrbitChart E (γ'.1 : S¹ → Q) ι', c'.U = c.U ∧ c'.Φ = c.Φ := by
  obtain ⟨s, hs⟩ := (P.mem_reps_iff hγ).1 hγ'
  exact ⟨⟨c.Φ, c.U, c.isOpen, fun t => by rw [hs]; exact c.mem _, c.smooth, fun t => by rw [hs]; exact c.inj _⟩, rfl, rfl⟩

end SFT.Filler

namespace SFT.Building

open SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [Fintype ι'] {Φ : Q → ι → ℝ} {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

/-- **The maps `e_y` for a building in all levels.** At a puncture over the orbit `P` the chart `κ_x` is a tube of `P`, with a smooth extension of `J̃` read in it, and it depends on `P` only; at a node it is a
chart of `Q` which contains the nodal value, the same at both points. At the points of a finite set `Ξ` off the punctures and the nodes the charts are given. -/
theorem exists_sectionChart (hn : 2 ≤ n) (𝒜 : Ambient J Φ) (hl : ∀ m, α.IsLevel d m) (hι : Fintype.card ι' = finrank ℝ E) (Ξ : Finset α.dom.S)
    (hΞ : ∀ x ∈ Ξ, x ∉ (α.ends d).pts) (ψ : α.dom.S → OpenPartialHomeomorph Q (ι' → ℝ)) (hψ : ∀ x ∈ Ξ, IsDiffeoChart E (ψ x) ∧ α.data.u x ∈ (ψ x).source) :
    ∃ κ : α.dom.S → OpenPartialHomeomorph Q (ι' → ℝ), (∀ x ∈ (α.ends d).pts, IsDiffeoChart E (κ x)) ∧
      (∀ x ∈ α.data.punct, ∃ P : orbits H, α.data.orbit x = some P ∧ ∀ γ ∈ P.1.reps, ∃ (c : OrbitChart E (γ.1 : S¹ → Q) ι') (A : (ι' → ℝ) → SFT.Orbit.Tgt ι' →L[ℝ] SFT.Orbit.Tgt ι'),
        (κ x).source = c.U ∧ ⇑(κ x) = c.Φ ∧ ContDiff ℝ ∞ A ∧ c.Extends J A) ∧
      (∀ x ∈ (α.ends d).pts, x ∉ α.data.punct → α.data.u x ∈ (κ x).source) ∧ (∀ x ∈ Ξ, κ x = ψ x) ∧
      (∀ x y, α.data.IsIface x y → κ x = κ y) ∧ (∀ x y, s(x, y) ∈ (α.ends d).D → κ x = κ y) ∧ 
        Nonempty (SectionChart E (α.ends d) (open Classical in (α.ends d).finite_pts.toFinset ∪ Ξ) Φ α.data.u κ) := by
  classical
  have h := isSmoothCylMap hl
  have hB : α.data.IsBuilding 3 (d.δ 0).δ := α.isBuilding
  -- tubes of the orbits
  have h1 : ∀ P : orbits H, ∃ κ : OpenPartialHomeomorph Q (ι' → ℝ), IsDiffeoChart E κ ∧ ∀ γ ∈ P.1.reps, ∃ (c : OrbitChart E (γ.1 : S¹ → Q) ι')
      (A : (ι' → ℝ) → SFT.Orbit.Tgt ι' →L[ℝ] SFT.Orbit.Tgt ι'), κ.source = c.U ∧ ⇑κ = c.Φ ∧ ContDiff ℝ ∞ A ∧ c.Extends J A := fun P => by
    obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
    obtain ⟨c, e, A, e1, e2, e3, e4, e5⟩ := SFT.Fredholm.exists_orbitTube hn J P.2 hγ hι
    refine ⟨e, ⟨by rw [e1, e2]; exact c.smooth, e3⟩, fun γ' hγ' => ?_⟩
    obtain ⟨c', f1, f2⟩ := c.exists_of_mem hγ hγ'
    exact ⟨c', A, by rw [e1, f1], by rw [e2, f2], e4, by unfold OrbitChart.Extends at e5 ⊢; rw [f1, f2]; exact e5⟩
  choose κO hO hO' using h1
  choose κN hN hN' using fun q : Q => exists_smoothChart (E := E) hι q
  let κ : α.dom.S → OpenPartialHomeomorph Q (ι' → ℝ) := fun x => if x ∈ Ξ then ψ x else if x ∈ α.data.punct then (α.data.orbit x).elim (κN (α.data.u x)) κO else κN (α.data.u x)
  have hpt : ∀ x ∈ α.data.punct, x ∉ Ξ := fun x hx hx' => hΞ x hx' (Or.inl hx)
  have hκO : ∀ x ∈ α.data.punct, ∀ P, α.data.orbit x = some P → κ x = κO P := fun x hx P hP => by
    change (if _ then _ else _) = _; rw [if_neg (hpt x hx), if_pos hx, hP]; rfl
  have hκN : ∀ x ∉ α.data.punct, x ∉ Ξ → κ x = κN (α.data.u x) := fun x hx hx' => by change (if _ then _ else _) = _; rw [if_neg hx', if_neg hx]
  have hκΞ : ∀ x ∈ Ξ, κ x = ψ x := fun x hx => if_pos hx
  have hsm : ∀ x, IsDiffeoChart E (κ x) := fun x => by
    by_cases hxΞ : x ∈ Ξ
    · rw [hκΞ x hxΞ]; exact (hψ x hxΞ).1
    by_cases hx : x ∈ α.data.punct
    · obtain ⟨P, hP⟩ := hB.exists_orbit hx
      rw [hκO x hx P hP]; exact hO P
    · rw [hκN x hx hxΞ]; exact hN _
  have hnode : ∀ x y, s(x, y) ∈ (α.ends d).D → κ x = κ y := fun x y hxy => by
    have hx : x ∉ α.data.punct := hxy.2 x (Sym2.mem_mk_left _ _)
    have hy : y ∉ α.data.punct := hxy.2 y (Sym2.mem_mk_right _ _)
    rw [hκN x hx fun h => hΞ x h ((α.ends d).mem_pts_left hxy), hκN y hy fun h => hΞ y h ((α.ends d).mem_pts_right hxy), h.pair x y hxy]
  refine ⟨κ, fun x _ => hsm x, fun x hx => ?_, fun x hx' hx => by rw [hκN x hx fun h => hΞ x h hx']; exact hN' _, hκΞ, fun x y hxy => ?_, hnode,
    SFT.Filler.exists_sectionChart 𝒜.emb (fun x hx => Finset.mem_union_left _ ((α.ends d).finite_pts.mem_toFinset.2 hx)) (fun x _ => hsm x) (fun x hx => ?_) hnode⟩
  · obtain ⟨P, hP⟩ := hB.exists_orbit hx
    refine ⟨P, hP, fun γ hγ => ?_⟩
    rw [hκO x hx P hP]; exact hO' P γ hγ
  · have hx : x ∈ α.data.punct := Or.inl (Or.inr ⟨y, hxy⟩)
    have hy : y ∈ α.data.punct := Or.inr (Or.inr ⟨x, hxy⟩)
    obtain ⟨P, hP⟩ := hB.exists_orbit hx
    rw [hκO x hx P hP, hκO y hy P (by rw [← hB.orbit_iface x y hxy, hP])]
  · by_cases hxΞ : x ∈ Ξ
    · rw [hκΞ x hxΞ]
      exact isNear_of_continuousAt E (h.smooth x (hΞ x hxΞ)).2.continuousAt (hψ x hxΞ).2
    replace hx : x ∈ (α.ends d).pts := (α.ends d).finite_pts.mem_toFinset.1 ((Finset.mem_union.1 hx).resolve_right hxΞ)
    by_cases hx' : x ∈ α.data.punct
    · obtain ⟨P, hP⟩ := hB.exists_orbit hx'
      rw [hκO x hx' P hP]
      obtain ⟨ε, hε, hE⟩ : ∃ ε, IsEndSign ε ∧ α.dom.HasEnd 3 ((d.δ 0).δ (some P)) ε P.1 α.data.a α.data.u x := by
        rcases hx' with hp | hp
        · exact ⟨1, Or.inl rfl, hB.end_pos x hp P hP⟩
        · exact ⟨-1, Or.inr rfl, hB.end_neg x hp P hP⟩
      have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt α.data.a y ∧ ContinuousAt α.data.u y := (hB.eventually_punct x).mono fun y hy => hB.continuousAt hy.1
      obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart x
      obtain ⟨c, γ, hγ, h2⟩ := hE.read hε (by norm_num) ((d.δ 0).pos _).le ((d.δ 0).lt _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hφ
      obtain ⟨c', A, e1, -⟩ := hO' P γ hγ
      exact isNear_of_endRep le_rfl h2 hφ hx' fun t => by rw [e1]; exact c'.mem t
    · rw [hκN x hx' hxΞ]
      obtain ⟨φ, c, h2⟩ := h.node x hx hx'
      exact isNear_of_cylEnd 𝒜 h h2 (fun _ => hN' _) fun _ => ⟨0, rfl⟩

open Ellipsoid in
/-- **An example**: the building of height two over an ellipsoid of `exists_linearized_height_two`, with an interface pair over an orbit with covering number `2`. -/
theorem exists_sectionChart_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (d.δ 0).δ) (z z' : α.dom.S) (N : ℕ) (Φ : S3 → Fin N → ℝ) (_ : IsProperEmbedding R3 Φ)
      (κ : α.dom.S → OpenPartialHomeomorph S3 (Fin 3 → ℝ)), α.data.top = 1 ∧ α.data.IsIface z z' ∧ κ z = κ z' ∧ (∀ m, α.IsLevel d m) ∧
        Nonempty (SectionChart R3 (α.ends d) (open Classical in (α.ends d).finite_pts.toFinset ∪ ∅) Φ α.data.u κ) := by
  obtain ⟨d, α, P, z, z', N, Φ, 𝒜, -, -, -, h1, h2, -, -, -, h3, -⟩ := exists_linearized_height_two hb hirr
  obtain ⟨φ₀, -, -⟩ := exists_smoothChart (E := R3) (ι' := Fin 3) (by simp) (α.data.u z)
  obtain ⟨κ, -, -, -, -, h4, -, h5⟩ := exists_sectionChart (ι' := Fin 3) le_rfl 𝒜 h3 (by simp) ∅ (by simp) (fun _ => φ₀) (by simp)
  exact ⟨d, α, z, z', N, Φ, 𝒜.emb, κ, h1, h2, h4 _ _ h2, h3, h5⟩

end SFT.Building
