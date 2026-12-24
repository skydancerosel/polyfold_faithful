import GWMemoir.General.Stabilization

/-!
# Charts of the target at a stabilization, slices, and transversal discs

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §3.1, Definition 3.6 (2), (4), (7), (8) (pp. 65–66), for an arbitrary stable map
`α = (S, j, M, D, u)` of class `(k, δ)`, `k ≥ 3`, with a stabilization `Σ`.

## Main results

* `sliceValues α A`: the finite set `W = u(|D| ∪ Σ)`.
* **`TargetCharts α A`**: smooth charts `ψ_w` of `Q` centred at `w ∈ W`, onto `E`, with pairwise
  disjoint closures of the sources, and for `w ∈ u(Σ)` a linear subspace `ψ_w(M_w)` of `E` such that
  `H_w = T_w M_w` is a complement of the image of `T_z u` for *all* `z ∈ Σ` over `w`
  (clauses (2) and (4)).  `TargetCharts.slice`: `M_w`; `TargetCharts.tangent`: its tangent spaces;
  `image_slice`, `isCompl_tangent`, `finrank_subspace_add_two`: `ψ_w(M_w)` is linear, the
  complement, the codimension `2`.
* **`exists_targetCharts`**: these data exist; `exists_targetCharts_of_charts`: for given charts.
* `chartDisc κ r`: the closed disc of radius `r` in a chart `κ` of `S`; `IsSliceDisc`: a map is an
  embedding of the disc about `z`, transversal to `M_{u(z)}`; `IsCloseOn`: `C¹`-closeness to `u` on
  the disc, in the charts.
* **`exists_transversal_discs`**: clauses (7) and (8).  Given smooth charts `κ_z` of `S` centred at
  the points `z ∈ Σ` there is `r₀ > 0` such that for all radii `≤ r₀` the discs are disjoint, lie in
  prescribed neighbourhoods and are mapped into `R₁(u(z))`; `u` is an embedding of the disc about
  `z` transversal to `M_{u(z)}` which meets `M_{u(z)}` only at `z`; and for smaller concentric
  discs there is `ε > 0` such that every map `ε`-close to `u` in `C¹` on the discs is an embedding
  transversal to `M_{u(z)}` which meets `M_{u(z)}` in exactly one point, in the smaller disc.

The charts `κ_z` are a parameter, with values in any normed space (`ℝ²` or `ℂ`), so that they can
be taken holomorphic and compatible with the automorphism group, as in clauses (1) and (6).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-! ## 1. Memoir Definition 3.6 (2), (4) -/

/-- The set `W = u(|D| ∪ Σ)` of Definition 3.6 (2). -/
def sliceValues (α : StableMap om m k δ) (A : Set α.dom.S) : Set Q :=
  α.u '' (α.dom.nodalPts ∪ A)

/-- The set `R_r(w)`: the part of the source of the chart `ψ` over the ball of radius `r`. -/
def chartBall (ψ : OpenPartialHomeomorph Q E) (r : ℝ) : Set Q := ψ.source ∩ ψ ⁻¹' ball 0 r

theorem isOpen_chartBall' (ψ : OpenPartialHomeomorph Q E) (r : ℝ) : IsOpen (chartBall ψ r) :=
  ψ.isOpen_inter_preimage isOpen_ball

/-- **Memoir Definition 3.6 (2), (4)**: centred charts `ψ_w` at the points of `W = u(|D| ∪ Σ)` onto
`E` with pairwise disjoint closures of the sources, and linear subspaces `ψ_w(M_w) ⊂ E` for
`w ∈ u(Σ)`, whose tangent space at `w` is a complement of the image of `T_z u` for all `z ∈ Σ` over
`w`. -/
structure TargetCharts (α : StableMap om m k δ) (A : Set α.dom.S) where
  chart : Q → OpenPartialHomeomorph Q E
  smooth : ∀ w ∈ sliceValues α A, IsSmoothChart E (chart w)
  mem_source : ∀ w ∈ sliceValues α A, w ∈ (chart w).source
  center : ∀ w ∈ sliceValues α A, chart w w = 0
  target_univ : ∀ w ∈ sliceValues α A, (chart w).target = univ
  disjoint : (sliceValues α A).PairwiseDisjoint fun w => closure (chart w).source
  /-- The linear subspace `ψ_w(M_w)`. -/
  subspace : Q → Submodule ℝ E
  isCompl : ∀ z ∈ A, IsCompl ((LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)).map
    ((dAt (chart (α.u z)) (α.u z) : E →L[ℝ] E) : E →ₗ[ℝ] E)) (subspace (α.u z))

/-- A complement seen through an invertible linear map. -/
lemma isCompl_map_iff_comap {D : E →L[ℝ] E} (hD : Bijective D) (L H : Submodule ℝ E) :
    IsCompl (L.map (D : E →ₗ[ℝ] E)) H ↔ IsCompl L (H.comap (D : E →ₗ[ℝ] E)) := by
  set e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) hD with he
  have h := (Submodule.orderIsoMapComap e).isCompl_iff (x := L) (y := H.comap (D : E →ₗ[ℝ] E))
  rw [h]
  have h2 : Submodule.orderIsoMapComap e (H.comap (D : E →ₗ[ℝ] E)) = H :=
    Submodule.map_comap_eq_of_surjective (f := (D : E →ₗ[ℝ] E)) hD.2 H
  rw [h2]
  rfl

namespace TargetCharts

variable {α : StableMap om m k δ} {A : Set α.dom.S} (T : TargetCharts α A)

/-- The submanifold `M_w`, the inverse image of a linear subspace under the chart `ψ_w`. -/
def slice (w : Q) : Set Q := (T.chart w).source ∩ T.chart w ⁻¹' (T.subspace w : Set E)

/-- The tangent space of `M_w` at `q`, in the tangent coordinates of `Q`. -/
def tangent (w q : Q) : Submodule ℝ E :=
  (T.subspace w).comap ((dAt (T.chart w) q : E →L[ℝ] E) : E →ₗ[ℝ] E)

theorem value_mem {z : α.dom.S} (hz : z ∈ A) : α.u z ∈ sliceValues α A :=
  mem_image_of_mem _ (Or.inr hz)

/-- `ψ_w(M_w)` is a linear subspace. -/
theorem image_slice {w : Q} (hw : w ∈ sliceValues α A) :
    T.chart w '' T.slice w = T.subspace w := by
  ext e
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.2
  · intro he
    have ht : e ∈ (T.chart w).target := T.target_univ w hw ▸ mem_univ e
    refine ⟨(T.chart w).symm e, ⟨(T.chart w).map_target ht, ?_⟩, (T.chart w).right_inv ht⟩
    rw [mem_preimage, (T.chart w).right_inv ht]
    exact he

/-- `w ∈ M_w`. -/
theorem mem_slice {w : Q} (hw : w ∈ sliceValues α A) : w ∈ T.slice w :=
  ⟨T.mem_source w hw, by rw [mem_preimage, T.center w hw]; exact (T.subspace w).zero_mem⟩

theorem bijective_dAt {w q : Q} (hw : w ∈ sliceValues α A) (hq : q ∈ (T.chart w).source) :
    Bijective (dAt (T.chart w) q : E →L[ℝ] E) :=
  ⟨(T.smooth w hw).dAt_injective hq, (T.smooth w hw).dAt_surjective hq⟩

/-- **Definition 3.6 (4)**: `H_w = T_w M_w` is a complement in `T_w Q` of the image of `T_z u`, for
every `z ∈ Σ` with `u(z) = w`. -/
theorem isCompl_tangent {z : α.dom.S} (hz : z ∈ A) :
    IsCompl (LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E))
      (T.tangent (α.u z) (α.u z)) :=
  (isCompl_map_iff_comap (T.bijective_dAt (value_mem hz) (T.mem_source _ (value_mem hz))) _ _).1
    (T.isCompl z hz)

/-- `M_w` has codimension `2`, `w ∈ u(Σ)`. -/
theorem finrank_subspace_add_two (h : IsPartialStabilization α A) {z : α.dom.S} (hz : z ∈ A) :
    Module.finrank ℝ (T.subspace (α.u z)) + 2 = Module.finrank ℝ E := by
  have h1 := Submodule.finrank_add_eq_of_isCompl (T.isCompl z hz)
  have h2 : Module.finrank ℝ ((LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)).map
      ((dAt (T.chart (α.u z)) (α.u z) : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 2 := by
    rw [← LinearMap.range_comp, LinearMap.finrank_range_of_inj, finrank_euclideanSpace_fin]
    exact (T.bijective_dAt (value_mem hz) (T.mem_source _ (value_mem hz))).1.comp
      (h.symplectic z hz).1
  omega

/-- **Definition 3.6 (2)**, the condition on the discs: near a point `z ∈ |D| ∪ Σ` the map `u` takes
values in `R_r(u(z))`. -/
theorem eventually_mem_chartBall {z : α.dom.S} (hz : z ∈ α.dom.nodalPts ∪ A) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 z, α.u y ∈ chartBall (T.chart (α.u z)) r :=
  α.continuous.continuousAt.eventually ((isOpen_chartBall' _ r).mem_nhds
    ⟨T.mem_source _ (mem_image_of_mem _ hz), by
      rw [mem_preimage, T.center _ (mem_image_of_mem _ hz)]; exact mem_ball_self hr⟩)

end TargetCharts

/-- The images of `T_z u` agree for the points of one orbit of `Aut(α)`. -/
theorem range_dAt_eq_of_orbit (hk : 3 ≤ k) {α : StableMap om m k δ} (g : StableMap.Iso α α)
    {z : α.dom.S} (hz : z ∉ α.dom.special) :
    LinearMap.range ((dAt α.u (g.φ.φ z) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) =
      LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) := by
  have hle : ∀ (g : StableMap.Iso α α) {z : α.dom.S}, z ∉ α.dom.special →
      LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) ≤
        LinearMap.range ((dAt α.u (g.φ.φ z) : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E) := by
    intro g z hz
    have hv := (StableMap.contMDiffAt hk α fun hn =>
      aut_notMem_special g hz (Or.inr hn)).mdifferentiableAt one_ne_zero
    have hd : (dAt α.u z : E2 →L[ℝ] E) =
        (dAt α.u (g.φ.φ z) : E2 →L[ℝ] E).comp (dAt g.φ.φ z : E2 →L[ℝ] E2) := by
      rw [← dAt_comp hv (g.φ.mdifferentiableAt z)]
      exact congrArg (fun w : α.dom.S → Q => (dAt w z : E2 →L[ℝ] E))
        (funext fun x => (g.comm x).symm)
    rw [hd]
    rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  refine le_antisymm ?_ (hle g hz)
  have := hle g⁻¹ (aut_notMem_special g hz)
  rwa [aut_inv_apply_self] at this

/-- **Definition 3.6 (4) for given charts**: for centred charts `ψ_w` at the points of `W`, onto `E`
and with disjoint closures of the sources, the linear subspaces exist. -/
theorem exists_targetCharts_of_charts (hk : 3 ≤ k) {α : StableMap om m k δ} {A : Set α.dom.S}
    (h : IsPartialStabilization α A) (ψ : Q → OpenPartialHomeomorph Q E)
    (hψ : ∀ w ∈ sliceValues α A, IsSmoothChart E (ψ w) ∧ w ∈ (ψ w).source ∧ ψ w w = 0 ∧
      (ψ w).target = univ)
    (hdisj : (sliceValues α A).PairwiseDisjoint fun w => closure (ψ w).source) :
    ∃ T : TargetCharts α A, T.chart = ψ := by
  classical
  choose C hC using fun L : Submodule ℝ E => Submodule.exists_isCompl L
  set R : α.dom.S → Submodule ℝ E := fun z =>
    (LinearMap.range ((dAt α.u z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)).map
      ((dAt (ψ (α.u z)) (α.u z) : E →L[ℝ] E) : E →ₗ[ℝ] E) with hR
  refine ⟨⟨ψ, fun w hw => (hψ w hw).1, fun w hw => (hψ w hw).2.1, fun w hw => (hψ w hw).2.2.1,
    fun w hw => (hψ w hw).2.2.2, hdisj,
    fun w => if hw : ∃ z ∈ A, α.u z = w then C (R hw.choose) else ⊥, fun z hz => ?_⟩, rfl⟩
  have hw : ∃ z' ∈ A, α.u z' = α.u z := ⟨z, hz, rfl⟩
  rw [dif_pos hw]
  obtain ⟨g, hg⟩ := h.one_orbit _ hw.choose_spec.1 z hz hw.choose_spec.2
  have he : R z = R hw.choose := by
    have h1 := range_dAt_eq_of_orbit hk g (h.notMem_special hw.choose_spec.1)
    rw [hg] at h1
    simp only [hR]
    rw [h1, hw.choose_spec.2]
  change IsCompl (R z) _
  rw [he]
  exact hC _

/-- **Memoir Definition 3.6 (2), (4)**: the charts and the submanifolds `M_w` exist. -/
theorem exists_targetCharts [T2Space Q] (hk : 3 ≤ k) {α : StableMap om m k δ} {A : Set α.dom.S}
    (h : IsPartialStabilization α A) : Nonempty (TargetCharts α A) := by
  obtain ⟨ψ, hψ, hdisj⟩ := exists_disjoint_centred_charts (E := E)
    (W := sliceValues α A) ((α.dom.finite_nodalPts.union h.finite).image _)
  exact ⟨(exists_targetCharts_of_charts hk h ψ (fun w _ => hψ w) hdisj).choose⟩

/-! ## 2. Memoir Definition 3.6 (7), (8) -/

section Discs

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The closed disc of radius `r` in the chart `κ`. -/
def chartDisc {S : Type} [TopologicalSpace S] (κ : OpenPartialHomeomorph S F) (r : ℝ) : Set S :=
  κ.symm '' closedBall 0 r

theorem mem_chartDisc_iff {S : Type} [TopologicalSpace S] {κ : OpenPartialHomeomorph S F} {r : ℝ}
    (h : closedBall 0 r ⊆ κ.target) {y : S} :
    y ∈ chartDisc κ r ↔ y ∈ κ.source ∧ κ y ∈ closedBall 0 r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨κ.map_target (h hx), by rwa [κ.right_inv (h hx)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨κ y, h2, κ.left_inv h1⟩

theorem isCompact_chartDisc {S : Type} [TopologicalSpace S] {κ : OpenPartialHomeomorph S F} {r : ℝ}
    (h : closedBall 0 r ⊆ κ.target) : IsCompact (chartDisc κ r) :=
  (isCompact_closedBall 0 r).image_of_continuousOn (κ.continuousOn_symm.mono h)

variable {α : StableMap om m k δ} {A : Set α.dom.S} (T : TargetCharts α A)

/-- The map `v` is an **embedding of the disc `D` of radius `r` about `z`, transversal to
`M_{u(z)}`**, with image in the domain of the chart `ψ_{u(z)}`; at every `y ∈ D` the image of
`T_y v` is a complement of the tangent space at `v(y)` of the level set of `ψ_{u(z)}` through `v(y)`
parallel to `M_{u(z)}`, which is `M_{u(z)}` itself if `v(y) ∈ M_{u(z)}`. -/
structure IsSliceDisc (κ : OpenPartialHomeomorph α.dom.S F) (z : α.dom.S) (v : α.dom.S → Q)
    (r : ℝ) : Prop where
  mapsTo : MapsTo v (chartDisc κ r) (T.chart (α.u z)).source
  isEmbedding : Topology.IsEmbedding ((chartDisc κ r).domRestrict v)
  immersion : ∀ y ∈ chartDisc κ r, Injective (dAt v y : E2 →L[ℝ] E)
  transversal : ∀ y ∈ chartDisc κ r,
    IsCompl (LinearMap.range ((dAt v y : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)) (T.tangent (α.u z) (v y))

/-- The map `v` is **`ε`-close to `u` in `C¹`** on the disc of radius `r` about `z`, read in the
charts `κ` and `ψ_{u(z)}`. -/
def IsCloseOn (κ : OpenPartialHomeomorph α.dom.S F) (z : α.dom.S) (v : α.dom.S → Q)
    (r ε : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : F) r, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (κ.symm y) ∧
    v (κ.symm y) ∈ (T.chart (α.u z)).source ∧
    ‖T.chart (α.u z) (v (κ.symm y)) - T.chart (α.u z) (α.u (κ.symm y))‖ ≤ ε ∧
    ‖fderiv ℝ (fun x => T.chart (α.u z) (v (κ.symm x))) y -
      fderiv ℝ (fun x => T.chart (α.u z) (α.u (κ.symm x))) y‖ ≤ ε

variable {T}

theorem IsCloseOn.mono {κ : OpenPartialHomeomorph α.dom.S F} {z : α.dom.S} {v : α.dom.S → Q}
    {r ε ε' : ℝ} (h : IsCloseOn T κ z v r ε) (hε : ε ≤ ε') : IsCloseOn T κ z v r ε' :=
  fun y hy => ⟨(h y hy).1, (h y hy).2.1, (h y hy).2.2.1.trans hε, (h y hy).2.2.2.trans hε⟩

/-- From the reading in charts to the manifolds. -/
theorem isSliceDisc_of_reading [T2Space Q] {κ : OpenPartialHomeomorph α.dom.S F}
    (hκ : IsSmoothChart E2 κ) {z : α.dom.S} (hz : z ∈ A) {v : α.dom.S → Q} {r : ℝ}
    (hr : closedBall 0 r ⊆ κ.target)
    (hd : ∀ y ∈ closedBall (0 : F) r, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (κ.symm y) ∧
      v (κ.symm y) ∈ (T.chart (α.u z)).source)
    (h : IsTransversalDisc (fun x => T.chart (α.u z) (v (κ.symm x))) (T.subspace (α.u z)) r) :
    IsSliceDisc T κ z v r := by
  have hw : α.u z ∈ sliceValues α A := TargetCharts.value_mem hz
  have hψ := T.smooth _ hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hd y hy).2
  · have : CompactSpace (chartDisc κ r) := isCompact_iff_compactSpace.1 (isCompact_chartDisc hr)
    refine (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 ?_)
      (injOn_iff_injective.1 ?_)).isEmbedding
    · rintro _ ⟨y, hy, rfl⟩
      exact (hd y hy).1.continuousAt.continuousWithinAt
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact congrArg κ.symm (h.injOn ha hb (congrArg (T.chart (α.u z)) hab))
  · rintro _ ⟨y, hy, rfl⟩
    exact (injective_fderiv_reading hκ hψ (hr hy) (hd y hy).1 (hd y hy).2).1 (h.immersion y hy)
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := h.transversal y hy
    rw [range_fderiv_reading hκ hψ (hr hy) (hd y hy).1 (hd y hy).2] at h1
    exact (isCompl_map_iff_comap (T.bijective_dAt hw (hd y hy).2) _ _).1 h1

/-- The conclusions of Definition 3.6 (7), (8) at a point `z ∈ Σ`, for all radii `≤ ρ`. -/
def IsGoodRadius (T : TargetCharts α A) (κ : OpenPartialHomeomorph α.dom.S F) (z : α.dom.S)
    (N : Set α.dom.S) (ρ : ℝ) : Prop :=
  closedBall 0 ρ ⊆ κ.target ∧ chartDisc κ ρ ⊆ N ∧
    MapsTo α.u (chartDisc κ ρ) (chartBall (T.chart (α.u z)) 1) ∧ ∀ r, 0 < r → r ≤ ρ →
      IsSliceDisc T κ z α.u r ∧ (∀ y ∈ chartDisc κ r, α.u y ∈ T.slice (α.u z) → y = z) ∧
      ∀ r', 0 < r' → r' < r → ∃ ε > 0, ∀ v : α.dom.S → Q, IsCloseOn T κ z v r ε →
        IsSliceDisc T κ z v r ∧ MapsTo v (chartDisc κ r) (chartBall (T.chart (α.u z)) 2) ∧
        ∃ y ∈ κ.symm '' ball 0 r', v y ∈ T.slice (α.u z) ∧
          ∀ y' ∈ chartDisc κ r, v y' ∈ T.slice (α.u z) → y' = y

theorem IsGoodRadius.mono {κ : OpenPartialHomeomorph α.dom.S F} {z : α.dom.S} {N : Set α.dom.S}
    {ρ ρ' : ℝ} (h : IsGoodRadius T κ z N ρ) (hρ : ρ' ≤ ρ) : IsGoodRadius T κ z N ρ' :=
  have hs := closedBall_subset_closedBall (x := (0 : F)) hρ
  ⟨hs.trans h.1, (image_mono hs).trans h.2.1, h.2.2.1.mono_left (image_mono hs),
    fun r hr hrρ => h.2.2.2 r hr (hrρ.trans hρ)⟩

/-- **Memoir Definition 3.6 (7), (8) at one point of `Σ`.** -/
theorem exists_isGoodRadius [T2Space Q] (hk : 3 ≤ k) (h : IsPartialStabilization α A)
    (T : TargetCharts α A) {z : α.dom.S} (hz : z ∈ A) {κ : OpenPartialHomeomorph α.dom.S F}
    (hκ : IsSmoothChart E2 κ) (hzκ : z ∈ κ.source) (hκ0 : κ z = 0) {N : Set α.dom.S}
    (hN : N ∈ 𝓝 z) : ∃ ρ > 0, IsGoodRadius T κ z N ρ := by
  have hw : α.u z ∈ sliceValues α A := TargetCharts.value_mem hz
  have hψ := T.smooth _ hw
  have h0t : (0 : F) ∈ κ.target := hκ0 ▸ κ.map_source hzκ
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  have hC1 := StableMap.contMDiffAt hk α (h.notMem_nodalPts hz)
  set f : F → E := fun x => T.chart (α.u z) (α.u (κ.symm x)) with hf
  have hc : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_reading hκ hψ h0t (hs0.symm ▸ hC1) (hs0.symm ▸ T.mem_source _ hw)
  have hi : Injective (fderiv ℝ f 0) := (injective_fderiv_reading hκ hψ h0t
    (hs0.symm ▸ hC1.mdifferentiableAt one_ne_zero) (hs0.symm ▸ T.mem_source _ hw)).2
    (hs0.symm ▸ (h.symplectic z hz).1)
  have hH : IsCompl (LinearMap.range (fderiv ℝ f 0 : F →ₗ[ℝ] E)) (T.subspace (α.u z)) := by
    have h1 := range_fderiv_reading hκ hψ h0t
      (hs0.symm ▸ hC1.mdifferentiableAt one_ne_zero) (hs0.symm ▸ T.mem_source _ hw)
    rw [h1, hs0]
    exact T.isCompl z hz
  have hf0 : f 0 = 0 := by simp only [hf, hs0]; exact T.center _ hw
  obtain ⟨r₀, hr₀, -, hT⟩ := exists_transversal_radius hc hf0 hi hH
  -- the disc lies in a good neighbourhood
  have hev : ∀ᶠ y in 𝓝 z, y ∈ N ∧ y ∉ α.dom.nodalPts ∧
      α.u y ∈ chartBall (T.chart (α.u z)) 1 :=
    inter_mem hN (inter_mem
      (α.dom.finite_nodalPts.isClosed.isOpen_compl.mem_nhds (h.notMem_nodalPts hz))
      (T.eventually_mem_chartBall (Or.inr hz) one_pos))
  have hcs : Tendsto κ.symm (𝓝 0) (𝓝 z) := by
    have := κ.continuousAt_symm h0t
    rwa [ContinuousAt, hs0] at this
  obtain ⟨r₁, hr₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (κ.open_target.mem_nhds h0t) (hcs.eventually hev))
  have hsub : closedBall (0 : F) (min r₀ r₁) ⊆ closedBall 0 r₁ :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun y hy => (hball (hsub hy)).1, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball (hsub hy)).2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball (hsub hy)).2.2.2
  intro r hr hrr
  have hrsub : closedBall (0 : F) r ⊆ closedBall 0 r₁ :=
    closedBall_subset_closedBall (hrr.trans (min_le_right _ _))
  have hrt : closedBall (0 : F) r ⊆ κ.target := fun y hy => (hball (hrsub hy)).1
  obtain ⟨hT1, hT2, hT3⟩ := hT r hr (hrr.trans (min_le_left _ _))
  refine ⟨isSliceDisc_of_reading hκ hz hrt (fun y hy => ?_) hT1, ?_, fun r' hr' hrr' => ?_⟩
  · have := (hball (hrsub hy)).2.2
    exact ⟨(StableMap.contMDiffAt hk α this.1).mdifferentiableAt one_ne_zero, this.2.1⟩
  · rintro _ ⟨y, hy, rfl⟩ hyM
    rw [hT2 y hy hyM.2, hs0]
  · obtain ⟨ε, hε, hg⟩ := hT3 r' hr' hrr'
    refine ⟨min ε 1, lt_min hε one_pos, fun v hv => ?_⟩
    obtain ⟨h1, y, hy, hyH, huniq⟩ := hg (fun x => T.chart (α.u z) (v (κ.symm x))) fun y hy =>
      ⟨differentiableAt_reading hκ hψ (hrt hy) (hv y hy).1 (hv y hy).2.1,
        (hv y hy).2.2.1.trans (min_le_left _ _), (hv y hy).2.2.2.trans (min_le_left _ _)⟩
    have hyr : y ∈ closedBall (0 : F) r := ball_subset_closedBall (ball_subset_ball hrr'.le hy)
    refine ⟨isSliceDisc_of_reading hκ hz hrt (fun y hy => ⟨(hv y hy).1, (hv y hy).2.1⟩) h1, ?_,
      κ.symm y, mem_image_of_mem _ hy, ⟨(hv y hyr).2.1, hyH⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(hv x hx).2.1, ?_⟩
      have h2 := (hv x hx).2.2.1.trans (min_le_right _ _)
      have h3 := mem_ball_zero_iff.1 (hball (hrsub hx)).2.2.2.2
      rw [mem_preimage, mem_ball_zero_iff]
      have h4 := norm_add_le (T.chart (α.u z) (v (κ.symm x)) - T.chart (α.u z) (α.u (κ.symm x)))
        (T.chart (α.u z) (α.u (κ.symm x)))
      rw [sub_add_cancel] at h4
      linarith
    · rintro _ ⟨x, hx, rfl⟩ hxM
      rw [huniq x hx hxM.2]

/-- Choice of a common positive bound over a finite set. -/
lemma exists_common_radius {ι : Type*} {B : Set ι} (hB : B.Finite) {P : ι → ℝ → Prop}
    (hP : ∀ i ∈ B, ∀ ρ ρ' : ℝ, ρ' ≤ ρ → P i ρ → P i ρ') (h : ∀ i ∈ B, ∃ ρ > 0, P i ρ) :
    ∃ ρ > 0, ∀ i ∈ B, P i ρ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ B, P i ρ :=
    (hB.eventually_all).2 fun i hi => by
      obtain ⟨ρ, hρ, hPρ⟩ := h i hi
      filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ' using hP i hi ρ ρ' hρ'.2.le hPρ
  obtain ⟨ρ, hρ, hρ0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ0, hρ⟩

/-- **Memoir Definition 3.6 (7), (8)**, with uniform constants.  Let `κ_z` be smooth charts of `S`
centred at the points `z ∈ Σ` and `N_z` neighbourhoods of these points.  There is `r₀ > 0` such
that:

* the closed discs of radius `r₀` about the points of `Σ` lie in the charts and in `N_z`, are
  pairwise disjoint, miss the special points and are mapped by `u` into `R₁(u(z))`;
* (7) for `0 < r ≤ r₀`, `u` is an embedding of the disc `D_z` of radius `r`, transversal to
  `M_{u(z)}`, and `u(y) ∈ M_{u(z)}`, `y ∈ D_z`, only for `y = z`;
* (8) for radii `0 < r'(z) < r(z) ≤ r₀` there is `ε > 0` such that every map `v : S → Q` which is
  `ε`-close to `u` in `C¹` on `D_z` maps `D_z` into `R₂(u(z))`, is an embedding of `D_z` transversal
  to `M_{u(z)}`, and there is exactly one `y ∈ D_z` with `v(y) ∈ M_{u(z)}`; it lies in the open disc
  of radius `r'(z)`. -/
theorem exists_transversal_discs [T2Space Q] (hk : 3 ≤ k) (h : IsPartialStabilization α A)
    (T : TargetCharts α A) (κ : α.dom.S → OpenPartialHomeomorph α.dom.S F)
    (hκ : ∀ z ∈ A, IsSmoothChart E2 (κ z) ∧ z ∈ (κ z).source ∧ κ z z = 0)
    (N : α.dom.S → Set α.dom.S) (hN : ∀ z ∈ A, N z ∈ 𝓝 z) :
    ∃ r₀ > 0, (∀ z ∈ A, closedBall 0 r₀ ⊆ (κ z).target ∧ chartDisc (κ z) r₀ ⊆ N z ∧
        Disjoint (chartDisc (κ z) r₀) α.dom.special ∧
        MapsTo α.u (chartDisc (κ z) r₀) (chartBall (T.chart (α.u z)) 1)) ∧
      (A.PairwiseDisjoint fun z => chartDisc (κ z) r₀) ∧
      (∀ z ∈ A, ∀ r, 0 < r → r ≤ r₀ → IsSliceDisc T (κ z) z α.u r ∧
        ∀ y ∈ chartDisc (κ z) r, α.u y ∈ T.slice (α.u z) → y = z) ∧
      ∀ r r' : α.dom.S → ℝ, (∀ z ∈ A, 0 < r' z ∧ r' z < r z ∧ r z ≤ r₀) →
        ∃ ε > 0, ∀ z ∈ A, ∀ v : α.dom.S → Q, IsCloseOn T (κ z) z v (r z) ε →
          IsSliceDisc T (κ z) z v (r z) ∧
          MapsTo v (chartDisc (κ z) (r z)) (chartBall (T.chart (α.u z)) 2) ∧
          ∃ y ∈ (κ z).symm '' ball 0 (r' z), v y ∈ T.slice (α.u z) ∧
            ∀ y' ∈ chartDisc (κ z) (r z), v y' ∈ T.slice (α.u z) → y' = y := by
  obtain ⟨U, hU, hUdisj⟩ := h.finite.t2_separation
  obtain ⟨r₀, hr₀, hgood⟩ := exists_common_radius h.finite
    (P := fun z ρ => IsGoodRadius T (κ z) z (N z ∩ (U z ∩ α.dom.specialᶜ)) ρ)
    (fun z _ ρ ρ' hρ hP => hP.mono hρ) fun z hz =>
      exists_isGoodRadius hk h T hz (hκ z hz).1 (hκ z hz).2.1 (hκ z hz).2.2
        (inter_mem (hN z hz) (inter_mem ((hU z).2.mem_nhds (hU z).1)
          (α.dom.special_finite.isClosed.isOpen_compl.mem_nhds (h.notMem_special hz))))
  refine ⟨r₀, hr₀, fun z hz => ⟨(hgood z hz).1, fun y hy => ((hgood z hz).2.1 hy).1,
    disjoint_left.2 fun y hy => ((hgood z hz).2.1 hy).2.2, (hgood z hz).2.2.1⟩, ?_, ?_, ?_⟩
  · intro z hz z' hz' hne
    exact (hUdisj hz hz' hne).mono (fun y hy => ((hgood z hz).2.1 hy).2.1)
      fun y hy => ((hgood z' hz').2.1 hy).2.1
  · intro z hz r hr hrr
    exact ⟨((hgood z hz).2.2.2 r hr hrr).1, ((hgood z hz).2.2.2 r hr hrr).2.1⟩
  · intro r r' hrr
    refine exists_common_radius h.finite
      (P := fun z ε => ∀ v : α.dom.S → Q, IsCloseOn T (κ z) z v (r z) ε →
        IsSliceDisc T (κ z) z v (r z) ∧
        MapsTo v (chartDisc (κ z) (r z)) (chartBall (T.chart (α.u z)) 2) ∧
        ∃ y ∈ (κ z).symm '' ball 0 (r' z), v y ∈ T.slice (α.u z) ∧
          ∀ y' ∈ chartDisc (κ z) (r z), v y' ∈ T.slice (α.u z) → y' = y)
      (fun z _ ε ε' hε hP v hv => hP v (hv.mono hε)) fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hrr z hz
    exact ((hgood z hz).2.2.2 (r z) (h1.trans h2) h3).2.2 (r' z) h1 h2

end Discs

/-- Smooth centred charts of `S` as required in `exists_transversal_discs` exist at all points. -/
theorem exists_domain_charts (X : NodalSurface m) :
    ∃ κ : X.S → OpenPartialHomeomorph X.S E2, ∀ z, IsSmoothChart E2 (κ z) ∧ z ∈ (κ z).source ∧
      κ z z = 0 := by
  choose κ h1 h2 h3 _ _ using fun z : X.S => exists_centred_chart (E := E2) z univ_mem
  exact ⟨κ, fun z => ⟨h1 z, h2 z, h3 z⟩⟩

end GWMemoir.General
