import GWMemoir.General.TopologySlices

/-!
# Stabilizations with slices from a countable set

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1, Lemma 3.2 and §3.4.

A label `(w, Λ, r)` consists of a point `w ∈ Q`, which stands for the chart `e_w` of `Q` at `w`, a linear map
`Λ : E → ℝ²` and a point `r ∈ ℝ²`; it stands for the submanifold `{q | Λ(e_w(q)) = r}` of codimension `2`.

* `IsSliceAt u z ℓ`: `u(z)` lies in the submanifold of `ℓ`, and `u` is transversal to it at `z`.
* **`exists_countable_labels`**: countably many labels suffice: near every point at which `Tu` is injective there are
  points `z` with `IsSliceAt u z ℓ` for one of them.
* **`exists_isStabilization_labels`**: every stable map has a stabilization whose points lie on submanifolds of these
  countably many labels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m n k : ℕ} {δ : ℝ} {X : NodalSurface m} {Y : NodalSurface n}

variable (E Q) in
/-- The labels `(w, Λ, r)` of the submanifolds `{Λ ∘ e_w = r}`. -/
abbrev SliceLabel : Type := Q × (E →L[ℝ] E2) × E2

/-- `u(z)` lies in the submanifold `{Λ ∘ e_w = r}`, and `T(Λ ∘ e_w ∘ u)(z)` is injective. -/
def IsSliceAt (u : X.S → Q) (z : X.S) (ℓ : SliceLabel E Q) : Prop :=
  u z ∈ (chartAt E ℓ.1).source ∧ ℓ.2.1 (chartAt E ℓ.1 (u z)) = ℓ.2.2 ∧ Injective fun ξ : E2 =>
    ℓ.2.1 ((dAt (chartAt E ℓ.1) (u z) : E →L[ℝ] E) ((dAt u z : E2 →L[ℝ] E) ξ))

/-- The condition is invariant under diffeomorphisms. -/
lemma IsSliceAt.map (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞) {u : X.S → Q} {v : Y.S → Q}
    (huv : ∀ x, v (φ x) = u x) {z : X.S} {ℓ : SliceLabel E Q}
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (φ z)) (h : IsSliceAt u z ℓ) : IsSliceAt v (φ z) ℓ := by
  have hd : (dAt u z : E2 →L[ℝ] E) = (dAt v (φ z) : E2 →L[ℝ] E).comp (dAt φ z : E2 →L[ℝ] E2) := by
    rw [← dAt_comp hv (φ.contMDiffAt.mdifferentiableAt (by simp))]
    exact congrArg (fun w : X.S → Q => (dAt w z : E2 →L[ℝ] E)) (funext fun x => (huv x).symm)
  refine ⟨by rw [huv]; exact h.1, by rw [huv]; exact h.2.1, ?_⟩
  have h1 := h.2.2
  rw [huv]
  have h2 : Injective (dAt φ z : E2 →L[ℝ] E2) := by
    intro a b hab
    refine h1 ?_
    simp only [hd, ContinuousLinearMap.comp_apply]
    rw [hab]
  have h3 : Surjective (dAt φ z : E2 →L[ℝ] E2) :=
    (LinearMap.injective_iff_surjective (f := ((dAt φ z : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2))).1 h2
  intro a b hab
  obtain ⟨a', rfl⟩ := h3 a
  obtain ⟨b', rfl⟩ := h3 b
  refine congrArg _ (h1 ?_)
  simp only [hd, ContinuousLinearMap.comp_apply]
  exact hab

private lemma isUnit_of_injective {T : E2 →L[ℝ] E2} (h : Injective T) : IsUnit T :=
  ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨h, (LinearMap.injective_iff_surjective (f := (T : E2 →ₗ[ℝ] E2))).1 h⟩

private lemma isOpen_injective : IsOpen {T : E2 →L[ℝ] E2 | Injective T} := by
  have : {T : E2 →L[ℝ] E2 | Injective T} = {T | IsUnit T} :=
    ext fun T => ⟨isUnit_of_injective, fun h => (ContinuousLinearMap.isUnit_iff_bijective.1 h).1⟩
  rw [this]; exact Units.isOpen

variable (E Q) in
/-- **Countably many labels are enough.** -/
theorem exists_countable_labels [CompactSpace Q] : ∃ 𝓛 : Set (SliceLabel E Q), 𝓛.Countable ∧
    ∀ (m : ℕ) (X : NodalSurface m) (u : X.S → Q) (z : X.S), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z →
      Injective (dAt u z : E2 →L[ℝ] E) → ∀ N ∈ 𝓝 z, ∀ Z : Set Q, Z.Finite →
        ∃ y ∈ N, u y ∉ Z ∧ ∃ ℓ ∈ 𝓛, IsSliceAt u y ℓ := by
  classical
  obtain ⟨W, hW⟩ := isCompact_univ.elim_nhds_subcover (fun q : Q => (chartAt E q).source)
    fun q _ => (chartAt E q).open_source.mem_nhds (mem_chart_source E q)
  obtain ⟨C, hCc, hCd⟩ := TopologicalSpace.exists_countable_dense (E →L[ℝ] E2)
  obtain ⟨R, hRc, hRd⟩ := TopologicalSpace.exists_countable_dense E2
  refine ⟨(W : Set Q) ×ˢ C ×ˢ R, W.countable_toSet.prod (hCc.prod hRc), fun m X u z hu hinj N hN Z hZ => ?_⟩
  obtain ⟨w, hwW, hw⟩ := mem_iUnion₂.1 (hW.2 (mem_univ (u z)))
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, -⟩ := exists_centred_chart (E := E2) z univ_mem
  have hψ : IsSmoothChart E (chartAt E w) := isSmoothChart_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas w)
  set ψ := chartAt E w
  have ht : ∀ y : E2, y ∈ κ.target := fun y => hκt ▸ mem_univ y
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  let f : E2 → E := fun y => ψ (u (κ.symm y))
  have hf : ContDiffAt ℝ 1 f 0 := contDiffAt_reading hκ hψ (ht 0) (hs0.symm ▸ hu) (hs0.symm ▸ hw)
  have hfi : Injective (fderiv ℝ f 0) := (injective_fderiv_reading hκ hψ (ht 0)
    (hs0.symm ▸ hu.mdifferentiableAt one_ne_zero) (hs0.symm ▸ hw)).2 (hs0.symm ▸ hinj)
  -- a linear map of the dense set, transversal to `Tf(0)`
  obtain ⟨Λ, hΛC, hΛ⟩ : ∃ Λ ∈ C, Injective (Λ.comp (fderiv ℝ f 0)) := by
    obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f 0 : E2 →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 hfi)
    have ho : IsOpen {Λ : E →L[ℝ] E2 | Injective (Λ.comp (fderiv ℝ f 0))} :=
      isOpen_injective.preimage ((ContinuousLinearMap.compL ℝ E2 E E2).flip (fderiv ℝ f 0)).continuous
    obtain ⟨Λ, h1, h2⟩ := hCd.inter_open_nonempty _ ho ⟨LinearMap.toContinuousLinearMap T, fun a b hab => by
      have h3 : ∀ x, T (fderiv ℝ f 0 x) = x := fun x => LinearMap.congr_fun hT x
      exact (h3 a).symm.trans (Eq.trans hab (h3 b))⟩
    exact ⟨Λ, h2, h1⟩
  let g : E2 → E2 := fun y => Λ (f y)
  have hg : ContDiffAt ℝ 1 g 0 := Λ.contDiff.contDiffAt.comp 0 hf
  have hgd : ∀ y, DifferentiableAt ℝ f y → fderiv ℝ g y = Λ.comp (fderiv ℝ f y) := fun y hy =>
    (Λ.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hg0 : Injective (fderiv ℝ g 0) := by rw [hgd 0 (hf.differentiableAt one_ne_zero)]; exact hΛ
  -- `g` is open at `0`
  have hmap : map g (𝓝 0) = 𝓝 (g 0) :=
    (hg.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ g 0 : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2))).1 hg0))
  -- the points near `0` at which everything holds
  have hsy : ContinuousAt κ.symm 0 := κ.continuousAt_symm (ht 0)
  have e1 : ∀ᶠ y in 𝓝 (0 : E2), κ.symm y ∈ N := hsy.preimage_mem_nhds (by rwa [hs0])
  have e2 : ∀ᶠ y in 𝓝 (0 : E2), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (κ.symm y) :=
    hsy.eventually (by rw [hs0]; exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)
  have e3 : ∀ᶠ y in 𝓝 (0 : E2), u (κ.symm y) ∈ ψ.source :=
    hsy.eventually (p := fun x => u x ∈ ψ.source)
      (by rw [hs0]; exact hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hw))
  have e4 : ∀ᶠ y in 𝓝 (0 : E2), Injective (fderiv ℝ g y) :=
    (hg.continuousAt_fderiv one_ne_zero).preimage_mem_nhds (isOpen_injective.mem_nhds hg0)
  have h5 := (e1.and (e2.and (e3.and e4)))
  have h6 : g '' {y | κ.symm y ∈ N ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (κ.symm y) ∧ u (κ.symm y) ∈ ψ.source ∧
      Injective (fderiv ℝ g y)} ∈ 𝓝 (g 0) := by rw [← hmap]; exact image_mem_map h5
  obtain ⟨O, hO, hOo, h0O⟩ := mem_nhds_iff.1 h6
  obtain ⟨r, hrO, hrR, hrZ⟩ := (hRd.sdiff_finite (hZ.image fun q => Λ (ψ q))).inter_open_nonempty O hOo ⟨_, h0O⟩
  obtain ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩ := hO hrO
  refine ⟨κ.symm y, h1, fun h => hrZ ⟨_, h, rfl⟩, ⟨w, Λ, g y⟩, ⟨hwW, hΛC, hrR⟩, h3, rfl, ?_⟩
  have hmd := h2.mdifferentiableAt one_ne_zero
  rw [hgd y (differentiableAt_reading hκ hψ (ht y) hmd h3), fderiv_reading hκ hψ (ht y) hmd h3] at h4
  have hsurj : Surjective (dAt κ.symm y : E2 →L[ℝ] E2) := by
    have := hκ.dAt_symm_surjective (κ.map_target (ht y))
    rwa [κ.right_inv (ht y)] at this
  intro a b hab
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  exact congrArg _ (h4 hab)

/-- A stabilization can be chosen among the points of a set `P` which is invariant under the automorphisms, if near
the points with injective `Tu` there are points of `P`. -/
theorem exists_isStabilization_mem [T2Space Q] (hk : 3 ≤ k) (α : StableMap om m k δ) {P : Set α.dom.S}
    (hP : ∀ g : StableMap.Iso α α, ∀ z ∈ P, z ∉ α.dom.special → g.φ.φ z ∈ P)
    (hd : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 α.u z → Injective (dAt α.u z : E2 →L[ℝ] E) →
      ∀ N ∈ 𝓝 z, ∀ Z : Set Q, Z.Finite → ∃ y ∈ N, α.u y ∉ Z ∧ y ∈ P) :
    ∃ A, IsStabilization α A ∧ A ⊆ P := by
  have hloc : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hfin : Finite (StableMap.Iso α α) := finite_automorphisms finiteAutOfStableComponents hk α
  suffices hstep : ∀ A, (IsPartialStabilization α A ∧ A ⊆ P) → ∀ x,
      IsUnstableWith α.dom (range α.dom.marked ∪ A) x → ∃ A', (IsPartialStabilization α A' ∧ A' ⊆ P) ∧ A ⊆ A' ∧
        ∃ z ∈ A', z ∈ connectedComponent x ∧ z ∉ range α.dom.marked ∪ A ∪ α.dom.nodalPts by
    obtain ⟨A, ⟨hA, hAP⟩, hst⟩ := exists_hasStableComponents α.dom (finite_range α.dom.marked)
      (Good := fun A => IsPartialStabilization α A ∧ A ⊆ P) (fun _ h => h.1.finite)
      ⟨isPartialStabilization_empty α, empty_subset _⟩ hstep
    exact ⟨A, { hA with stable := hst }, hAP⟩
  rintro A ⟨h, hAP⟩ x hx
  obtain ⟨z₀, hz₀C, hz₀s, hz₀⟩ := exists_symplectic_point_of_unstable α h.finite hx
  have hC1 := StableMap.contMDiffAt hk α fun hn => hz₀s (Or.inr hn)
  -- a point of `P` near `z₀`
  obtain ⟨z, ⟨hzC, hzω⟩, hzu, hzP⟩ := hd z₀ hC1 hz₀.1 _
    (inter_mem (isOpen_connectedComponent.mem_nhds hz₀C) (eventually_isSymplecticAt hC1 hz₀))
    (α.u '' (α.dom.special ∪ A)) ((α.dom.special_finite.union h.finite).image _)
  have hzs : z ∉ α.dom.special := fun hh => hzu (mem_image_of_mem _ (Or.inl hh))
  have hzA : z ∉ A := fun hh => hzu (mem_image_of_mem _ (Or.inr hh))
  set O : Set α.dom.S := range fun g : StableMap.Iso α α => g.φ.φ z with hO
  have hzO : z ∈ O := ⟨1, rfl⟩
  have huO : ∀ y ∈ O, α.u y = α.u z := by
    rintro _ ⟨g, rfl⟩
    exact g.comm z
  have hgO : ∀ g : StableMap.Iso α α, ∀ y ∈ O, g.φ.φ y ∈ O := by
    rintro g _ ⟨g', rfl⟩
    exact ⟨g * g', rfl⟩
  have hmem : ∀ g : StableMap.Iso α α, ∀ y ∈ A ∪ O, g.φ.φ y ∈ A ∪ O := by
    rintro g y (hy | hy)
    · exact Or.inl (h.apply_mem g hy)
    · exact Or.inr (hgO g y hy)
  refine ⟨A ∪ O, ⟨⟨h.finite.union (finite_range _), ?_, fun g => ?_, ?_, ?_, ?_⟩, union_subset hAP ?_⟩,
    subset_union_left, z, Or.inr hzO, hzC, ?_⟩
  · refine disjoint_left.2 ?_
    rintro y (hy | ⟨g, rfl⟩)
    · exact h.notMem_special hy
    · exact aut_notMem_special g hzs
  · refine Subset.antisymm (image_subset_iff.2 (hmem g)) fun y hy => ?_
    exact ⟨g⁻¹.φ.φ y, hmem g⁻¹ y hy, aut_apply_inv_self g y⟩
  · rintro y (hy | hy) y' (hy' | hy') he
    · exact h.one_orbit y hy y' hy' he
    · exact absurd ⟨y, Or.inr hy, he.trans (huO y' hy')⟩ hzu
    · exact absurd ⟨y', Or.inr hy', he.symm.trans (huO y hy)⟩ hzu
    · obtain ⟨g, rfl⟩ := hy
      obtain ⟨g', rfl⟩ := hy'
      exact ⟨g' * g⁻¹, congrArg g'.φ.φ (aut_inv_apply_self g z)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy | hy, rfl⟩ hs
    · exact disjoint_left.1 h.disjoint_image (mem_image_of_mem _ hy) hs
    · rw [huO y hy] at hs
      exact hzu (image_mono subset_union_left hs)
  · rintro y (hy | ⟨g, rfl⟩)
    · exact h.symplectic y hy
    · exact aut_isSymplecticAt hk g hzs hzω
  · rintro _ ⟨g, rfl⟩
    exact hP g z hzP hzs
  · rintro ((hh | hh) | hh)
    · exact hzs (Or.inl hh)
    · exact hzA hh
    · exact hzs (Or.inr hh)

/-- **Lemma 3.2 with slices from a countable set**: for the countable set `𝓛` of labels of
`exists_countable_labels`, every stable map has a stabilization such that `IsSliceAt u z ℓ` holds at each of its
points `z`, for some `ℓ ∈ 𝓛`. -/
theorem exists_isStabilization_labels [T2Space Q] (hk : 3 ≤ k) (α : StableMap om m k δ)
    {𝓛 : Set (SliceLabel E Q)}
    (h𝓛 : ∀ (m : ℕ) (X : NodalSurface m) (u : X.S → Q) (z : X.S), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z →
      Injective (dAt u z : E2 →L[ℝ] E) → ∀ N ∈ 𝓝 z, ∀ Z : Set Q, Z.Finite →
        ∃ y ∈ N, u y ∉ Z ∧ ∃ ℓ ∈ 𝓛, IsSliceAt u y ℓ) :
    ∃ A, IsStabilization α A ∧ ∀ z ∈ A, ∃ ℓ ∈ 𝓛, IsSliceAt α.u z ℓ :=
  exists_isStabilization_mem hk α (P := {z | ∃ ℓ ∈ 𝓛, IsSliceAt α.u z ℓ})
    (fun g _ ⟨ℓ, h1, h2⟩ hz => ⟨ℓ, h1, h2.map g.φ.φ g.comm
      ((StableMap.contMDiffAt hk α fun hn => aut_notMem_special g hz (Or.inr hn)).mdifferentiableAt one_ne_zero)⟩)
    (h𝓛 m α.dom α.u)

/-- On the points of a stabilization over one value of `u` the same label can be used. -/
lemma IsPartialStabilization.isSliceAt_of_eq (hk : 3 ≤ k) {α : StableMap om m k δ} {A : Set α.dom.S}
    (h : IsPartialStabilization α A) {z z' : α.dom.S} (hz : z ∈ A) (hz' : z' ∈ A) (he : α.u z = α.u z')
    {ℓ : SliceLabel E Q} (hℓ : IsSliceAt α.u z ℓ) : IsSliceAt α.u z' ℓ := by
  obtain ⟨g, rfl⟩ := h.one_orbit z hz z' hz' he
  exact hℓ.map g.φ.φ g.comm ((StableMap.contMDiffAt hk α (h.notMem_nodalPts hz')).mdifferentiableAt one_ne_zero)

end GWMemoir.General
