import GWMemoir.General.IsomorphismsOfNearbyMaps
import GWMemoir.General.GoodDiscsRoom

/-!
# Good discs for a map near `u`: the conditions of Theorem 3.8 which are open

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.8 (p. 67): the discs, the
stabilization, the charts and the slices which are chosen for a stable map `α = (S, j, M, D, u)` are also
good data for `α' = (S, j, M, D, u')`, `u'` near `u`, since the conditions are `C⁰`-smallness
conditions, and `C¹`-smallness conditions at the discs around the points of `Σ`.

* `IsStableMapOn α v`, `replaceMap α v h`: the stable map `(S, j, M, D, v)`.
* `GoodDiscs.IsNear G v`: the conditions on `v`; `v = u` at the points of `Σ`, `M` and `|D|`.
* **`GoodDiscs.exists_isNear`**: they hold for all `v` which are close to `u` in `C⁰`, and in `C¹` on the
  discs `D_z`, are equal to `u` at `Σ ∪ M ∪ |D|` and are invariant under the automorphisms of `α`.
* **`GoodDiscs.replace`**: the good discs for `(S, j, M, D, v)`, with the same family of surfaces, the same
  `Σ`, charts, slices, discs, metric and exponential map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ₀ : ℝ}

/-- `(S, j, M, D, v)` is a stable map, `(S, j, M, D)` the noded surface of `α`. -/
structure IsStableMapOn (α : StableMap om m 3 δ₀) (v : C(α.dom.S, Q)) : Prop where
  nodal : ∀ p ∈ α.dom.nodes, ∀ x ∈ p, α.dom.IsClassNear (E := E) 3 δ₀ v x
  regular : ∀ x, (∀ p ∈ α.dom.nodes, x ∉ p) → α.dom.IsHlocNear (E := E) 3 v x
  matching : ∀ x y, s(x, y) ∈ α.dom.nodes → v x = v y
  area_nonneg : ∀ x, 0 ≤ α.dom.area om v x
  stable : ∀ x, α.dom.IsUnstableComponent x → 0 < α.dom.area om v x

/-- The stable map `(S, j, M, D, v)`. -/
abbrev replaceMap (α : StableMap om m 3 δ₀) (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) :
    StableMap om m 3 δ₀ :=
  ⟨α.dom, v, v.continuous, h.nodal, h.regular, h.matching, h.area_nonneg, h.stable⟩

/-- A set which is mapped by a continuous map into `R_{1/4}(w)`, `ψ_w` a chart onto the whole space, has a
closure which is mapped into `R_{1/2}(w)`. -/
lemma mapsTo_closure_chartBall [T2Space Q] {S : Type*} [TopologicalSpace S] {f : S → Q}
    (hf : Continuous f) {ψ : OpenPartialHomeomorph Q E} (hψ : ψ.target = univ) {Y : Set S}
    (h : MapsTo f Y (chartBall ψ (1 / 4))) : MapsTo f (closure Y) (chartBall ψ (1 / 2)) := by
  have h1 : IsCompact (ψ.symm '' closedBall (0 : E) (1 / 4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono (by rw [hψ]
                                                                                   exact subset_univ _))
  have h2 : MapsTo f Y (ψ.symm '' closedBall (0 : E) (1 / 4)) := fun y hy =>
    ⟨ψ (f y), ball_subset_closedBall (h hy).2, ψ.left_inv (h hy).1⟩
  intro y hy
  obtain ⟨e, he, hey⟩ := closure_minimal h2 (h1.isClosed.preimage hf) hy
  have ht : e ∈ ψ.target := by rw [hψ]; exact mem_univ _
  rw [← hey]
  refine ⟨ψ.map_target ht, ?_⟩
  rw [mem_preimage, ψ.right_inv ht]
  exact closedBall_subset_ball (by norm_num) he

namespace GoodDiscs

variable {α : StableMap om m 3 δ₀} (G : GoodDiscs α)

/-- The conclusion of Definition 3.6 (7), (8) for a map `w` on the disc `D_z`. -/
def SliceProperty (z : α.dom.S) (w : α.dom.S → Q) : Prop :=
  IsSliceDisc G.T (G.κ z) z w G.r ∧
    MapsTo w (chartDisc (G.κ z) G.r) (chartBall (G.T.chart (α.u z)) 2) ∧
      ∃ y ∈ (G.κ z).symm '' ball 0 G.r', w y ∈ G.T.slice (α.u z) ∧
        ∀ y' ∈ chartDisc (G.κ z) G.r, w y' ∈ G.T.slice (α.u z) → y' = y

/-- **The conditions on a map `v : S → Q` near `u`** under which the discs, charts and slices of `G` can be
used for `v`. -/
structure IsNear (v : C(α.dom.S, Q)) : Prop where
  eq_stab : ∀ z ∈ G.stabSet, v z = α.u z
  eq_special : ∀ z ∈ α.dom.special, v z = α.u z
  nodal : ∀ x : nodalPts α.dom, MapsTo v (G.family.𝒟.chart x).source
    (chartBall (G.T.chart (α.u x.1)) (1 / 2))
  stab : ∀ z ∈ G.stabSet, MapsTo v (G.κ z).source (chartBall (G.T.chart (α.u z)) (1 / 2))
  symplectic : ∀ z ∈ G.stabSet, IsSymplecticAt om α.dom v z
  mdiff : ∀ z ∈ G.stabSet, ∀ y ∈ closedBall (0 : ℂ) G.r,
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v ((G.κ z).symm y)
  slice_near : ∃ ε > 0, ∀ z ∈ G.stabSet, ∀ w : α.dom.S → Q, (∀ y ∈ closedBall (0 : ℂ) G.r,
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w ((G.κ z).symm y) ∧
    w ((G.κ z).symm y) ∈ (G.T.chart (α.u z)).source ∧
    ‖G.T.chart (α.u z) (w ((G.κ z).symm y)) - G.T.chart (α.u z) (v ((G.κ z).symm y))‖ ≤ ε ∧
    ‖fderiv ℝ (fun x => G.T.chart (α.u z) (w ((G.κ z).symm x))) y -
      fderiv ℝ (fun x => G.T.chart (α.u z) (v ((G.κ z).symm x))) y‖ ≤ ε) → G.SliceProperty z w
  preserves_iff : ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p

/-- **Theorem 3.8, the open conditions**: the maps near `u`, in `C⁰`, and in `C¹` on the discs `D_z`, which
have the same values as `u` at the points of `Σ`, `M`, `|D|` and are invariant under the automorphisms
of `α`, satisfy the conditions. -/
theorem exists_isNear [T2Space Q] (hG : G.HasRoom) : ∃ ε > 0, ∀ᶠ v : C(α.dom.S, Q) in 𝓝 (mapC α),
    (∀ z ∈ G.stabSet, v z = α.u z) → (∀ z ∈ α.dom.special, v z = α.u z) →
    (∀ z ∈ G.stabSet, IsCloseOn G.T (G.κ z) z v G.r ε) →
    (∀ F : α.dom.Iso α.dom, (∀ p, α.u (F.φ p) = α.u p) → ∀ p, v (F.φ p) = v p) → G.IsNear v := by
  obtain ⟨ε₁, hε₁, h1⟩ := G.exists_preserves_of_near
  obtain ⟨ε₂, hε₂, h2⟩ := G.slice_near
  have hr : 0 < G.r := G.r'_pos.trans G.r'_lt
  have h3 : ∀ z ∈ G.stabSet, ∃ ε > 0, ∀ v : α.dom.S → Q, v z = α.u z →
      IsCloseOn G.T (G.κ z) z v G.r ε → IsSymplecticAt om α.dom v z := fun z hz =>
    G.T.exists_symplectic_of_isCloseOn (isSmoothChart_of_isHol (G.κ_hol z hz)) hz (G.κ_mem z hz)
      (G.κ_zero z hz) ((StableMap.contMDiffAt le_rfl α
        (G.stab.notMem_nodalPts hz)).mdifferentiableAt one_ne_zero) (G.stab.symplectic z hz) hr.le
  choose! ε₃ hε₃ h3 using h3
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₁ ∧ ε ≤ ε₂ / 2 ∧ ∀ z ∈ G.stabSet, ε ≤ ε₃ z := by
    have h4 : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c := fun hc =>
      by filter_upwards [Ioc_mem_nhdsGT hc] with _ h using h.2
    exact (h4 hε₁).and ((h4 (half_pos hε₂)).and
      ((eventually_all_finite G.stab.finite).2 fun z hz => h4 (hε₃ z hz)))
  obtain ⟨ε, ⟨c1, c2, c3⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hfn := (finite_nodalPts α.dom).to_subtype
  have e1 : ∀ᶠ v : C(α.dom.S, Q) in 𝓝 (mapC α), ∀ x : nodalPts α.dom,
      MapsTo v (closure (G.family.𝒟.chart x).source) (chartBall (G.T.chart (α.u x.1)) (1 / 2)) :=
    eventually_all.2 fun x => ContinuousMap.eventually_mapsTo isClosed_closure.isCompact
      (isOpen_chartBall' _ _) (mapsTo_closure_chartBall α.continuous
        (G.T.target_univ _ (mem_image_of_mem _ (Or.inl x.2))) (hG.nodal x))
  have e2 : ∀ᶠ v : C(α.dom.S, Q) in 𝓝 (mapC α), ∀ z ∈ G.stabSet,
      MapsTo v (closure (G.κ z).source) (chartBall (G.T.chart (α.u z)) (1 / 2)) :=
    (eventually_all_finite G.stab.finite).2 fun z hz => ContinuousMap.eventually_mapsTo
      isClosed_closure.isCompact (isOpen_chartBall' _ _) (mapsTo_closure_chartBall α.continuous
        (G.T.target_univ _ (mem_image_of_mem _ (Or.inr hz))) (hG.stab z hz))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h1, e1, e2] with v k1 k2 k3 hS hP hC hF
  refine ⟨hS, hP, fun x p hp => k2 x (subset_closure hp), fun z hz p hp => k3 z hz (subset_closure hp),
    fun z hz => h3 z hz v (hS z hz) ((hC z hz).mono (c3 z hz)), fun z hz y hy => (hC z hz y hy).1,
    ⟨ε₂ / 2, half_pos hε₂, fun z hz w hw => h2 z hz w fun y hy => ?_⟩,
    fun F => ⟨k1 hS (fun z hz => (hC z hz).mono c1) F, hF F⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hw y hy
  obtain ⟨-, -, b3, b4⟩ := hC z hz y hy
  refine ⟨a1, a2, ?_, ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (G.T.chart (α.u z) (v ((G.κ z).symm y))) _).trans ?_
    linarith
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (fderiv ℝ (fun x => G.T.chart (α.u z) (v ((G.κ z).symm x))) y) _).trans ?_
    linarith

variable {G} {v : C(α.dom.S, Q)}

lemma IsNear.sliceProperty (n : G.IsNear v) {z : α.dom.S} (hz : z ∈ G.stabSet) :
    G.SliceProperty z v := by
  obtain ⟨ε, hε, h⟩ := n.slice_near
  refine h z hz v fun y hy => ⟨n.mdiff z hz y hy, (n.stab z hz ((G.κ z).map_target
    (G.κ_target z hz (closedBall_subset_closedBall (G.r_le.trans one_le_two) hy)))).1, ?_, ?_⟩
  · rw [sub_self, norm_zero]; exact hε.le
  · rw [sub_self, norm_zero]; exact hε.le

lemma IsNear.sliceValues_eq (n : G.IsNear v) (h : IsStableMapOn α v) :
    sliceValues (replaceMap α v h) G.stabSet = sliceValues α G.stabSet :=
  image_congr fun _ hz => hz.elim (fun hz => n.eq_special _ (Or.inr hz)) fun hz => n.eq_stab _ hz

/-- The charts and the slices, for `v`. -/
def replaceCharts (n : G.IsNear v) (h : IsStableMapOn α v) :
    TargetCharts (replaceMap α v h) G.stabSet where
  chart := G.T.chart
  smooth w hw := G.T.smooth w (n.sliceValues_eq h ▸ hw)
  mem_source w hw := G.T.mem_source w (n.sliceValues_eq h ▸ hw)
  center w hw := G.T.center w (n.sliceValues_eq h ▸ hw)
  target_univ w hw := G.T.target_univ w (n.sliceValues_eq h ▸ hw)
  disjoint := by rw [n.sliceValues_eq h]; exact G.T.disjoint
  subspace := G.T.subspace
  isCompl z hz := by
    have h1 := (n.sliceProperty hz).1.transversal z ⟨0, mem_closedBall_self
      (G.r'_pos.trans G.r'_lt).le, by
        rw [← G.κ_zero z hz]; exact (G.κ z).left_inv (G.κ_mem z hz)⟩
    have hw : α.u z ∈ sliceValues α G.stabSet := TargetCharts.value_mem hz
    have h2 := (isCompl_map_iff_comap (G.T.bijective_dAt hw (q := v z) (by
      rw [n.eq_stab z hz]; exact G.T.mem_source _ hw)) _ _).2 h1
    change IsCompl ((LinearMap.range ((dAt v z : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)).map
      ((dAt (G.T.chart (v z)) (v z) : E →L[ℝ] E) : E →ₗ[ℝ] E)) (G.T.subspace (v z))
    rw [n.eq_stab z hz] at h2 ⊢
    exact h2

lemma SliceProperty.replace (n : G.IsNear v) (h : IsStableMapOn α v) {z : α.dom.S}
    (hz : z ∈ G.stabSet) {w : α.dom.S → Q} (hw : G.SliceProperty z w) :
    IsSliceDisc (replaceCharts n h) (G.κ z) z w G.r ∧
      MapsTo w (chartDisc (G.κ z) G.r) (chartBall ((replaceCharts n h).chart (v z)) 2) ∧
        ∃ y ∈ (G.κ z).symm '' ball 0 G.r', w y ∈ (replaceCharts n h).slice (v z) ∧
          ∀ y' ∈ chartDisc (G.κ z) G.r, w y' ∈ (replaceCharts n h).slice (v z) → y' = y := by
  have e := n.eq_stab z hz
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨⟨?_, h1.isEmbedding, h1.immersion, ?_⟩, ?_, ?_⟩
  · change MapsTo w _ (G.T.chart (v z)).source
    rw [e]; exact h1.mapsTo
  · change ∀ y ∈ chartDisc (G.κ z) G.r,
      IsCompl (LinearMap.range ((dAt w y : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)) (G.T.tangent (v z) (w y))
    rw [e]; exact h1.transversal
  · change MapsTo w _ (chartBall (G.T.chart (v z)) 2)
    rw [e]; exact h2
  · change ∃ y ∈ (G.κ z).symm '' ball 0 G.r', w y ∈ G.T.slice (v z) ∧
      ∀ y' ∈ chartDisc (G.κ z) G.r, w y' ∈ G.T.slice (v z) → y' = y
    rw [e]; exact h3

lemma IsNear.isStabilization (n : G.IsNear v) (h : IsStableMapOn α v) :
    IsStabilization (replaceMap α v h) G.stabSet where
  finite := G.stab.finite
  disjoint_special := G.stab.disjoint_special
  invariant g := G.stab.invariant ⟨g.φ, (n.preserves_iff g.φ).1 g.comm⟩
  one_orbit z hz z' hz' e := by
    obtain ⟨g, hg⟩ := G.stab.one_orbit z hz z' hz'
      ((n.eq_stab z hz).symm.trans (e.trans (n.eq_stab z' hz')))
    exact ⟨⟨g.φ, (n.preserves_iff g.φ).2 g.comm⟩, hg⟩
  disjoint_image := by
    have h1 : v '' G.stabSet = α.u '' G.stabSet := image_congr n.eq_stab
    have h2 : v '' α.dom.special = α.u '' α.dom.special := image_congr n.eq_special
    change Disjoint (v '' G.stabSet) (v '' α.dom.special)
    rw [h1, h2]; exact G.stab.disjoint_image
  symplectic := n.symplectic
  stable := G.stab.stable

/-- **The good discs for `(S, j, M, D, v)`**, `v` near `u`, with the same family of surfaces, the same
stabilization, charts, slices, discs, metric and exponential map. -/
def replace (n : G.IsNear v) (h : IsStableMapOn α v) : GoodDiscs (replaceMap α v h) where
  stabSet := G.stabSet
  stab := n.isStabilization h
  family := G.family
  uniformizing := G.uniformizing
  orient := G.orient
  T := replaceCharts n h
  g := G.g
  flat w hw := G.flat w (n.sliceValues_eq h ▸ hw)
  L := G.L
  ex_eq w hw := G.ex_eq w (n.sliceValues_eq h ▸ hw)
  affine w hw := G.affine w (n.sliceValues_eq h ▸ hw)
  κ := G.κ
  κ_hol := G.κ_hol
  κ_mem := G.κ_mem
  κ_zero := G.κ_zero
  κ_target := G.κ_target
  κ_special := G.κ_special
  κ_image z hz := by
    change MapsTo v _ (G.T.chart (v z)).source
    rw [n.eq_stab z hz]; exact fun p hp => (n.stab z hz hp).1
  r := G.r
  r' := G.r'
  r'_pos := G.r'_pos
  r'_lt := G.r'_lt
  r_le := G.r_le
  disc_disjoint := G.disc_disjoint
  disc_off := G.disc_off
  disc_invariant := G.disc_invariant
  nodal_image x := by
    change MapsTo v _ (chartBall (G.T.chart (v x.1)) 1)
    rw [n.eq_special x.1 (Or.inr x.2)]; exact (n.nodal x).mono_right (chartBall_subset _ (by norm_num))
  nodal_sep := G.nodal_sep
  disc_image z hz := by
    change MapsTo v _ (chartBall (G.T.chart (v z)) 1)
    rw [n.eq_stab z hz]
    refine MapsTo.mono_right ?_ (chartBall_subset _ (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact (n.stab z hz).mono_left (chartDisc_subset_source ((closedBall_subset_closedBall
      (G.r_le.trans one_le_two)).trans (G.κ_target z hz)))
  slice z hz := by
    have h1 := (n.sliceProperty hz).replace n h hz
    refine ⟨h1.1, ?_⟩
    obtain ⟨-, -, y, -, -, hy⟩ := h1
    intro y' hy' hs
    have hd : z ∈ chartDisc (G.κ z) G.r := ⟨0, mem_closedBall_self
      (G.r'_pos.trans G.r'_lt).le, by
        rw [← G.κ_zero z hz]; exact (G.κ z).left_inv (G.κ_mem z hz)⟩
    exact (hy y' hy' hs).trans (hy z hd ((replaceCharts n h).mem_slice
      (TargetCharts.value_mem hz))).symm
  slice_near := by
    obtain ⟨ε, hε, h1⟩ := n.slice_near
    refine ⟨ε, hε, fun z hz w hw => (h1 z hz w ?_).replace n h hz⟩
    change ∀ y ∈ closedBall (0 : ℂ) G.r, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w ((G.κ z).symm y) ∧
      w ((G.κ z).symm y) ∈ (G.T.chart (v z)).source ∧
      ‖G.T.chart (v z) (w ((G.κ z).symm y)) - G.T.chart (v z) (v ((G.κ z).symm y))‖ ≤ ε ∧
      ‖fderiv ℝ (fun x => G.T.chart (v z) (w ((G.κ z).symm x))) y -
        fderiv ℝ (fun x => G.T.chart (v z) (v ((G.κ z).symm x))) y‖ ≤ ε at hw
    rwa [n.eq_stab z hz] at hw

end GoodDiscs

end GWMemoir.General
