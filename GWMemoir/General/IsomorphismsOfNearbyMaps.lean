import GWMemoir.General.IsomorphismsNearCentre
import GWMemoir.General.GoodFamilyFull

/-!
# Automorphisms of the stable maps near a stable map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.8 (p. 67): the smooth map
`u'` near `u` is chosen so that `(S, j, M, D, u')` has the same automorphism group as
`α = (S, j, M, D, u)`.  Every automorphism of `α` preserves the invariant map `u'`; here the converse is
derived from the compactness result of §3.1, Proposition 3.3.

* `TargetCharts.exists_symplectic_of_isCloseOn`: the condition (6) of Definition 3.1 at the points of
  `Σ` holds for the maps which are `C¹`-close to `u` and have the same values at `Σ`.
* **`GoodDiscs.exists_preserves_of_near`**: for maps `v` which are `C⁰`-close to `u`, equal to `u` on `Σ`
  and `C¹`-close to `u` on the discs `D_z`, every automorphism of `(S, j, M, D)` which preserves `v`
  preserves `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ₀ : ℝ}

/-- **Definition 3.1 (6) is a `C¹`-open condition.** -/
theorem TargetCharts.exists_symplectic_of_isCloseOn {k : ℕ} {α : StableMap om m k δ₀}
    {A : Set α.dom.S} (T : TargetCharts α A) {κ : OpenPartialHomeomorph α.dom.S ℂ}
    (hκ : IsSmoothChart E2 κ) {z : α.dom.S} (hz : z ∈ A) (hzκ : z ∈ κ.source) (h0 : κ z = 0)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) α.u z)
    (hs : IsSymplecticAt om α.dom α.u z) {r : ℝ} (hr : 0 ≤ r) :
    ∃ ε > 0, ∀ v : α.dom.S → Q, v z = α.u z → IsCloseOn T κ z v r ε →
      IsSymplecticAt om α.dom v z := by
  have hw : α.u z ∈ sliceValues α A := TargetCharts.value_mem hz
  have hψ := T.smooth _ hw
  have h0t : (0 : ℂ) ∈ κ.target := h0 ▸ κ.map_source hzκ
  have hs0 : κ.symm 0 = z := by rw [← h0, κ.left_inv hzκ]
  set C : E →L[ℝ] E := (dAt (T.chart (α.u z)).symm (T.chart (α.u z) (α.u z)) : E →L[ℝ] E)
  set K : E2 →L[ℝ] ℂ := (dAt κ z : E2 →L[ℝ] ℂ)
  -- the differential in terms of the reading
  have key : ∀ v : α.dom.S → Q, v z = α.u z → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v z → ∀ w : E2,
      (dAt v z : E2 →L[ℝ] E) w =
        C (fderiv ℝ (fun x => T.chart (α.u z) (v (κ.symm x))) 0 (K w)) := by
    intro v hv hd w
    have h1 := fderiv_reading hκ hψ (u := v) h0t (by rw [hs0]; exact hd)
      (by rw [hs0, hv]; exact T.mem_source _ hw)
    rw [hs0, hv] at h1
    rw [h1]
    have h2 : (dAt κ.symm 0 : ℂ →L[ℝ] E2) (K w) = w := by
      have h3 := hκ.dAt_symm_dAt hzκ w
      rwa [h0] at h3
    change _ = C ((dAt (T.chart (α.u z)) (α.u z) : E →L[ℝ] E) ((dAt v z : E2 →L[ℝ] E)
      ((dAt κ.symm 0 : ℂ →L[ℝ] E2) (K w))))
    rw [h2]
    exact (hψ.dAt_symm_dAt (T.mem_source _ hw) _).symm
  -- positivity for the readings near the one of `u`
  set w₀ : E2 := areaE 0
  have hw₀ : w₀ ≠ 0 := fun h => by
    have := congrArg (fun w : E2 => w 0) h
    simp [w₀, areaE] at this
  let Ψ : (ℂ →L[ℝ] E) → ℝ := fun F => om.form (α.u z) (C (F (K w₀))) (C (F (K (α.dom.j.J z w₀))))
  have hΨ : Continuous Ψ := by fun_prop
  have hpos : 0 < Ψ (fderiv ℝ (fun x => T.chart (α.u z) (α.u (κ.symm x))) 0) := by
    have h1 := hs.2 w₀ hw₀
    rwa [key α.u rfl hu, key α.u rfl hu] at h1
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hΨ.continuousAt.eventually (lt_mem_nhds hpos))
  refine ⟨ε / 2, half_pos hε, fun v hv hc => ?_⟩
  obtain ⟨c1, -, -, c4⟩ := hc 0 (mem_closedBall_self hr)
  rw [hs0] at c1
  have h2 := h (y := fderiv ℝ (fun x => T.chart (α.u z) (v (κ.symm x))) 0) (by
    rw [dist_eq_norm]; exact c4.trans_lt (half_lt_self hε))
  refine isSymplecticAt_of_pos (v := w₀) ?_
  rw [key v hv c1, key v hv c1, hv]
  exact h2

namespace GoodDiscs

variable {α : StableMap om m 3 δ₀} (G : GoodDiscs α)

/-- **The automorphisms of nearby maps.**  There are `ε > 0` and a neighbourhood `N` of `u` in `C(S, Q)`
such that, for `v ∈ N` with `v = u` on `Σ`, `ε`-close to `u` in `C¹` on the discs `D_z`, `z ∈ Σ`, every
automorphism of `(S, j, M, D)` which preserves `v` preserves `u`. -/
theorem exists_preserves_of_near [T2Space Q] : ∃ ε > 0, ∀ᶠ v : C(α.dom.S, Q) in 𝓝 (mapC α),
    (∀ z ∈ G.stabSet, v z = α.u z) → (∀ z ∈ G.stabSet, IsCloseOn G.T (G.κ z) z v G.r ε) →
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) → ∀ p, α.u (F.φ p) = α.u p := by
  obtain ⟨ε, hε, hslice⟩ := G.slice_near
  refine ⟨ε, hε, ?_⟩
  have := G.stab.finite.to_subtype
  have hfin : Finite (stabSurface α G.stabSet).Aut := isStable_stabSurface G.stab
  have hfin' := finite_stableMap_automorphisms le_rfl α
  -- points which separate the elements of `G` and `G*`
  let J : Type := {h : (stabSurface α G.stabSet).Aut × StableMap.Iso α α // G.incl h.2 ≠ h.1}
  have hJ : ∀ i : J, ∃ p ∉ nodalPts α.dom, i.1.2.φ.φ p ≠ i.1.1.1.φ p := fun i => by
    by_contra hcon
    push Not at hcon
    exact i.2 (Subtype.ext (iso_eq_of_eq_off_nodal fun p hp => hcon p hp))
  choose pt hpt hne using hJ
  let K : G.stabSet ⊕ J → Set α.dom.S := Sum.elim (fun z => {z.1}) fun i => {pt i}
  let V : α.dom.Iso α.dom → G.stabSet ⊕ J → Set α.dom.S := fun g => Sum.elim
    (fun z => (G.κ (g.φ z.1)).symm.target ∩ G.κ (g.φ z.1) ⁻¹' ball 0 G.r)
    fun i => {y | y = i.1.1.1.φ (pt i) → g.φ (pt i) = i.1.1.1.φ (pt i)}
  have hr : 0 < G.r := G.r'_pos.trans G.r'_lt
  have key := exists_aut_near_compact (𝒟 := G.𝒟) (u := mapC α) isCutoff_stdCutoff G.glueCharts_map
    (fun x => (α.matching _ _ (pair_mem x)).symm) (stableWith_stableMap α)
    (fun g hg => G.mapsDisks ⟨g, hg⟩) (I := G.stabSet ⊕ J) (K := K)
    (fun i => by rcases i with z | i <;> exact isCompact_singleton)
    (fun i p hp => by
      rcases i with z | i
      · rw [mem_singleton_iff.1 hp]; exact G.stab.notMem_nodalPts z.2
      · rw [mem_singleton_iff.1 hp]; exact hpt i)
    (V := V)
    (fun g hg i p hp => by
      rcases i with z | i
      · rw [mem_singleton_iff.1 hp]
        have hgz : g.φ z.1 ∈ G.stabSet := G.stab.apply_mem ⟨g, hg⟩ z.2
        refine ((G.κ (g.φ z.1)).isOpen_inter_preimage isOpen_ball).mem_nhds
          ⟨G.κ_mem _ hgz, ?_⟩
        rw [mem_preimage, G.κ_zero _ hgz]; exact mem_ball_self hr
      · rw [mem_singleton_iff.1 hp]
        by_cases he : g.φ (pt i) = i.1.1.1.φ (pt i)
        · exact univ_mem' fun y _ => he
        · filter_upwards [isOpen_ne.mem_nhds he] with y hy h using absurd h hy)
    (ρ := 1 / 2) (by norm_num)
  -- the parameters `(0, j, v)`
  have hcont : Continuous fun v : C(α.dom.S, Q) =>
      (((0, α.dom.j, v), (0, α.dom.j, v)) : NearPar α.dom Q × NearPar α.dom Q) := by fun_prop
  filter_upwards [(hcont.tendsto (mapC α)).eventually key, eventually_glueCharts G.glueCharts_map]
    with v hv hc hvS hvC F hF
  let ζ : α.dom.Iso (G.𝒟.glueC 0 α.dom.j agreesOn_j) := glueZeroIso agreesOn_j
  let Φ : NearIso G.𝒟 Neck.stdCutoff G.ψ (0, α.dom.j, v) (0, α.dom.j, v) :=
    { agrees := agreesOn_j
      agrees' := agreesOn_j
      φ := (ζ.symm.trans F).trans ζ
      comm := fun t => by
        obtain ⟨p, rfl⟩ := ζ.φ.surjective t
        have e1 : ((ζ.symm.trans F).trans ζ).φ (ζ.φ p) = G.𝒟.proj 0 (F.φ p) :=
          congrArg (fun q => ζ.φ (F.φ q)) (ζ.φ.symm_apply_apply p)
        refine (congrArg (G.𝒟.gluedMap 0 Neck.stdCutoff G.ψ v) e1).trans ?_
        exact (gluedMap_zero isCutoff_stdCutoff hc _).trans
          ((hF p).trans (gluedMap_zero isCutoff_stdCutoff hc p).symm) }
  have hΦ : ∀ p, Φ.φ.φ (G.𝒟.proj 0 p) = G.𝒟.proj 0 (F.φ p) := fun p =>
    congrArg (fun q => ζ.φ (F.φ q)) (ζ.φ.symm_apply_apply p)
  have hinj : ∀ p p' : α.dom.S, G.𝒟.proj 0 p = G.𝒟.proj 0 p' → p = p' := fun p p' h =>
    ζ.φ.injective h
  obtain ⟨g, hg, h1, -⟩ := hv Φ
  have h2 : ∀ i, ∀ y ∈ K i, F.φ y ∈ V g i := fun i y hy => by
    obtain ⟨y', hy', e⟩ := h1 i y hy
    rw [hinj _ _ ((hΦ y).symm.trans e)]; exact hy'
  -- `F = g` on `Σ`
  have h3 : ∀ z ∈ G.stabSet, F.φ z = g.φ z := fun z hz => by
    have hgz : g.φ z ∈ G.stabSet := G.stab.apply_mem ⟨g, hg⟩ hz
    have ht : closedBall 0 G.r ⊆ (G.κ (g.φ z)).target :=
      (closedBall_subset_closedBall (G.r_le.trans one_le_two)).trans (G.κ_target _ hgz)
    obtain ⟨a1, a2⟩ := h2 (Sum.inl ⟨z, hz⟩) z rfl
    have hd : F.φ z ∈ chartDisc (G.κ (g.φ z)) G.r :=
      (mem_chartDisc_iff ht).2 ⟨a1, ball_subset_closedBall a2⟩
    have hd' : g.φ z ∈ chartDisc (G.κ (g.φ z)) G.r :=
      (mem_chartDisc_iff ht).2 ⟨G.κ_mem _ hgz, by
        rw [G.κ_zero _ hgz]; exact mem_closedBall_self hr.le⟩
    obtain ⟨-, -, y, -, -, hy⟩ := hslice _ hgz v (hvC _ hgz)
    have hs := G.T.mem_slice (TargetCharts.value_mem hgz)
    refine (hy _ hd ?_).trans (hy _ hd' ?_).symm
    · have e0 : α.u (g.φ z) = α.u z := hg z
      rw [hF z, hvS z hz, ← e0]; exact hs
    · rw [hvS _ hgz]; exact hs
  -- `F` is an element of `G*`
  let F' : (stabSurface α G.stabSet).X.Iso (stabSurface α G.stabSet).X :=
    ⟨F.φ, F.holo, fun i => i.elim0, F.nodes⟩
  have hF' : F' ∈ (stabSurface α G.stabSet).Aut := fun _ => by
    change F.φ '' (range α.dom.marked ∪ G.stabSet) = range α.dom.marked ∪ G.stabSet
    rw [image_union, ← range_comp]
    congr 1
    · exact congrArg range (funext fun i => F.marked i)
    · rw [image_congr h3]; exact G.stab.invariant ⟨g, hg⟩
  have h4 : G.incl ⟨g, hg⟩ = ⟨F', hF'⟩ := by
    by_contra hcon
    have h5 := h2 (Sum.inr ⟨(⟨F', hF'⟩, ⟨g, hg⟩), hcon⟩) _ rfl
    exact hne ⟨(⟨F', hF'⟩, ⟨g, hg⟩), hcon⟩ (h5 rfl)
  intro p
  have h5 : g.φ p = F.φ p := congrArg (fun a : (stabSurface α G.stabSet).Aut => a.1.φ p) h4
  rw [← h5]; exact hg p

end GoodDiscs

end GWMemoir.General
