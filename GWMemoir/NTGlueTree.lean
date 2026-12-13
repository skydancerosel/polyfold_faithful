import GWMemoir.NTGlueData
import GWMemoir.NTDomInst
import GWMemoir.P1NCZGlue

/-!
# Gluing data with necks on every tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3) and
§4 (Proposition 4.23, p. 118, level `0`, `a = 0`), for the trees of round spheres `SphTree` of
`GWMemoir.NTDom`.

On a component carrying both nodal points `±e₂` the two neck charts `σ₋₁`, `σ₁` are onto `ℂ`
and their sources overlap (both contain the equator), so `GlueCharts.disjoint` does not hold
there and `exists_glueDataN` (`GWMemoir.GlueDataNodes`) does not apply.  The caps
`|σ∓| ≤ e^{-2π s₀}` are disjoint as soon as `s₀ > 0`: `|σ₋₁| < 1` on the upper hemisphere and
`|σ₁| < 1` on the lower one.  We choose the atlas with `s₀ ≥ 1` and apply `GWMemoir.NTGlueData`.

* `ntGlue_exists_sectionAtlas`: `exists_sectionAtlas_glue` with the bound `s₀ ≥ c` on the neck
  parameters (same proof, `s₀` replaced by `max s₀ c`).
* `ntGlue_stereo_pos`, `ntGlue_stereo_neg`: `|σ₋₁(w)| < 1 → w₂ > 0`, `|σ₁(w)| < 1 → w₂ < 0`.
* **`SphTree.ntGlueCharts`**: an atlas of a tree with the neck charts `nodeChart`, injective node
  map, closed discs off the nodal points and `s₀ > 0` satisfies `NTGlueCharts`.
* **`SphTree.exists_glueDataN_of_atlas`**, **`SphTree.exists_glueDataN`**: gluing data
  `G : GlueDataN A` with `P1NCZDdNear G` on such atlases, and such atlases exist for every
  tree; **`ntGlue_chain3`** for the chain of three spheres, on which `GlueCharts` holds for no
  atlas with the standard neck charts (`ntGlue_chain3_not_glueCharts`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Atlases with a lower bound on the neck parameters -/

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

open NodalSurface

variable {m : ℕ} (X : NodalSurface m)

/-- **Witness**: an atlas with prescribed holomorphic charts at the nodal points, one neck chart
at each nodal point, closed discs `r² ≤ 1/8` off the nodal points, and neck parameters
`s₀ ≥ c` (the proof of `exists_sectionAtlas_glue`, with `s₀` replaced by `max s₀ c`). -/
theorem ntGlue_exists_sectionAtlas (u : X.S → Q) (hu : Continuous u)
    (φ₀ : X.S → OpenPartialHomeomorph X.S ℂ) (hφ₀ : ∀ x ∈ X.nodalPts, X.IsHolChart (φ₀ x) x)
    (c : ℝ) :
    ∃ A : SectionAtlas (E := E) X u, (∀ j, A.hol j = φ₀ (A.node j)) ∧ Injective A.node ∧
      (∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j) ∧
      ∀ j, c ≤ A.s0 j := by
  have hN := X.finite_nodalPts
  have hNc : IsClosed X.nodalPts := hN.isClosed
  have := hN.fintype
  set φ : X.nodalPts → OpenPartialHomeomorph X.S ℂ := fun x => φ₀ x.1
  have hφ : ∀ x : X.nodalPts, X.IsHolChart (φ x) x := fun x => hφ₀ x.1 x.2
  choose s1 hs1 using fun x : X.nodalPts => exists_neck_s0 (E := E) hu (hφ x)
  let s0 : X.nodalPts → ℝ := fun x => max (s1 x) c
  have hs0 : ∀ x : X.nodalPts, ∀ p : ℝ × ℝ, s0 x ≤ p.1 →
      expPolar p ∈ (φ x).target ∧ u (X.polar (φ x) p) ∈ (extChartAt 𝓘(ℝ, E) (u x.1)).source :=
    fun x p hp => hs1 x p ((le_max_left _ _).trans hp)
  -- the small discs around the nodal points
  set O : X.nodalPts → Set X.S := fun x =>
    (φ x).source ∩ φ x ⁻¹' Metric.ball 0 (Real.exp (-2 * Real.pi * (s0 x + 1)))
  have hOo : ∀ x, IsOpen (O x) := fun x => (φ x).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ x, x.1 ∈ O x := fun x =>
    ⟨(hφ x).1, by rw [mem_preimage, (hφ x).2.1]; exact Metric.mem_ball_self (Real.exp_pos _)⟩
  set K : Set X.S := (⋃ x, O x)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hOo).isClosed_compl.isCompact
  have hKN : ∀ z ∈ K, z ∉ X.nodalPts := fun z hz hzN =>
    hz (mem_iUnion.2 ⟨⟨z, hzN⟩, hxO ⟨z, hzN⟩⟩)
  set e := Fintype.equivFin X.nodalPts
  -- the disc charts away from the nodal points
  have hW : ∀ z : X.S, z ∉ X.nodalPts → ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source ∧
        (extChartAt 𝓘(ℝ, E2) z).symm w ∉ X.nodalPts := by
    intro z hz
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have hsc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) :=
      continuousAt_extChartAt_symm z
    have h2 : (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E) (u z)).source
        ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      refine (hu.continuousAt.comp hsc).preimage_mem_nhds ?_
      rw [Function.comp_apply, extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (u z)
    have h3 : (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' X.nodalPtsᶜ ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      refine hsc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hNc.isOpen_compl.mem_nhds hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem h1 h2) h3)
    exact ⟨ε, hε, fun w hw => ⟨(hball hw).1.1, (hball hw).1.2, (hball hw).2⟩⟩
  choose! ε hε hball using hW
  set U : X.S → Set X.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z ∈ K, z ∈ U z := fun z hz =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z (hKN z hz)])⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => U z) (fun z => hUo z)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hUz y hy⟩)
  have hplace : ∀ z (p : ℝ × ℝ), 0 < ε z → p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 →
      X.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hεz hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hεz.le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    nlinarith
  have hcK : ∀ i : Fin t.card, (t.equivFin.symm i).1.1 ∉ X.nodalPts := fun i =>
    hKN _ (t.equivFin.symm i).1.2
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1.1
    ε := fun i => ε (t.equivFin.symm i).1.1
    ε_pos := fun i => hε _ (hcK i)
    disc_chart := fun i p hp =>
      ⟨(hball _ (hcK i) _ (hplace _ p (hε _ (hcK i)) hp.le)).1,
        (hball _ (hcK i) _ (hplace _ p (hε _ (hcK i)) hp.le)).2.1⟩
    disc_avoid := fun i p hp q hq hmem =>
      (hball _ (hcK i) _ (hplace _ p (hε _ (hcK i)) hp.le)).2.2 ⟨q, hq, hmem⟩
    nn := Fintype.card X.nodalPts
    node := fun j => (e.symm j).1
    hol := fun j => φ (e.symm j)
    s0 := fun j => s0 (e.symm j)
    isHol := fun j => hφ (e.symm j)
    neck_chart := fun j => hs0 (e.symm j)
    node_nodal := fun j => (e.symm j).2
    nodal_node := fun q hq x hx => ⟨e ⟨x, q, hq, hx⟩, by simp⟩
    cover := fun y => ?_ }, fun j => rfl, fun j j' h => e.symm.injective (Subtype.ext h),
      fun i p hp j hj => (hball _ (hcK i) _ (hplace _ p (hε _ (hcK i)) hp)).2.2 (by
        change X.discPt _ _ p ∈ X.nodalPts
        rw [hj]; exact (e.symm j).2), fun j => le_max_right _ _⟩
  by_cases hyK : y ∈ K
  · left
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht hyK)
    obtain ⟨hys, hyb⟩ := hyz
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have hεz := hε z.1 (hKN z.1 z.2)
    set w : E2 := (ε z.1)⁻¹ • (extChartAt 𝓘(ℝ, E2) z.1 y - extChartAt 𝓘(ℝ, E2) z.1 z.1) with hw
    have hwn : ‖w‖ < 1 / 4 := by
      rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
      rw [mem_preimage, Metric.mem_ball] at hyb
      rw [inv_mul_lt_iff₀ hεz]; linarith
    refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
    · have h := norm_sq_single_add_single (w 0) (w 1)
      rw [single_add_single_eq] at h
      simp only [add_sub_cancel_right]
      nlinarith [norm_nonneg w]
    · have hpl : X.place z.1 (ε z.1) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z.1 y := by
        rw [NodalSurface.place]
        simp only [add_sub_cancel_right]
        rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
          add_sub_cancel]
      rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z.1).left_inv hys]
  · right
    obtain ⟨x, hyO⟩ := mem_iUnion.1 (not_not.1 hyK)
    refine ⟨e x, ?_⟩
    simp only [Equiv.symm_apply_apply]
    obtain ⟨hys, hyb⟩ := hyO
    rw [mem_preimage, mem_ball_zero_iff] at hyb
    rcases eq_or_polar_of_small (hφ x) _ hys hyb with h | ⟨p, hp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp.le, h⟩

end Atlas

/-! ## 2. The discs `|σ∓| < 1` lie in opposite open hemispheres -/

section Stereo
/-- `|σ_s(w)|² < 1` reads `w₀² + w₁² < (1 - s w₂)²`. -/
theorem ntGlue_stereo_sq (s : ℝ) (hs : s ^ 2 = 1) (w : S2) (hd : 1 - s * (w : E3) 2 ≠ 0)
    (h : ‖stereoC s (w : E3)‖ < 1) : 1 - (w : E3) 2 ^ 2 < (1 - s * (w : E3) 2) ^ 2 := by
  have hw := S2_sq w
  have hn : Complex.normSq (stereoC s (w : E3)) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (stereoC s (w : E3))]
  have e : Complex.normSq (stereoC s (w : E3)) =
      ((w : E3) 0 ^ 2 + s ^ 2 * (w : E3) 1 ^ 2) / (1 - s * (w : E3) 2) ^ 2 := by
    rw [stereoC, Complex.normSq_mul, Complex.normSq_ofReal]
    have e1 : Complex.normSq (((w : E3) 0 : ℂ) - s * Complex.I * ((w : E3) 1 : ℂ)) =
        (w : E3) 0 ^ 2 + s ^ 2 * (w : E3) 1 ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [e1]
    field_simp
  rw [e, div_lt_one (by positivity)] at hn
  rw [hs] at hn
  linarith

/-- `|σ₋₁(w)| < 1` on the open upper hemisphere only. -/
theorem ntGlue_stereo_pos (w : S2) (hw : w ∈ (ntSgnHol true).source)
    (h : ‖ntSgnHol true w‖ < 1) : 0 < (w : E3) 2 := by
  have hs : (-1 : ℝ) * (w : E3) 2 ≠ 1 := hw
  have hd : 1 - (-1) * (w : E3) 2 ≠ 0 := fun h' => hs (by linarith)
  have := ntGlue_stereo_sq (-1) (by norm_num) w hd h
  have hb := S2_sq w
  nlinarith [sq_nonneg ((w : E3) 0), sq_nonneg ((w : E3) 1)]

/-- `|σ₁(w)| < 1` on the open lower hemisphere only. -/
theorem ntGlue_stereo_neg (w : S2) (hw : w ∈ (ntSgnHol false).source)
    (h : ‖ntSgnHol false w‖ < 1) : (w : E3) 2 < 0 := by
  have hs : (1 : ℝ) * (w : E3) 2 ≠ 1 := hw
  have hd : 1 - 1 * (w : E3) 2 ≠ 0 := fun h' => hs (by linarith)
  have := ntGlue_stereo_sq 1 (by norm_num) w hd h
  have hb := S2_sq w
  nlinarith [sq_nonneg ((w : E3) 0), sq_nonneg ((w : E3) 1)]

end Stereo

/-! ## 3. Trees of spheres -/

namespace SphTree

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} (T : SphTree m) {q : Q}

/-- A point of the cap of a standard neck chart with `s₀ > 0` is a point `w` of the component
of the nodal point with `|σ∓(w)| < 1`. -/
theorem ntGlue_mem_cap {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A)
    {j : Fin A.nn} (hs : 0 < A.s0 j) {vb : Fin (T.k + 1) × Bool} (hvb : A.node j = T.endPt vb)
    {y : T.X.S} (hy : y ∈ ntGlueCap A j) :
    ∃ w ∈ (ntSgnHol vb.2).source, y = NTSph.comp T.k vb.1 w ∧ ‖ntSgnHol vb.2 w‖ < 1 := by
  obtain ⟨hys, hyn⟩ := hy
  rw [hA j, hvb, nodeChart_endPt] at hys hyn
  rw [NTSph.liftChart_source] at hys
  obtain ⟨w, hw, rfl⟩ := hys
  rw [NTSph.liftChart_apply] at hyn
  refine ⟨w, hw, rfl, hyn.trans_lt (Real.exp_lt_one_iff.2 ?_)⟩
  nlinarith [Real.pi_pos]

/-- **The caps of the standard neck charts are disjoint when `s₀ > 0`**: on distinct
components the sources are disjoint; on one component the two nodal points are `e₂` and `-e₂`,
and `|σ₋₁| < 1`, `|σ₁| < 1` hold on opposite open hemispheres. -/
theorem ntGlue_capDisjoint {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A)
    (hinj : Injective A.node) (hs : ∀ j, 0 < A.s0 j) {j j' : Fin A.nn} (h : j ≠ j') :
    Disjoint (ntGlueCap A j) (ntGlueCap A j') := by
  obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal (A.node_nodal j)
  obtain ⟨vb', hvb'⟩ := T.exists_endPt_of_nodal (A.node_nodal j')
  have hne : vb ≠ vb' := fun he => h (hinj (by rw [hvb, hvb', he]))
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨w, hw, rfl, hn⟩ := T.ntGlue_mem_cap hA (hs j) hvb hy
  obtain ⟨w', hw', he, hn'⟩ := T.ntGlue_mem_cap hA (hs j') hvb' hy'
  obtain ⟨h1, rfl⟩ := NTSph.comp_inj.1 he
  have h2 : vb.2 ≠ vb'.2 := fun h2 => hne (Prod.ext h1 h2)
  rcases vb with ⟨v, b⟩
  rcases vb' with ⟨v', b'⟩
  cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false] at h2
  · linarith [ntGlue_stereo_neg w hw hn, ntGlue_stereo_pos w hw' hn']
  · linarith [ntGlue_stereo_pos w hw hn, ntGlue_stereo_neg w hw' hn']

/-- **Atlases of a tree with standard necks, injective node map, closed discs off the nodal
points and `s₀ > 0` satisfy `NTGlueCharts`.** -/
theorem ntGlueCharts {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A)
    (hinj : Injective A.node)
    (hav : ∀ i, ∀ p ∈ closedDisc, ∀ j, T.X.discPt (A.center i) (A.ε i) p ≠ A.node j)
    (hs : ∀ j, 0 < A.s0 j) : NTGlueCharts A where
  target j := by rw [hA j]; exact T.nodeChart_target _
  smooth j := by rw [hA j]; exact T.contMDiffAt_nodeChart _
  smooth_symm j := by rw [hA j]; exact T.contMDiff_nodeChart_symm _
  capDisjoint _ _ h := T.ntGlue_capDisjoint hA hinj hs h
  avoid := hav

/-- **Gluing data on a tree of spheres**: on every atlas with the standard neck charts,
injective node map, closed discs off the nodal points and `s₀ > 0`, there are gluing data with
necks whose changes of charts from the necks to the discs live in `s ≤ s₀ + 1`. -/
theorem exists_glueDataN_of_atlas {A : SectionAtlas (E := E) T.X (fun _ => q)}
    (hA : T.IsStdNeck A) (hinj : Injective A.node)
    (hav : ∀ i, ∀ p ∈ closedDisc, ∀ j, T.X.discPt (A.center i) (A.ε i) p ≠ A.node j)
    (hs : ∀ j, 0 < A.s0 j) : ∃ G : GlueDataN A, P1NCZDdNear G :=
  NTGlue.exists_glueDataN_KDd (T.ntGlueCharts hA hinj hav hs) T.chartsOnto

/-- **Witness**: every tree of spheres has, for every `q`, an atlas of `u ≡ q` with the standard
neck charts, injective node map, closed discs off the nodal points and `s₀ ≥ 1`. -/
theorem exists_ntGlue_atlas (q : Q) :
    ∃ A : SectionAtlas (E := E) T.X (fun _ => q), T.IsStdNeck A ∧ Injective A.node ∧
      (∀ i, ∀ p ∈ closedDisc, ∀ j, T.X.discPt (A.center i) (A.ε i) p ≠ A.node j) ∧
      ∀ j, 1 ≤ A.s0 j :=
  ntGlue_exists_sectionAtlas T.X _ continuous_const T.nodeChart T.isHolChart_nodeChart 1

/-- **Gluing data with necks exist on every tree of spheres**: for every `q` there is an atlas
of `u ≡ q` with the standard neck charts (`IsStdNeck`, hence `NeckSmooth`) satisfying
`NTGlueCharts` and carrying gluing data `G` with `P1NCZDdNear G`. -/
theorem exists_glueDataN (q : Q) :
    ∃ A : SectionAtlas (E := E) T.X (fun _ => q), T.IsStdNeck A ∧ NeckSmooth A ∧
      NTGlueCharts A ∧ ∃ G : GlueDataN A, P1NCZDdNear G := by
  obtain ⟨A, hA, hinj, hav, hs⟩ := T.exists_ntGlue_atlas (E := E) q
  have hs' : ∀ j, 0 < A.s0 j := fun j => lt_of_lt_of_le one_pos (hs j)
  exact ⟨A, hA, T.neckSmooth_of_isStdNeck hA, T.ntGlueCharts hA hinj hav hs',
    T.exists_glueDataN_of_atlas hA hinj hav hs'⟩

end Glue

end SphTree

section Chain3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The point `e₀` of the equator lies in the sources of `σ₋₁` and `σ₁`. -/
theorem ntGlue_pt0_mem_source (b : Bool) : (pt 0 : S2) ∈ (ntSgnHol b).source := by
  have h := nt_pt_coe2 (i := 0) (by decide)
  cases b
  · change (1 : ℝ) * ((pt 0 : S2) : E3) 2 ≠ 1
    rw [h]; norm_num
  · change (-1 : ℝ) * ((pt 0 : S2) : E3) 2 ≠ 1
    rw [h]; norm_num

/-- **`GlueCharts` holds on no atlas of `chain3` with the standard neck charts**: the neck charts
at `e₂` and `-e₂` of the middle sphere both contain `e₀`. -/
theorem ntGlue_chain3_not_glueCharts {q : Q} (A : SectionAtlas (E := E) chain3.X (fun _ => q))
    (hA : chain3.IsStdNeck A) : ¬ GlueCharts A := by
  intro H
  have hn : ∀ b, chain3.endPt (1, b) ∈ chain3.X.nodalPts := by
    intro b
    refine chain3.mem_nodalPts_iff.2 ?_
    cases b
    · exact ⟨⟨1, by decide⟩, false, rfl⟩
    · exact ⟨⟨0, by decide⟩, true, rfl⟩
  have hJ : ∀ b, ∃ j, A.node j = chain3.endPt (1, b) := fun b => by
    obtain ⟨p, hp, hx⟩ := hn b
    exact A.nodal_node p hp _ hx
  obtain ⟨j, hj⟩ := hJ true
  obtain ⟨j', hj'⟩ := hJ false
  have hne : j ≠ j' := by
    rintro rfl
    rw [hj, SphTree.endPt_inj] at hj'
    simp at hj'
  have hd := H.disjoint j j' hne
  rw [hA j, hA j', hj, hj', SphTree.nodeChart_endPt, SphTree.nodeChart_endPt,
    NTSph.liftChart_source, NTSph.liftChart_source] at hd
  exact Set.disjoint_left.1 hd ⟨pt 0, ntGlue_pt0_mem_source true, rfl⟩
    ⟨pt 0, ntGlue_pt0_mem_source false, rfl⟩

/-- **Gluing data with necks on the chain of three spheres** (whose middle sphere carries both
nodal points `±e₂`, so that `GlueCharts` holds on no atlas with the standard neck charts,
`ntGlue_chain3_not_glueCharts`). -/
theorem ntGlue_chain3 (q : Q) :
    ∃ A : SectionAtlas (E := E) chain3.X (fun _ => q), chain3.IsStdNeck A ∧ NeckSmooth A ∧
      NTGlueCharts A ∧ ∃ G : GlueDataN A, P1NCZDdNear G :=
  chain3.exists_glueDataN q

end Chain3

end GWMemoir
