import GWMemoir.LinearCRNodesDense
import GWMemoir.SaSpliceCore

/-!
# An atlas with the neck coordinate of the standard disks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the space
`H^{3,δ₀}_c(S, u*TQ)` (p. 66) and Theorem 2.49 (p. 50), at the constant map `u ≡ q` from two
spheres joined at a node.

The small disk structure `nodeU_stdDisks` of the glued surfaces `S_a` reads the necks in the
coordinate `σ_x(s, t) = σ₋₁⁻¹(e^{-2π(s + 1 + it)})`, `s ≥ 0`.  The neck blocks of an atlas read
them in `σ_j(s + s₀ⱼ, t)`.  Here the shifts are prescribed.

* `saU_exists_sectionAtlas`: the atlas of `exists_sectionAtlas_glue` with prescribed shifts
  `s₀(x)` at the nodal points, for any choice satisfying the neck condition.
* **`saU_exists_glueAtlas_one`**: for the constant map from two spheres there is an atlas with the
  standard neck charts and all shifts `s₀ⱼ = 1`, with gluing data; the neck coordinate of the
  atlas is then that of `nodeU_stdDisks`.
* **`saU_splicing_uncond`**: Theorem 2.49 on `H^{3,δ₀}_c` for such an atlas (the witness of
  `memoir_theorem_2_49_sec_uncond` with `s₀ⱼ = 1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section AtlasGlue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

open NodalSurface

variable {m : ℕ} (X : NodalSurface m)

/-- **An atlas with prescribed neck shifts**: as `exists_sectionAtlas_glue`, with the shift
`s₀ⱼ = σ₀(x_j)` at each nodal point for any `σ₀` satisfying the neck condition. -/
theorem saU_exists_sectionAtlas (u : X.S → Q) (hu : Continuous u)
    (φ₀ : X.S → OpenPartialHomeomorph X.S ℂ) (hφ₀ : ∀ x ∈ X.nodalPts, X.IsHolChart (φ₀ x) x)
    (σ₀ : X.S → ℝ) (hσ₀ : ∀ x ∈ X.nodalPts, ∀ p : ℝ × ℝ, σ₀ x ≤ p.1 →
      expPolar p ∈ (φ₀ x).target ∧ u (X.polar (φ₀ x) p) ∈ (extChartAt 𝓘(ℝ, E) (u x)).source) :
    ∃ A : SectionAtlas (E := E) X u, (∀ j, A.hol j = φ₀ (A.node j)) ∧ Injective A.node ∧
      (∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j) ∧
      ∀ j, A.s0 j = σ₀ (A.node j) := by
  have hN := X.finite_nodalPts
  have hNc : IsClosed X.nodalPts := hN.isClosed
  have := hN.fintype
  set φ : X.nodalPts → OpenPartialHomeomorph X.S ℂ := fun x => φ₀ x.1
  have hφ : ∀ x : X.nodalPts, X.IsHolChart (φ x) x := fun x => hφ₀ x.1 x.2
  set s0 : X.nodalPts → ℝ := fun x => σ₀ x.1
  have hs0 : ∀ x : X.nodalPts, ∀ p : ℝ × ℝ, s0 x ≤ p.1 →
      expPolar p ∈ (φ x).target ∧ u (X.polar (φ x) p) ∈ (extChartAt 𝓘(ℝ, E) (u x)).source :=
    fun x => hσ₀ x.1 x.2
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
        rw [hj]; exact (e.symm j).2), fun j => rfl⟩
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


end AtlasGlue

section TwoSpheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **An atlas with the neck coordinate of the standard disks**: for every `q` the constant map
`u ≡ q` from two spheres joined at a node has an atlas with the standard neck charts `σ₋₁`
(`IsStdNeck`), all shifts `s₀ⱼ = 1`, the gluing charts and gluing data. -/
theorem saU_exists_glueAtlas_one (q : Q) :
    ∃ A : SectionAtlas (E := E) twoSpheres (fun _ => q), IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧
      GlueCharts A ∧ NeckSmooth A ∧ Nonempty (GlueDataN A) ∧ Nonempty (FormGlueN A) := by
  obtain ⟨A, hA, hinj, hav, hs⟩ := saU_exists_sectionAtlas (E := E) twoSpheres (fun _ => q)
    continuous_const nodeChart isHolChart_nodeChart (fun _ => 1)
    fun x _ p _ => ⟨by rcases x with x | x <;> exact mem_univ _, mem_extChartAt_source q⟩
  have hG := glueCharts_of_isStdNeck hA hinj hav
  exact ⟨A, hA, hs, hG, neckSmooth_of_isStdNeck hA, nonempty_glueDataN hG twoSpheres_chartsOnto,
    nonempty_formGlueN hG twoSpheres_chartsOnto⟩

/-- **Theorem 2.49 on `H^{3,δ₀}_c` with the neck coordinate of the standard disks** (witness):
for every `J` and `q`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an
atlas with the standard neck charts and all shifts `s₀ⱼ = 1`, gluing data, and the sc-smooth
splicing `saSplicing` of `H^{3,δ₀}_c` over `{|a| < a₁}`, `0 < a₁ ≤ 1/2`, whose core is an
sc-smooth retract. -/
theorem saU_splicing_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A), (∀ j, A.s0 j = 1) ∧
      0 < saA1 hG ∧ saA1 hG ≤ 1 / 2 ∧
      IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) (univ ×ˢ univ)
        (saSplicing J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff).core := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  exact ⟨A, hsm, G, hA, hG, hs, saA1_pos hG, saA1_le_half hG,
    (saSplicing J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff).isScRetract_core⟩

end TwoSpheres

end GWMemoir
