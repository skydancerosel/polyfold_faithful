import GWMemoir.P1Cls7Sup
import GWMemoir.P1Cls6
import GWMemoir.AreaHReg

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: differentiability of the holomorphic
chart objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§3.1 (pp. 66–68), for genus `0`, three marked points and `Q = S² = ℙ¹`, `J = jStd`.  The maps
`M_c ∘ exp_{u₀}(η_x)` of the objects over `a = 0` of the ghost-bubble charts are of class
`H³_loc` off the nodal points and only of class `(3, δ₀)` at the nodal points, where they need
not be differentiable (`0 < δ₀ < 2π`).  When the object is `jStd`-holomorphic they are
differentiable on both spheres, the nodal points included: off the nodal points by `H³ ⊂ C¹`,
at the nodal points by Riemann's removable singularity theorem in the holomorphic charts.

## Main results

* **`p1c7_mdiff_of_sobInvHloc`**: on a surface whose charts map onto `ℝ²`, a continuous map
  `U` into `S²` whose chart reading is of class
  `H³_loc` at `x` (`SobInvHloc 3`) is differentiable at `x` (`areaH_contDiffAt_of_sobInvAt`);
* **`p1c7_mdiff_rem`**: the removable singularity at a zero of a holomorphic chart `σ_s`;
  **`p1c7_mdiff_all`**: a continuous holomorphic `h : S² → S²` differentiable off `±e₂` is
  differentiable everywhere;
* **`p1c7_mdiff_pt2`**: a map `h : S² → S²` with `∂̄_{jStd} h = 0`, differentiable off `e₂` and
  continuous at `e₂`, is differentiable at `e₂` (in the charts `σ₋₁` at `e₂` and `σ_{±1}` at
  `h(e₂)` it is complex differentiable on a punctured disc and continuous at its centre;
  `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`);
* **`p1c7_map0_mdiff`**: there is `r > 0` such that for every centre `c` and every
  `x ∈ E_{u₀}` with `‖x‖ < r`, if `∂̄_{jStd}(M_c ∘ exp_{u₀}(η_x)) = 0` then this map is
  differentiable at every point of both spheres;
* `p1c7_mdiff_pt2_hyps`: the hypotheses of `p1c7_mdiff_pt2` are met by every Möbius map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. `H³_loc ⊂ C¹` for maps into `S²` -/

/-- **`H³_loc ⊂ C¹` for maps into `S²`**: on a surface `M` whose charts map onto `ℝ²`, a
continuous map `U : M → S²` whose reading `φ_{U(x)} ∘ U` is of class `SobInvHloc 3` at `x` is
differentiable at `x`. -/
theorem p1c7_mdiff_of_sobInvHloc {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M]
    (hX : ∀ x : M, (extChartAt 𝓘(ℝ, E2) x).target = univ) {U : M → S2} (hU : Continuous U)
    {x : M} (h : SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) (U x) (U y)) x) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U x := by
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set φ := extChartAt 𝓘(ℝ, E2) (U x) with hφ
  have hcs : Continuous ψ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [hX] at this
    exact continuousOn_univ.1 this
  set O : Set E2 := (fun w => U (ψ.symm w)) ⁻¹' φ.source with hO
  have hOo : IsOpen O := (isOpen_extChartAt_source (U x)).preimage (hU.comp hcs)
  have hxO : ψ x ∈ O := by
    change U (ψ.symm (ψ x)) ∈ φ.source
    rw [ψ.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source _
  have hgc : ContinuousOn ((fun y => φ (U y)) ∘ ψ.symm) O := fun w hw =>
    (ContinuousAt.comp (g := φ) (f := fun w => U (ψ.symm w)) (continuousAt_extChartAt' hw)
      (hU.comp hcs).continuousAt).continuousWithinAt
  have hg := areaH_contDiffAt_of_sobInvAt sobInv_LE2 (le_refl 3) (hOo.mem_nhds hxO) hgc h
  have hd : DifferentiableAt ℝ ((fun y => φ (U y)) ∘ ψ.symm) (ψ x) :=
    hg.differentiableAt one_ne_zero
  rw [mdifferentiableAt_iff]
  exact ⟨hU.continuousAt, hd.differentiableWithinAt⟩

/-! ## 2. The removable singularity at `e₂` -/

/-- **Removable singularity** at a point `y₀` where a holomorphic chart `σ_s` of `S²` vanishes:
a map `h : S² → S²` with `∂̄_{jStd} h = 0`, continuous at `y₀` and differentiable on a punctured
neighbourhood of `y₀`, is differentiable at `y₀`. -/
theorem p1c7_mdiff_rem {s : ℝ} (hs : s ^ 2 = 1) {y₀ : S2} (hτs : y₀ ∈ (holChart s hs).source)
    (hτ0 : holChart s hs y₀ = 0) {h : S2 → S2} (hc : ContinuousAt h y₀)
    (hd : ∀ᶠ y in 𝓝 y₀, y ≠ y₀ → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
    (hcr : sphere3.dbar jStd h = 0) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y₀ := by
  set τ := holChart s hs with hτ
  have hτ0' : τ.symm 0 = y₀ := by rw [← hτ0]; exact τ.left_inv hτs
  obtain ⟨s', hs', hmem⟩ : ∃ s' : ℝ, ∃ hs' : s' ^ 2 = 1, h y₀ ∈ (holChart s' hs').source := by
    rcases p1cls_mem_source_or (h y₀) with h1 | h1
    exacts [⟨1, by norm_num, h1⟩, ⟨-1, by norm_num, h1⟩]
  set σ := holChart s' hs' with hσ
  set F : ℂ → ℂ := fun z => σ (h (τ.symm z)) with hF
  have hτsc : Continuous τ.symm := (contMDiff_holChart_symm s hs).continuous
  have hcomp : ContinuousAt (fun z => h (τ.symm z)) 0 := by
    have : ContinuousAt h (τ.symm 0) := by rw [hτ0']; exact hc
    exact this.comp hτsc.continuousAt
  have hmem0 : h (τ.symm 0) ∈ σ.source := by rw [hτ0']; exact hmem
  obtain ⟨W, hWsub, hWo, hy₀W⟩ := _root_.mem_nhds_iff.1 hd
  set V : Set ℂ := (fun z => h (τ.symm z)) ⁻¹' σ.source ∩ τ.symm ⁻¹' W with hVdef
  have hV : V ∈ 𝓝 (0 : ℂ) := Filter.inter_mem
    (hcomp.preimage_mem_nhds (σ.open_source.mem_nhds hmem0))
    (hτsc.continuousAt.preimage_mem_nhds (hWo.mem_nhds (by rw [hτ0']; exact hy₀W)))
  have hdiffV : DifferentiableOn ℂ F (V \ {0}) := fun z hz => by
    have hz0 : τ.symm z ≠ y₀ := fun e => hz.2 (by
      have h1 := congrArg τ e
      rw [τ.right_inv (mem_univ z), hτ0] at h1
      exact h1)
    exact (p1h_differentiableAt_chart hs hs' (hWsub hz.1.2 hz0) hz.1.1
      (p1h_holo_of_dbar hcr _)).differentiableWithinAt
  have hFc : ContinuousAt F 0 :=
    ContinuousAt.comp (g := σ) (f := fun z => h (τ.symm z)) (σ.continuousAt hmem0) hcomp
  have hFd : DifferentiableAt ℂ F 0 :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hV).1
      ⟨hdiffV, hFc⟩).differentiableAt hV
  have hFm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (τ y₀) := by
    rw [hτ0]; exact mdifferentiableAt_iff_differentiableAt.2 (hFd.restrictScalars ℝ)
  have hcompm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => σ.symm (F (τ y))) y₀ :=
    ((mdifferentiable_holChart_symm s' hs') _).comp y₀
      (hFm.comp y₀ (holChart_holo s hs y₀ hτs).1)
  refine hcompm.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ τ.source ∧ h y ∈ σ.source :=
    Filter.Eventually.and (τ.open_source.mem_nhds hτs)
      (hc.preimage_mem_nhds (σ.open_source.mem_nhds hmem))
  filter_upwards [hev] with y hy
  change h y = σ.symm (σ (h (τ.symm (τ y))))
  rw [τ.left_inv hy.1, σ.left_inv hy.2]

/-- **Removable singularity at `e₂`**: a map `h : S² → S²` with `∂̄_{jStd} h = 0`,
differentiable at every point other than `e₂` and continuous at `e₂`, is differentiable at
`e₂`. -/
theorem p1c7_mdiff_pt2 {h : S2 → S2} (hc : ContinuousAt h (pt 2))
    (hd : ∀ y, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
    (hcr : sphere3.dbar jStd h = 0) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h (pt 2) :=
  p1c7_mdiff_rem (by norm_num) pt2_mem_holChart_neg_source holChart_neg_pt2 hc
    (Eventually.of_forall hd) hcr

/-- `-e₂` lies in the source of `σ₁`. -/
lemma p1c7_negpt2_mem_source : -pt 2 ∈ (holChart 1 (by norm_num)).source := by
  change (1 : ℝ) * ((-pt 2 : S2) : E3) 2 ≠ 1
  change (1 : ℝ) * (-(pt 2 : S2) : E3) 2 ≠ 1
  simp [pt]
  norm_num

/-- `σ₁(-e₂) = 0`. -/
lemma p1c7_holChart_one_negpt2 : holChart 1 (by norm_num) (-pt 2) = 0 := by
  change stereoC 1 (-pt 2) = 0
  simp [stereoC, pt]

lemma p1c7_pt2_ne_neg : (pt 2 : S2) ≠ -pt 2 := fun e => by
  have := p1c7_dist_neg (pt 2 : S2)
  rw [← e, dist_self] at this
  norm_num at this

/-- **Holomorphic maps differentiable off `±e₂` are differentiable**: a continuous map
`h : S² → S²` with `∂̄_{jStd} h = 0`, differentiable at every point other than `e₂` and `-e₂`, is
differentiable at every point. -/
theorem p1c7_mdiff_all {h : S2 → S2} (hc : Continuous h) (hcr : sphere3.dbar jStd h = 0)
    (hd : ∀ y, y ≠ pt 2 → y ≠ -pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := by
  by_cases h2 : y = pt 2
  · subst h2
    refine p1c7_mdiff_rem (by norm_num) pt2_mem_holChart_neg_source holChart_neg_pt2
      hc.continuousAt ?_ hcr
    filter_upwards [isOpen_ne.mem_nhds p1c7_pt2_ne_neg] with y hy hy2 using hd y hy2 hy
  by_cases h3 : y = -pt 2
  · subst h3
    refine p1c7_mdiff_rem (by norm_num) p1c7_negpt2_mem_source p1c7_holChart_one_negpt2
      hc.continuousAt ?_ hcr
    filter_upwards [isOpen_ne.mem_nhds (Ne.symm p1c7_pt2_ne_neg)] with y hy hy2 using hd y hy hy2
  exact hd y h2 h3

/-- **The hypotheses of `p1c7_mdiff_pt2` are met** by every Möbius map `M_p`. -/
theorem p1c7_mdiff_pt2_hyps (p : p1Conf3) :
    ContinuousAt (p1Mob p) (pt 2) ∧
      (∀ y, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y) ∧
      sphere3.dbar jStd (p1Mob p) = 0 := by
  obtain ⟨hd, hcr, -⟩ := p1cls_mob_near_hyps (p1MobAut p)
  exact ⟨(contMDiff_p1Mob_left p).continuous.continuousAt, fun y _ => hd y, hcr⟩

/-! ## 3. The maps over `a = 0` -/

section Map0

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (L : LocalAddition E2 S2)

lemma p1c7_inl_not_nodal {y : S2} (hy : y ≠ pt 2) :
    (Sum.inl y : twoSpheres.S) ∉ twoSpheres.nodalPts := fun hn => by
  rcases twoSpheres_nodal_cases hn with e | e
  · exact hy (Sum.inl_injective e)
  · exact Sum.inl_ne_inr e

lemma p1c7_inr_not_nodal {y : S2} (hy : y ≠ pt 2) :
    (Sum.inr y : twoSpheres.S) ∉ twoSpheres.nodalPts := fun hn => by
  rcases twoSpheres_nodal_cases hn with e | e
  · exact Sum.inr_ne_inl e
  · exact hy (Sum.inr_injective e)

/-- **The holomorphic maps over `a = 0` are differentiable**: there is `r > 0` such that for
every centre `c` and every `x ∈ E_{u₀}` with `‖x‖ < r`, if `u = M_c ∘ exp_{u₀}(η_x)` satisfies
`∂̄_{jStd} u = 0`, then `u` is differentiable at every point of the main and of the ghost
sphere. -/
theorem p1c7_map0_mdiff : ∃ r > 0, ∀ (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0),
    ‖x‖ < r → (∀ z, twoSpheres.dbar jStd (p1NMap0 L c (p1NEta hA δ h0 hmono hD x)) z = 0) →
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) ∘ Sum.inl) y) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1NMap0 L c (p1NEta hA δ h0 hmono hD x) ∘ Sum.inr) y) := by
  obtain ⟨r, hr, hsm⟩ := p1nz_exists_small_eta hA δ h0 hmono hD L
  refine ⟨r, hr, fun c x hx hcr => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hs := hsm x hx
  have hM := contMDiff_p1Mob_left c
  set U := p1NMap0 L c (p1NEta hA δ h0 hmono hD x) with hU
  have hUc : Continuous U := p1nz_continuous hA L hM hc hs
  have hoff : ∀ z, z ∉ twoSpheres.nodalPts → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U z :=
    fun z hz => p1c7_mdiff_of_sobInvHloc twoSpheres_target hUc
      (p1nz_sobInvHloc_chart hA L hM hc hrep hs hz (U z) (mem_extChartAt_source _))
  have hinl : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inl S2 S2) :=
    (ContMDiff.inl (n := ∞)).mdifferentiable (by simp)
  have hinr : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inr S2 S2) :=
    (ContMDiff.inr (n := ∞)).mdifferentiable (by simp)
  have hcrl : sphere3.dbar jStd (U ∘ Sum.inl) = 0 := funext fun y =>
    (p1nc_dbar_inl U y).symm.trans (hcr _)
  have hcrr : sphere3.dbar jStd (U ∘ Sum.inr) = 0 := funext fun y =>
    (p1nc_dbar_inr U y).symm.trans (hcr _)
  have hdl : ∀ y, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (U ∘ Sum.inl) y :=
    fun y hy => (hoff _ (p1c7_inl_not_nodal hy)).comp y (hinl y)
  have hdr : ∀ y, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (U ∘ Sum.inr) y :=
    fun y hy => (hoff _ (p1c7_inr_not_nodal hy)).comp y (hinr y)
  refine ⟨fun y => ?_, fun y => ?_⟩
  · by_cases hy : y = pt 2
    · subst hy
      exact p1c7_mdiff_pt2 (hUc.comp continuous_inl).continuousAt hdl hcrl
    · exact hdl y hy
  · by_cases hy : y = pt 2
    · subst hy
      exact p1c7_mdiff_pt2 (hUc.comp continuous_inr).continuousAt hdr hcrr
    · exact hdr y hy

end Map0

end GWMemoir
