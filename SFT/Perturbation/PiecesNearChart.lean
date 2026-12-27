/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.VisibleLimitsLift
import SFT.Perturbation.PieceLimitsTransition

/-!
# Limits of identifications which agree up to depths tending to infinity

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2–9.3 and §18.1.

Let `X`, `X'` be charts of the space of buildings, `p_n → X.center`, `p'_n → X'.center` sequences of parameters, and `f_n` isomorphisms of the
domains of `Ψ(p_n)` and `Ψ'(p'_n)` along which the maps agree up to depths `ℓ_n → ∞`.

* **`ChartData.exists_iso_points`**: if the centres have the same numbers `(A, χ, m)` and the same number of negative punctures, then the `f_n`
  have a limit `g`, an isomorphism of the centres, and `f_n` maps points `w_n → g⁻¹(z)` to given points `z_n → z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData BuildingLim NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X X' : ChartData δ}

/-- A sequence which converges to a point of a component lies in this component eventually. -/
theorem exists_tendsto_sigma {ι I : Type*} {l : Filter ι} {S : I → Type*} [∀ c, TopologicalSpace (S c)] {z : ι → Σ c, S c} {c : I} {z₀ : S c} (hz : Tendsto z l (𝓝 ⟨c, z₀⟩)) :
    ∃ z' : ι → S c, Tendsto z' l (𝓝 z₀) ∧ ∀ᶠ i in l, z i = ⟨c, z' i⟩ := by
  have hc : ∀ i, ∃ y : S c, z i ∈ range (Sigma.mk c) → z i = ⟨c, y⟩ := fun i => by
    by_cases h : z i ∈ range (Sigma.mk c)
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy.symm⟩
    · exact ⟨z₀, fun h' => absurd h' h⟩
  choose z' hz' using hc
  have h1 : ∀ᶠ i in l, z i = ⟨c, z' i⟩ := (hz.eventually (isOpen_range_sigmaMk.mem_nhds ⟨z₀, rfl⟩)).mono hz'
  exact ⟨z', IsOpenEmbedding.sigmaMk.tendsto_nhds_iff.2 (hz.congr' h1), h1⟩

namespace ChartData

/-- **The limit of the identifications `f_n`**, with the convergence of points. -/
theorem exists_iso_points [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ i, p i ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 X.center)) {p' : ι → X'.Sp 0} (hp' : ∀ i, p' i ∈ X'.O) (hl' : Tendsto p' 𝒰 (𝓝 X'.center))
    {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (f : ∀ i, (glued (p i) (hp i)).dom.Iso (glued (p' i) (hp' i)).dom) (hf : ∀ᶠ i in 𝒰, AgreesAlong (f i) (glued (p i) (hp i)).data (glued (p' i) (hp' i)).data (hidden (p i) (ℓ i)))
    (hinv : (glued X'.center X'.center_mem).data.partInv univ = (glued X.center X.center_mem).data.partInv univ) (hneg : (glued X'.center X'.center_mem).data.neg.ncard = (glued X.center X.center_mem).data.neg.ncard) :
    ∃ g : Building.Iso (bld X.hB) (bld X'.hB), ∀ (z : ι → (NodedSurface.sigma X'.Y).S) (z₀ : (NodedSurface.sigma X'.Y).S), Tendsto z 𝒰 (𝓝 z₀) → z₀ ∉ X'.B.punct → z₀ ∉ (NodedSurface.sigma X'.Y).nodalPts →
      ∃ w : ι → (NodedSurface.sigma X.Y).S, Tendsto w 𝒰 (𝓝 (g.φ.φ.symm z₀)) ∧ ∀ᶠ i in 𝒰, w i ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p i).1) ∧ (f i).φ (pr (p i) (w i)) = pr (p' i) (z i) := by
  have S := glueSeq_of_tendsto hp X.center_mem hl
  have S' := glueSeq_of_tendsto hp' X'.center_mem hl'
  obtain ⟨F, r1, r3⟩ := S.exists_iso_of_visible_lift X.hβ X'.hβ S' (isBuilding X.center_mem) (isBuilding X'.center_mem) hℓ f
    (hf.mono fun i h => ⟨isBuilding (hp i), isBuilding (hp' i), h⟩) hinv hneg
  obtain ⟨Θ, hΘ⟩ := X.exists_isoCenter
  obtain ⟨Θ', hΘ'⟩ := X'.exists_isoCenter
  let F₁ : Building.Iso (glued X.center X.center_mem) (glued X'.center X'.center_mem) := Building.Iso.ofRel (α := glued X.center X.center_mem) (β := glued X'.center X'.center_mem) F r1
  refine ⟨(Θ.trans F₁).trans Θ'.symm, fun z z₀ hz h1 h2 => ?_⟩
  obtain ⟨c', z₀⟩ := z₀
  obtain ⟨z', hzl, hzc⟩ := exists_tendsto_sigma (S := fun c => (X'.Y c).S) hz
  have hzn : z₀ ∉ General.nodalPts (X'.Y c') := fun h => h2 (mem_nodalPts_sigma.2 h)
  have hinj : ∀ y y', pr X'.center y = pr X'.center y' → y = y' := fun y y' h => Θ'.φ.φ.injective ((hΘ' y).trans (h.trans (hΘ' y').symm))
  have hd : z₀ ∈ (X'.𝓕.𝔅.𝒟 c').dom (gluePar X'.center.1 c') := fun a ha => absurd (by rw [show gluePar X'.center.1 = 0 from gluePar_center X'.v₀]; rfl) ha
  have hlift := isLift_of_tendsto (S'.tendsto.gluePar S'.mem₀ S'.mem c') hd hzn hzl
  have hξ : (X'.𝓕.𝔅.𝒟 c').proj (gluePar X'.center.1 c') z₀ ∉ General.nodalPts ((X'.𝓕.𝔅.𝒟 c').glueC (gluePar X'.center.1 c') _ (X'.𝓕.agrees_parO X'.center c')) := fun h => by
    let ν := unglued (X'.𝓕.agrees_parO X'.center c') ⟨_, h⟩
    have h3 := proj_unglued (hk := X'.𝓕.agrees_parO X'.center c') ⟨_, h⟩
    have h4 := hinj ⟨c', ν.1⟩ ⟨c', z₀⟩ (congrArg (Sigma.mk c') h3)
    have h5 : ν.1 = z₀ := sigma_mk_injective (β := fun c => (X'.Y c).S) h4
    exact hzn (h5 ▸ ν.2)
  obtain ⟨c, t, ξ, q₀, q, b1, b2, b3⟩ := r3 c' _ _ _ _ hlift hξ (mt (S'.mem_punct_iff hlift).1 h1)
  refine ⟨fun i => ⟨c, q i⟩, ?_, ?_⟩
  · have e1 : ((Θ.trans F₁).trans Θ'.symm).φ.φ ⟨c, q₀⟩ = ⟨c', z₀⟩ := by
      refine Θ'.φ.φ.injective ((Θ'.φ.φ.apply_symm_apply _).trans ?_)
      refine Eq.trans (congrArg F.φ (hΘ ⟨c, q₀⟩)) (Eq.trans ?_ (b2.trans (hΘ' ⟨c', z₀⟩).symm))
      exact congrArg (fun y => F.φ (⟨c, y⟩ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center)).S)) b3.proj
    have e2 : ((Θ.trans F₁).trans Θ'.symm).φ.φ.symm ⟨c', z₀⟩ = ⟨c, q₀⟩ := (congrArg _ e1.symm).trans (((Θ.trans F₁).trans Θ'.symm).φ.φ.symm_apply_apply _)
    rw [e2]
    exact (Topology.IsEmbedding.sigmaMk (σ := fun c => (X.Y c).S) (i := c)).continuous.tendsto _ |>.comp b3.lim
  · filter_upwards [b1, b3.eq, b3.mem, hzc] with i d1 d2 d3 d4
    refine ⟨d3, ?_⟩
    rw [d4]
    exact (congrArg (fun y => (f i).φ (⟨c, y⟩ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar (p i).1) (X.𝓕.agrees_parO (p i))).S)) d2.symm).trans d1

end ChartData

end SFT
