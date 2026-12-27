/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackLimit
import SFT.Building.Fullness
import SFT.Building.ConvergesSpace
import SFT.Perturbation.PieceLimitsTransition

/-!
# Convergent buildings in the coordinates of a chart, with the positions of the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 9.2 and 12.1.

* `ChartData.exists_params_near`: buildings whose classes converge along a filter to the class of the centre of a chart are glued buildings of the chart, with parameters which converge to the centre.
* **`FamTarget.exists_params_transition`**: in the coordinates of a second family at the same building the parameters also converge to the centre, by isomorphisms which map the free puncture `[z]` to `[z]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **Convergence to the centre of a chart**, along a filter. -/
theorem ChartData.exists_params_near {X : ChartData δ} (hX : X.IsFull) {l : Filter ℕ} (hl : l ≤ atTop) {αs : ℕ → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => buildingClass δ (αs i)) l (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ (bld X.hB)))) :
    ∃ p : ℕ → X.Sp 0, Tendsto p l (𝓝 X.center) ∧ ∀ᶠ i in l, ∃ hp : p i ∈ X.O, Nonempty (Building.Iso (X.glued (p i) hp) (αs i)) := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  refine exists_tendsto_of_forall_nhds (S := X.Sp 0) (R := fun i p => ∃ hp : p ∈ X.O, Nonempty (Building.Iso (X.glued p hp) (αs i))) hl fun W hW => ?_
  obtain ⟨W', h0, hW', hc⟩ := _root_.mem_nhds_iff.1 hW
  have h2 : IsOpen {q : X.Space | q.down.1 ∈ W'} := hW'.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
  have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
  have h4 : buildingClass δ (bld X.hB) ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ W'} := ⟨X.centerPt, hc, ((buildingClass_eq_iff _).2 ⟨Φc⟩).symm⟩
  filter_upwards [h.eventually (h3.mem_nhds h4)] with i ⟨q, hq, hq'⟩
  obtain ⟨Θ⟩ := (buildingClass_eq_iff _).1 hq'.symm
  exact ⟨q.down.1, h0 hq, q.down.2, ⟨Θ.symm⟩⟩

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- **A neighbourhood of a free puncture `z`** which contains no other puncture and does not meet the discs at the nodal points. -/
theorem BuildingFamily.exists_nhds_free (𝓕 : BuildingFamily B P F) (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : FreePunct B) : ∃ U : Set (NodedSurface.sigma Y).S, IsOpen U ∧ z.1 ∈ U ∧
    ∀ (p : (𝓕.PSp N hB) 0), ∀ y ∈ U, ∀ z' : FreePunct B, 𝓕.prP p y = 𝓕.prP p z'.1 → z' = z := by
  have hf : (B.punct \ {z.1}).Finite := hB.finite_punct.subset sdiff_subset
  let U : Set (NodedSurface.sigma Y).S := (B.punct \ {z.1})ᶜ ∩ {y | ∀ x : nodalPts (Y y.1), y.2 ∉ (𝓕.𝔅.𝒟 y.1).cdisk x 1}
  have hp : ∀ z : FreePunct B, z.1 ∈ B.punct := fun z => z.2.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  refine ⟨U, hf.isClosed.isOpen_compl.inter ?_, ⟨fun h => h.2 rfl, fun x hx => ?_⟩, fun p y hy z' h => ?_⟩
  · refine isOpen_sigma_iff.2 fun c => ?_
    have : Finite (nodalPts (Y c)) := (finite_nodalPts (Y c)).to_subtype
    have h1 : ((fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) ⁻¹' {y : (NodedSurface.sigma Y).S | ∀ x : nodalPts (Y y.1), y.2 ∉ (𝓕.𝔅.𝒟 y.1).cdisk x 1} : Set (Y c).S) = ⋂ x : nodalPts (Y c), ((𝓕.𝔅.𝒟 c).cdisk x 1)ᶜ := by
      ext y; exact (mem_iInter (x := y) (s := fun x => ((𝓕.𝔅.𝒟 c).cdisk x 1)ᶜ)).symm
    refine h1 ▸ ?_
    exact isOpen_iInter_of_finite fun x => ((𝓕.𝔅.𝒟 c).isClosed_cdisk x le_rfl).isOpen_compl
  · exact disjoint_left.1 (𝓕.𝔅.free_nodal z.1 z.2 z.1.1 x) ⟨0, by simp, by rw [← (𝓕.𝔅.free_hol z.1 z.2).2.1]; exact (𝓕.𝔅.free z.1 z.2).left_inv (𝓕.𝔅.free_hol z.1 z.2).1⟩ ⟨_, hx, rfl⟩
  · have hy' : y ∈ MultiDisks.core 𝓕.𝔅.𝒟 (gluePar p.1) := fun x _ => hy.2 x
    have h1 := MultiDisks.eq_of_proj_eq (𝓕.agrees_parO p) hy' (MultiDisks.core_subset_dom (𝓕.𝔅.free_subset_core _ (free_sub z'))) h
    subst h1
    by_contra hne
    exact hy.1 ⟨hp z', fun h2 => hne (Subtype.ext h2)⟩

variable {X : ChartData δ} {P' F' : Set (NodedSurface.sigma X.Y).S} {N' : ℕ} {𝓕' : BuildingFamily X.B P' F'} {L' : BaseLoops X.B N'} {β' : ℝ → ℝ} {hβ' : IsCutoff β'} {v₀' : (ZSp δ X.hB N') 0}

/-- **The change to a second family at the same building.** The isomorphisms of the glued buildings map `[z]` to `[z]` at the free punctures. -/
theorem FamTarget.exists_params_transition (𝔗 : FamTarget 𝓕' L' hβ' v₀') : ∃ f : X.Sp 0 → (𝓕'.PSp N' X.hB) 0,
    (∀ {ι : Type} {l : Filter ι} {p : ι → X.Sp 0}, Tendsto p l (𝓝 X.center) → (∀ᶠ i in l, p i ∈ X.O) → Tendsto (fun i => f (p i)) l (𝓝 (𝓕'.pZero N' X.hB v₀'))) ∧
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, (∀ m, 0 ≤ (f p).1.1 m) ∧ ∃ hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).punct, (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 ζ).2 ∈ range L'.emb) ∧
      ∃ Ψ : Building.Iso (X.glued p hp) ⟨_, _, hb'⟩, (∀ z ∈ X.B.neg, Ψ.φ.φ (X.𝓕.prP p z) = 𝓕'.prP (f p) z) ∧ ∀ z ∈ X.B.pos, Ψ.φ.φ (X.𝓕.prP p z) = 𝓕'.prP (f p) z := by
  obtain ⟨O, f, G, o1, o2, f0, fs, key, near⟩ := 𝔗.exists_transition_all X.𝓕 X.L X.hβ X.h₀ (Building.Iso.refl _)
  refine ⟨f, fun {ι l p} hp hO => ?_, ?_⟩
  · have h2 := continuousOn_of_isScSmooth fs _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, f0] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨hp, by filter_upwards [hp.eventually (o1.mem_nhds o2), hO] with i a b using ⟨a, fun m => ChartData.r_nonneg b m⟩⟩)
  choose U u1 u2 u3 using fun z : FreePunct X.B => 𝓕'.exists_nhds_free (N := N') X.hB z
  have ff : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have hz : ∀ᶠ p in 𝓝 X.center, ∀ z : FreePunct X.B, ∀ e, G p e → ∀ y ∈ ({z.1} : Set _), ∃ y' ∈ U z, e.φ (X.𝓕.prP p y) = 𝓕'.prP (f p) y' := eventually_all.2 fun z =>
    near isCompact_singleton (disjoint_singleton_left.2 fun h => disjoint_left.1 X.hB.free_nodal (z.2.elim (fun h => Or.inl (Or.inl h)) Or.inr) h) (u1 z) (by rintro _ rfl; exact u2 z)
  filter_upwards [o1.mem_nhds o2, hz] with p hpO hz hp
  obtain ⟨hr, hb', hv, Ψ, hG⟩ := key p hpO (fun m => ChartData.r_nonneg hp m) (ChartData.isBuilding hp) (ChartData.mem_range hp)
  have h1 : ∀ z : FreePunct X.B, (∃ z' : FreePunct X.B, Ψ.φ.φ (X.𝓕.prP p z.1) = 𝓕'.prP (f p) z'.1) → Ψ.φ.φ (X.𝓕.prP p z.1) = 𝓕'.prP (f p) z.1 := fun z ⟨z', h2⟩ => by
    obtain ⟨y', hy', h3⟩ := hz z Ψ.φ hG z.1 rfl
    rw [u3 z (f p) y' hy' z' (h3.symm.trans h2)] at h2
    exact h2
  refine ⟨hr, hb', hv, Ψ, fun z hz => h1 ⟨z, Or.inl hz⟩ ?_, fun z hz => h1 ⟨z, Or.inr hz⟩ ?_⟩
  · obtain ⟨z', h2, h3⟩ := Ψ.neg.subset (mem_image_of_mem _ (show X.𝓕.prP p z ∈ (X.glued p hp).data.neg from ⟨z, hz, rfl⟩))
    exact ⟨⟨z', Or.inl h2⟩, h3.symm⟩
  · obtain ⟨z', h2, h3⟩ := Ψ.pos.subset (mem_image_of_mem _ (show X.𝓕.prP p z ∈ (X.glued p hp).data.pos from ⟨z, hz, rfl⟩))
    exact ⟨⟨z', Or.inr h2⟩, h3.symm⟩

end SFT
