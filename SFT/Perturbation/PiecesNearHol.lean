/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PieceLimitsTransition

/-!
# Transitions near the centre, with points and with the support of `∂̄`

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `FamTarget.exists_transition_tests`: the isomorphisms of `FamTarget.exists_transition_all` pass given tests;
* **`FamTarget.exists_near_holOff`**: every member of a family near the centre is isomorphic to a member of the other family near its centre, by an isomorphism which passes given tests.  If the first is holomorphic off the core at the depth `ℓ₀` and on the trivial cylinders, then so is the second, for a depth `ℓ₁` which depends on `ℓ₀` only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} {N N' : ℕ}
  {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily B' P' F'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ}

/-- **The transition with tests**: the isomorphisms which are given by the relation `G` pass all tests, for `p` near the centre. -/
theorem FamTarget.exists_transition_tests [CompactSpace Q] {hβ' : Neck.IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB'))
    {U : Set ((𝓕'.PSp N' hB') 0)} (hU : U ∈ 𝓝 (𝓕'.pZero N' hB' v₀')) {T : Type} [Finite T] {K : T → Set (NodedSurface.sigma Y').S} {V : T → Set (NodedSurface.sigma Y).S} (hT : IsTests Φ K V)
    {K₀ : Set (NodedSurface.sigma Y).S} (hK₀ : IsCompact K₀) (hKn : Disjoint K₀ (NodedSurface.sigma Y).nodalPts) {U₀ : Set (NodedSurface.sigma Y').S} (hU₀ : IsOpen U₀) (hKU : ∀ y ∈ K₀, Φ.φ.φ y ∈ U₀) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, ∃ p' ∈ U, ∃ (hp' : IsMember 𝓕' L' β' p') (e : Building.Iso hp.bld hp'.bld), PassesTests e.φ K V ∧ ∀ y ∈ K₀, ∃ y' ∈ U₀, e.φ.φ (𝓕.prP p y) = 𝓕'.prP p' y' := by
  obtain ⟨O, f, G, o1, o2, o3, o4, o5, o6⟩ := 𝔗.exists_transition_all 𝓕 L hβ h₀ Φ
  have hc : Tendsto f (𝓝[O ∩ {p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀)) (𝓝 (𝓕'.pZero N' hB' v₀')) := by
    have h1 := o4.isSc1.isSc0.continuousOn_base _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, o3] at h1
    exact h1
  have hev : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → p ∈ O ∧ f p ∈ U ∧ (f p).1 ∈ glueOpen hB' := by
    have h1 := hc.eventually (inter_mem hU (((isOpen_glueOpen hB').preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1))
    filter_upwards [eventually_nhdsWithin_iff.1 h1, o1.mem_nhds o2] with p a b hr using ⟨b, a ⟨b, hr⟩⟩
  have hmem : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, p ∈ O ∧ f p ∈ U ∧ ∃ (hp' : IsMember 𝓕' L' β' (f p)) (e : Building.Iso hp.bld hp'.bld), G p e.φ := by
    filter_upwards [hev] with p a hp
    obtain ⟨a1, a2, a3⟩ := a hp.dom.2
    obtain ⟨b1, b2, b3, Ψ, b4⟩ := o5 p a1 hp.dom.2 hp.isBuilding hp.value
    exact ⟨a1, a2, ⟨⟨a3, b1⟩, b2, b3⟩, Ψ, b4⟩
  by_contra hcon
  obtain ⟨𝒰, p, h𝒰, hl, hR⟩ := exists_seq_of_frequently ((not_eventually.1 hcon).and_eventually (hmem.and (o6 hK₀ hKn hU₀ hKU)))
  have hp : ∀ i, ∃ hp : IsMember 𝓕 L β (p i), ¬ ∃ p' ∈ U, ∃ (hp' : IsMember 𝓕' L' β' p') (e : Building.Iso hp.bld hp'.bld), PassesTests e.φ K V ∧ ∀ y ∈ K₀, ∃ y' ∈ U₀, e.φ.φ (𝓕.prP (p i) y) = 𝓕'.prP p' y' :=
    fun i => not_forall.1 (hR i).1
  choose hp hn using hp
  have k := fun i => (hR i).2.1 (hp i)
  choose k1 k2 hp' e he using k
  have hl' : Tendsto (fun i => f (p i)) 𝒰 (𝓝 (𝓕'.pZero N' hB' v₀')) := hc.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun i => ⟨k1 i, (hp i).dom.2⟩⟩)
  have hww : ∀ w ∉ (NodedSurface.sigma Y).nodalPts, ∃ ww : ℕ → (NodedSurface.sigma Y').S, Tendsto ww 𝒰 (𝓝 (Φ.φ.φ w)) ∧ ∀ᶠ i in 𝒰, (e i).φ.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) (ww i) := fun w hw => by
    have : SecondCountableTopology (NodedSurface.sigma Y').S := ChartedSpace.secondCountable_of_sigmaCompact E2 _
    refine exists_tendsto_of_forall_nhds (S := (NodedSurface.sigma Y').S) (R := fun i y' => (e i).φ.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) y') h𝒰 fun W hW => ?_
    obtain ⟨W', w1, w2, w3⟩ := _root_.mem_nhds_iff.1 hW
    filter_upwards [hl.eventually (o6 (K := {w}) isCompact_singleton (disjoint_singleton_left.2 hw) w2 fun y hy => by rw [mem_singleton_iff.1 hy]; exact w3)] with i hi
    obtain ⟨y', a1, a2⟩ := hi _ (he i) w rfl
    exact ⟨y', w1 a1, a2⟩
  obtain ⟨i, hi⟩ := (eventually_passesTests hβ hβ' h₀ 𝔗.center hp hl hp' hl' e Φ hww hT).exists
  exact hn i ⟨f (p i), k2 i, hp' i, e i, hi, (hR i).2.2 _ (he i)⟩

/-- **The transition into a family, near the centre**, with tests and with the support of `∂̄`. -/
theorem FamTarget.exists_near_holOff [CompactSpace Q] [HasProperEmbedding E Q] {hβ' : Neck.IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (hβ : Neck.IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀)
    (Φ : Building.Iso (bld hB) (bld hB')) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) : ∃ ℓ₁ : ℝ, 0 ≤ ℓ₁ ∧ ∀ {U : Set ((𝓕'.PSp N' hB') 0)} (_ : U ∈ 𝓝 (𝓕'.pZero N' hB' v₀')) {T : Type} [Finite T] {K : T → Set (NodedSurface.sigma Y').S} {V : T → Set (NodedSurface.sigma Y).S} (_ : IsTests Φ K V),
      ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hp : IsMember 𝓕 L β p, ∃ p' ∈ U, ∃ (hp' : IsMember 𝓕' L' β' p') (e : Building.Iso hp.bld hp'.bld), PassesTests e.φ K V ∧
        ∀ α, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ p α → GluedHolOff 𝓕' L' β' (cylSet B') ℓ₁ p' α := by
  obtain ⟨hK, hKn, ℓ₁, U₀, hℓ₁, hU₀, hUc, hKU⟩ := exists_core_image 𝓕.𝔅 𝓕'.𝔅 Φ hℓ
  refine ⟨ℓ₁, hℓ₁, fun {U} hU {T} _ {K V} hT => ?_⟩
  filter_upwards [𝔗.exists_transition_tests hβ h₀ Φ hU hT hK hKn hU₀ hKU] with p h hp
  obtain ⟨p', hp'U, hp', e, h1, h2⟩ := h hp
  refine ⟨p', hp'U, hp', e, h1, fun α ⟨_, _, _, Ψ, hΨ⟩ => ⟨hp'.dom.2, hp'.isBuilding, hp'.value, e.symm.trans Ψ, fun x hx => hΨ x fun y hy h3 => ?_⟩⟩
  obtain ⟨y', hy', h4⟩ := h2 y hy
  refine hx y' (hUc hy') (Eq.trans ?_ h3)
  change Ψ.φ.φ (e.φ.symm.φ (𝓕'.prP p' y')) = _
  rw [← h4]
  exact congrArg Ψ.φ.φ (e.φ.φ.symm_apply_apply _)

end SFT
