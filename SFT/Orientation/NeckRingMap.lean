import SFT.Building.GluedTarget
import SFT.Orbit.AveragingWindow

/-!
# The glued map of a building in the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`w = ⊕(r, a, ũ)` is the glued map of a building in `ℝ × ℝᴺ`, `P(r, a, ũ)` the retraction to the maps with values in `ℝ × Q`.

* **`exists_ring_close`**: in the necks, at distance `≥ s₀` from both ends, the component in `ℝᴺ` is near the one of `ũ`, uniformly in `(r, a)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm
open GWMemoir.Neck (glLength glTwist IsCutoff)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem BuildingDisks NodedSurface SFT.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N}

include hβ in
/-- A weighted mean of two points near `g` is near a point near `g`. -/
lemma norm_mean_sub_lt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : ℝ) {g u v : G} {η : ℝ} (hu : ‖u‖ < η / 2) (hv : ‖v‖ < η / 2) :
    ‖β s • (g + u) + β (-s) • (g + v) - (g + u)‖ < η := by
  have h1 : β (-s) = 1 - β s := by linarith [hβ.symm s]
  have h2 : β s • (g + u) + β (-s) • (g + v) - (g + u) = (1 - β s) • (v - u) := by rw [h1]; module
  have h3 : ‖(1 - β s : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hβ.mem s).1, (hβ.mem s).2]
  rw [h2, norm_smul]
  have h4 := norm_sub_le v u
  nlinarith [norm_nonneg (v - u)]

/-- The phases of the two ends of an interface agree under the gluing. -/
lemma loopR_partner (γ₀ : S¹ → RN N) (κ : ℕ) (m ϑ τ t : ℝ) {l : ℤ} (h : τ = ϑ + l) : loopR γ₀ ((-(κ : ℤ) : ℤ) * (τ - t) + (m + κ * ϑ)) = loopR γ₀ ((κ : ℤ) * t + m) := by
  have e : ((-(κ : ℤ) : ℤ) * (τ - t) + (m + κ * ϑ) : ℝ) = ((κ : ℤ) * t + m) + ((-(κ * l) : ℤ) : ℝ) := by rw [h]; push_cast; ring
  rw [e, loopR, loopR, AddCircle.coe_add]
  exact congrArg γ₀ (by rw [show (((-(κ * l) : ℤ) : ℝ) : S¹) = 0 from (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨-(κ * l), by simp⟩, add_zero])

variable (𝔅 L) in
include hβ in
/-- **The glued map in the necks.** At the points which have in both coordinates of the neck `s ≥ s₀`, the component in `ℝᴺ` of the glued map is near the one of `ũ = v₀`. The bound `s₀` does not depend on `(r, a)`. -/
theorem exists_ring_close (v₀ : (ZSp δ hB N) 0) (j : IfacePair B ⊕ FloorNode B) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0), x.2.2 = v₀ → x ∈ glueDom hB → pairGl x j ≠ 0 →
      ∀ p : ℝ × ℝ, s₀ ≤ p.1 → s₀ < glLength (pairGl x j) - p.1 →
        ‖(glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, false))) p)).2 - (mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, false))) p)).2‖ < η := by
  have hup : ∀ {S : ℝ} (p : ℝ × ℝ), |S| ≤ p.1 → S ≤ |((upP p).1 : ℝ)| := fun p hp => by
    rw [upP, clampP_of_nonneg ((abs_nonneg _).trans hp)]; exact (le_abs_self _).trans (hp.trans (le_abs_self _))
  have hdn : ∀ {S : ℝ} (p : ℝ × ℝ), |S| ≤ p.1 → S ≤ |((dnP p).1 : ℝ)| := fun {S} p hp => by
    change S ≤ |-max p.1 0|
    rw [abs_neg]; exact (le_abs_self _).trans (hp.trans ((le_max_left _ _).trans (le_abs_self _)))
  rcases j with z | e
  · obtain ⟨S₁, h1⟩ := exists_small_valP (ifaceOrb δ L hB z).δ_pos (ifaceH 𝔅 L hB z v₀) (half_pos hη)
    obtain ⟨S₂, h2⟩ := exists_small_valN (ifaceOrb δ L hB z).δ_pos (ifaceH 𝔅 L hB z v₀) (half_pos hη)
    refine ⟨max |S₁| |S₂|, le_max_of_le_left (abs_nonneg _), fun {k} hk x hv hx h0 p hp hp' => ?_⟩
    subst hv
    have p0 : 0 ≤ p.1 := (le_max_of_le_left (abs_nonneg _)).trans hp
    have p1 : 0 < glLength (pairGl x (.inl z)) - p.1 := lt_of_le_of_lt (le_max_of_le_left (abs_nonneg _)) hp'
    have hd : (x.1 (ifaceIdx hB z), (ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1) ∈ rhoDomain (perOf B z.1.1) := (hx.1.2.2 z).1
    have hr : x.1 (ifaceIdx hB z) ≠ 0 := fun e => h0 ((orbitGluing_eq_zero_iff hd _).2 e)
    obtain ⟨l, hl⟩ := glTwist_orbitGluing (lt_of_le_of_ne (hx.2 _) hr.symm) hd (ifPar hB z x.2.2).2.2.2
    change ‖(glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p)).2 - (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p)).2‖ < η
    rw [(glueAt_iface hβ hk hx z hr p0 (sub_pos.1 p1)).1, mapOf_lower 𝔅 L z x.2.2 p0]
    have h3 := (norm_snd_le _).trans_lt (h1.self_of_nhds (upP p) (hup p ((le_max_left _ _).trans hp)))
    have h4 := (norm_snd_le _).trans_lt (h2.self_of_nhds (dnP (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2)) (hdn _ ((le_max_right _ _).trans hp'.le)))
    have h5 := norm_mean_sub_lt hβ (p.1 - glLength (pairGl x (.inl z)) / 2) (g := loopR (L.emb ∘ L.γ z.1.1) ((covOf B z.1.1 : ℤ) * p.2 + (ifPar hB z x.2.2).2.2.1)) h3 h4
    have h6 := loopR_partner (L.emb ∘ L.γ z.1.1) (covOf B z.1.1) (ifPar hB z x.2.2).2.2.1 (ifPar hB z x.2.2).2.2.2 (glTwist (pairGl x (.inl z))) p.2 hl
    set g := loopR (L.emb ∘ L.γ z.1.1) ((covOf B z.1.1 : ℤ) * p.2 + (ifPar hB z x.2.2).2.2.1)
    exact lt_of_eq_of_lt (congrArg (fun w => ‖β (p.1 - glLength (pairGl x (.inl z)) / 2) • (g + (valP (ifaceH 𝔅 L hB z x.2.2) (upP p)).2) + β (-(p.1 - glLength (pairGl x (.inl z)) / 2)) • (w + (valN (ifaceH 𝔅 L hB z x.2.2) (dnP (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2))).2) - (g + (valP (ifaceH 𝔅 L hB z x.2.2) (upP p)).2)‖) h6) h5
  · obtain ⟨S₁, h1⟩ := exists_small_valP (δ.wt_pos none) (nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e) v₀) (half_pos hη)
    obtain ⟨S₂, h2⟩ := exists_small_valN (δ.wt_pos none) (nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e) v₀) (half_pos hη)
    refine ⟨max |S₁| |S₂|, le_max_of_le_left (abs_nonneg _), fun {k} hk x hv hx h0 p hp hp' => ?_⟩
    subst hv
    have p0 : 0 ≤ p.1 := (le_max_of_le_left (abs_nonneg _)).trans hp
    have p1 : 0 < glLength (x.2.1 e) - p.1 := lt_of_le_of_lt (le_max_of_le_left (abs_nonneg _)) hp'
    change ‖(glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p)).2 - (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p)).2‖ < η
    rw [(glueAt_node hβ hk hx e h0 p0 (sub_pos.1 p1)).1, mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 p0]
    exact norm_mean_sub_lt hβ (p.1 - glLength (x.2.1 e) / 2) ((norm_snd_le _).trans_lt (h1.self_of_nhds (upP p) (hup p ((le_max_left _ _).trans hp))))
      ((norm_snd_le _).trans_lt (h2.self_of_nhds (dnP (glLength (x.2.1 e) - p.1, glTwist (x.2.1 e) - p.2)) (hdn _ ((le_max_right _ _).trans hp'.le))))

end SFT.Orientation
