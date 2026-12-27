import SFT.Building.FilledFredholmTransfer
import SFT.Building.FilledNecksAll

/-!
# The Fredholm property of the filled section at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 3.1.11.

* `HasCoreEstimates`: the estimate on the core for the filled section in the variables of the patching.
* **`exists_isConjugateToBasicGerm_kcen`**: with this estimate, `v ↦ f(kcen + v) - f(kcen)` is conjugate to a basic germ near `0` in the partial quadrant `{r ≥ 0}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable (𝒜 h) in
/-- **The estimate on the core**: for all necks `𝒯`, all restriction and extension maps `M`, all shear profiles `χ`, all sections `x₀` in all levels and all projections `Φ` as in `exists_neckProj`, the filled section in the variables of
the patching has on every level the estimate `CoreEstimate`, for all large `σ`. -/
def HasCoreEstimates (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : Prop :=
  ∀ (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E)))
    (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j))
    (χ : Pr X.B → ℝ → ℝ), (∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) → ∀ (x₀ : ∀ m, secF 𝒜 h m), (∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m) →
    ∀ (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)), (∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) → (∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) →
    (∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) →
      ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m, (pairSystem (h := h) 𝒯).CoreEstimate (hℓ := le_rfl) (mapBundle 𝒜 h).isMatched_free (pv₀ X) σ m (filN M χ x₀ Φ f m)

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The filled section at the centre.** Let the building be one of every class of the weight sequence, and let `f` satisfy the conditions `IsReadSection`. With the estimate on the core, `v ↦ f(kcen + v) - f(kcen)` is conjugate to a basic
germ near `0` in the partial quadrant `{r ≥ 0}`. -/
theorem exists_isConjugateToBasicGerm_kcen (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsReadSection Fc D f W s₂) (hcore : HasCoreEstimates 𝒜 h f) :
    ∃ W₀ : Set ((KSrc X 𝒜 h) 0), IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧ W₀ ⊆ W ∧
      IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h) := by
  obtain ⟨𝒯, L, hG, -, hneck⟩ := exists_neckEstimates C hB hf
  have hM : ∀ j, Nonempty (NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) := fun j => nonempty_neckMaps _ _ _ _ _ (mem_free_Γ _)
  let M := fun j => (hM j).some
  obtain ⟨Φ, hΦ, hp, hv⟩ := exists_neckProj (𝒜 := 𝒜) (h := h) 𝒯
  obtain ⟨χ, hχ, x₀, hx, σ₁, hσ₁⟩ := hneck M Φ hΦ hp hv
  have hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m := fun m => (secFS 𝒜 h).toBase_injective m (by rw [← ScScale.toBase_succ]; exact (hx (m + 1)).trans (hx m).symm)
  obtain ⟨σ₂, hσ₂⟩ := hcore 𝒯 M χ hχ x₀ hx₀ Φ hΦ hp hv
  obtain ⟨E', i, r, Z, h1, h2, h3⟩ := exists_kernelSpace (conA X 𝒜 h)
  obtain ⟨σ₀, h4⟩ := exists_isConjugateToBasicGerm_filE M hx₀ hχ hf hΦ hB hp hG (evN_mem X)
  let σ := max σ₀ (max σ₁ σ₂)
  obtain ⟨O, o1, o2, o3⟩ := h4 σ (le_max_left _ _) (hσ₂ σ ((le_max_right _ _).trans (le_max_right _ _))) (hσ₁ σ ((le_max_left _ _).trans (le_max_right _ _))) i r h1 Z h2 (f (kcen X 𝒜 h)) ((hf.smooth 0).mem_smooth ⟨hf.cen_mem, fun _ => le_rfl⟩ (kcen_smooth X 𝒜 h))
  exact isConjugateToBasicGerm_kcen_of_filE M hx₀ hχ hΦ C (kcen_smooth X 𝒜 h) hf.isOpen hf.cen_mem i r h1 (h3 0) o1 o2 o3

end SFT.Filler
