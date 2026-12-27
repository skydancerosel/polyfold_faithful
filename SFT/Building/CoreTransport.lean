import SFT.Building.BundleTransitionRules
import SFT.Building.FormLocal

/-!
# Transport of forms over a compact part of the core

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

Let `G_θ` be a smooth family of local diffeomorphisms from a neighbourhood of a compact set `K ⊆ S'` to `S`, where `K` contains no nodal point and no puncture, and let `χ` be a function on `S'` with support in `K`. Then `η ↦ χ G_θ^* η` is
given by operators between the spaces of forms which are sc-smooth in `θ` for both filtrations. Nothing is assumed on the group of a chart, or on the points off `K`.

* `coreRel`: the relation `η' = χ G_θ^* η`.
* **`exists_coreOp`**: the operators.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold

noncomputable section

namespace SFT

variable {X X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {W : EndSystem X} {W' : EndSystem X'} {T : Type*} [TopologicalSpace T]

/-- `η' = χ G_θ^* η`, for complex antilinear `η'`; `R` is the differential of `G_θ`. -/
def coreRel (J₀ : F →L[ℝ] F) (θ : T → P) (G : P × X'.S → X.S) (R : P × X'.S → E2 →L[ℝ] E2) (χ : X'.S → ℝ) (t : T) (η : X.S → E2 →L[ℝ] F) (η' : X'.S → E2 →L[ℝ] F) : Prop :=
  (∀ y v, η' y (X'.j.J y v) = -J₀ (η' y v)) ∧ ∀ y v, η' y v = χ y • η (G (θ t, y)) (R (θ t, y) v)

/-- **The transport of forms over a compact part of the core**: for `θ` near `θ(t₀)` there are operators `A(θ)`, sc-smooth in `θ` for both filtrations, with `A(θ(t)) η = χ G_{θ(t)}^* η`. -/
theorem exists_coreOp {θ : T → P} {t₀ : T} (hθ : ContinuousAt θ t₀) {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} {χ : X'.S → ℝ} {K : Set X'.S} (hK : IsClosed K) (hχK : ∀ y ∉ K, χ y = 0)
    (hKW : ∀ y ∈ K, y ∉ W'.pts) (hG : ∀ y ∈ K, IsTransport W G R (fun q => χ q.2) (θ t₀) y) :
    ∃ (N : Set P) (A : P → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W'.cform hJ 2 le_rfl) 0), IsOpen N ∧ θ t₀ ∈ N ∧ ScFibMap (E := ScBanach.const P) (F := W.cform hJ 2 le_rfl) (F' := W'.cform hJ 2 le_rfl) N A ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', coreRel J₀ θ G R χ t (evLin hJ W 2 le_rfl 0 v) η' → evLin hJ W' 2 le_rfl 0 (A (θ t) v) = η' := by
  obtain ⟨N, A, h1, h2, h3, h4⟩ := exists_ruleOp (δ := fun m => (m : ℝ)) (h0 := by simp) (hmono := Nat.strictMono_cast) (W := W) (W' := W') hJ (M := fun _ => univ) (K := coreRel J₀ θ G R χ) hθ fun y₀ => by
    by_cases hy : y₀ ∈ K
    · obtain ⟨ψ, hψ⟩ := X'.exists_isHolChart y₀
      obtain ⟨U, a1, a2⟩ := (hG y₀ hy).exists_isTransferOn (δ := fun m => (m : ℝ)) (h0 := by simp) (hmono := Nat.strictMono_cast) (W' := W') hJ hψ hψ.1 (hKW y₀ hy)
      refine isLocalRule_of hJ a1 a2 ?_
      filter_upwards [(continuousAt_snd (p := (t₀, y₀))).eventually (ψ.open_source.mem_nhds hψ.1)] with z hz2 η η' hk _
      exact transportForm_eq hψ hz2 (hk.1 _) fun v => hk.2 _ v
    · refine isLocalRule_of hJ (mem_univ _) (isTransferOn_zero hJ _ isOpen_univ) ?_
      filter_upwards [(continuousAt_snd (p := (t₀, y₀))).eventually (hK.isOpen_compl.mem_nhds hy)] with z hz η η' hk _
      exact ContinuousLinearMap.ext fun v => by rw [hk.2, hχK _ hz, zero_smul]; rfl
  exact ⟨N, A, h1, h2, h3, h4.mono fun t ht v η' hk => funext fun y => ht v η' hk y (mem_univ _)⟩

end SFT
