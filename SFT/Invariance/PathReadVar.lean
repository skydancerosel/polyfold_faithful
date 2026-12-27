import SFT.Orientation.PathRead
import SFT.Orientation.StrongConj

/-!
# Readings along a path with varying conditions

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.3 and §6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.

`IsStabKernels.eventually_good` treats a fixed map `π` of conditions. At a face the conditions vary with the parameter, since the coordinates of the splitting do. Near one parameter this makes no difference.

* `IsStabKernels.eventually_good_ball`: if `(φ_q, π)` stabilizes `T_q` for `q = q₀`, then `(φ_q, π')` does for `q` near `q₀` and all `π'` near `π`;
* **`IsStabKernels.eventually_read_var`**: for a family `π_q`, continuous at `q₀`, the readings by `(φ_q, π_q)` and by `(φ_q, π_{q₀})` agree for `q` near `q₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

/-- Finitely many vectors which vary continuously, and an operator which varies in the norm. -/
theorem continuousAt_eval_frame {Q V K ι : Type*} [TopologicalSpace Q] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K] {q₀ : Q} {π : V →L[ℝ] K} {b : ι → Q → V} (hb : ∀ i, ContinuousAt (b i) q₀) :
    ContinuousAt (fun p : Q × (V →L[ℝ] K) => fun i => p.2 (b i p.1)) (q₀, π) :=
  continuousAt_pi.2 fun i => ContinuousAt.clm_apply (f := fun p : Q × (V →L[ℝ] K) => p.2) continuousAt_snd (ContinuousAt.comp (f := Prod.fst) (x := (q₀, π)) (hb i) continuousAt_fst)

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

section Kernels

variable {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace IsStabKernels

variable (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet)
include hΛ

/-- **Stabilization is an open condition in the parameter and the conditions together.** -/
theorem eventually_good_ball {π : c.φ.model.E 0 →L[ℝ] K} {q₀ : Q} (hg : (stab hΛ hs π q₀).Good (opT hΛ hf hs q₀)) : ∀ᶠ p : Q × (c.φ.model.E 0 →L[ℝ] K) in 𝓝 (q₀, π), (stab hΛ hs p.2 p.1).Good (opT hΛ hf hs p.1) := by
  let P : ∀ (π : c.φ.model.E 0 →L[ℝ] K) (q), Λ.L q →ₗ[ℝ] K := fun π q => ((π : c.φ.model.E 0 →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ (Λ.L q).subtype
  let e₀ := (kerΛ hΛ hf hs π q₀).symm.trans (Stab.kerE hg)
  have he₀ : ∀ v, (e₀ v : K) = P π q₀ v := fun v => by
    obtain ⟨w, rfl⟩ := (kerΛ hΛ hf hs π q₀).surjective v
    exact congrArg (fun z => ((Stab.kerE hg z : (⊤ : Submodule ℝ K)) : K)) ((kerΛ hΛ hf hs π q₀).symm_apply_apply w)
  have hn : Λ.n = finrank ℝ K := (Λ.finrank_eq q₀).symm.trans (e₀.finrank_eq.trans (finrank_top ℝ K))
  obtain ⟨U, hU, h0, b, hb, hbU⟩ := Λ.exists_frame q₀
  have l0 : LinearIndependent ℝ fun i => π (b i q₀).1 := by
    have h1 : LinearIndependent ℝ fun i => (⟨b i q₀, (hbU q₀ h0).1 i⟩ : Λ.L q₀) := LinearIndependent.of_comp (Λ.L q₀).subtype (hbU q₀ h0).2
    have h2 := h1.map' ((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q₀ →ₗ[ℝ] (⊤ : Submodule ℝ K))) (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e₀.injective))
    have h3 : (((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q₀ →ₗ[ℝ] (⊤ : Submodule ℝ K))) ∘ fun i => (⟨b i q₀, (hbU q₀ h0).1 i⟩ : Λ.L q₀)) = fun i => π (b i q₀).1 := funext fun i => he₀ _
    rwa [h3] at h2
  have hc0 := continuousAt_eval_frame (π := π) (b := fun i q => (b i q).1) fun i => continuous_fst.continuousAt.comp ((hb i).continuousAt (hU.mem_nhds h0))
  filter_upwards [hc0.eventually l0.eventually, continuousAt_fst.eventually (hU.mem_nhds h0)] with p h1 h2
  obtain ⟨q, π'⟩ := p
  have hs' : Function.Surjective (P π' q) := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← h1.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn]), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨b i q, (hbU q h2).1 i⟩, rfl⟩
  have hi : Function.Injective (P π' q) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((Λ.finrank_eq q).trans hn)).2 hs'
  refine Stab.good_of_ker (surj_opT hΛ hf hs q) (fun v hv hv' => ?_) fun w => ?_
  · have h3 : kerΛ hΛ hf hs π' q ⟨v, hv⟩ = 0 := hi ((show P π' q (kerΛ hΛ hf hs π' q ⟨v, hv⟩) = 0 from hv').trans (map_zero _).symm)
    exact congrArg Subtype.val ((kerΛ hΛ hf hs π' q).map_eq_zero_iff.1 h3)
  · obtain ⟨v, hv⟩ := hs' w
    have h5 := congrArg (P π' q) ((kerΛ hΛ hf hs π' q).apply_symm_apply v)
    exact ⟨((kerΛ hΛ hf hs π' q).symm v).1, ((kerΛ hΛ hf hs π' q).symm v).2, h5.trans hv⟩

/-- **The readings by varying conditions.** For `π_q` continuous at `q₀` and `q` near `q₀`, the conditions `π_q` and `π_{q₀}` both stabilize `T_q`, and they give the same reading. -/
theorem eventually_read_var {π : Q → c.φ.model.E 0 →L[ℝ] K} {q₀ : Q} (hπ : ContinuousAt π q₀) (hg : (stab hΛ hs (π q₀) q₀).Good (opT hΛ hf hs q₀)) :
    ∀ᶠ q in 𝓝 q₀, ∃ (h1 : (stab hΛ hs (π q₀) q).Good (opT hΛ hf hs q)) (h2 : (stab hΛ hs (π q) q).Good (opT hΛ hf hs q)), ∀ r : Or (opT hΛ hf hs q), Stab.read h2 r = Stab.read h1 r := by
  have h := eventually_good_ball hΛ hf hs hg
  rw [nhds_prod_eq] at h
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hp2
  filter_upwards [hp1, hπ.eventually (Metric.ball_mem_nhds (π q₀) hε)] with q hq hq'
  have hgood : ∀ π' ∈ Metric.ball (π q₀) ε, (stab hΛ hs π' q).Good (opT hΛ hf hs q) := fun π' hπ' => hp hq (hball π' hπ')
  refine ⟨hgood _ (Metric.mem_ball_self hε), hgood _ hq', fun r => Stab.read_seg (fun t => ?_) _ _ r⟩
  have h3 : π q₀ + (t : ℝ) • (π q - π q₀) ∈ Metric.ball (π q₀) ε := (convex_ball (π q₀) ε).add_smul_sub_mem (Metric.mem_ball_self hε) hq' t.2
  have h5 : ∀ c₀ : (Fin k → ℝ) →L[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K, c₀ + (t : ℝ) • (c₀ - c₀) = c₀ := fun c₀ => by rw [sub_self, smul_zero, add_zero]
  have h4 : (stab hΛ hs (π q₀) q).seg (stab hΛ hs (π q) q) t = stab hΛ hs (π q₀ + (t : ℝ) • (π q - π q₀)) q :=
    congrArg₂ Stab.mk (h5 _) (ContinuousLinearMap.ext fun _ => rfl)
  rw [h4]
  exact hgood _ h3

end IsStabKernels

end Kernels

end SFT.Orientation
