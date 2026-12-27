import SFT.Invariance.PathReadVar
import SFT.Orientation.MatchConst

/-!
# Readings along a path with conditions which are only strongly continuous

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §1.1, §6.3 and §6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.

At a face the conditions on the tangent vectors are `π_q = π ∘ Dψ(x_q)`, with `ψ` sc-smooth and `x_q` a path of smooth points. Then `q ↦ π_q v` is continuous for each `v`; the definition of sc-smoothness gives no continuity of `π_q` in the norm. The kernels of the stabilized operators have continuous frames, and this is enough.

* `Stab.Good.even_par`: if `(c, π)` stabilizes `T`, then `ind T ≡ dim C + dim K`; **`Stab.even_par_of_good`**: two operators with stabilizations of the same dimensions have indices of the same parity.
* `IsStabKernels.good_of_frame`: `(φ_q, π)` stabilizes `T_q` if `π` is injective on a frame of the kernel;
* **`IsStabKernels.eventually_read_strong_var`**: for `π_q v` continuous at `q₀` for each `v`, and `‖π_q‖` bounded near `q₀`, the readings by `(φ_q, π_q)` and by `(φ_q, π_{q₀})` agree for `q` near `q₀`;
* `eventually_bounded_of_continuous`: on a locally compact parameter space the bound follows; **`IsStabKernels.eventually_read_strong_var'`**.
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

/-! ## 1. The parity of the index -/

section Parity

variable {E F E' F' C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]

/-- If `(c, π)` stabilizes `T`, the index of `T` has the parity of `dim C + dim K`. -/
theorem Stab.Good.even_par {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : Even (par T + par (zeroCK C K)) := by
  have h1 : Near (ContinuousLinearEquiv.refl ℝ (E × C)) (ContinuousLinearEquiv.refl ℝ (F × K)) (prodOp T (zeroCK C K)) (𝒮.op T) := 𝒮.cpt_op T
  have h2 := h1.even_par
  rwa [IsIso.par h, zero_add, par_sum] at h2

/-- **Two operators which are stabilized by columns and conditions of the same dimensions have indices of the same parity.** -/
theorem Stab.even_par_of_good {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {𝒮' : Stab E' F' C K} {T' : FredholmOp E' F'} (h' : 𝒮'.Good T') : Even (par T + par T') := by
  have h1 := h.even_par
  have h2 := h'.even_par
  rw [Nat.even_iff] at h1 h2 ⊢
  omega

end Parity

/-! ## 2. Conditions which are strongly continuous -/

/-- **Strong continuity gives a local bound** on a locally compact parameter space. -/
theorem eventually_bounded_of_continuous {Q V K : Type*} [TopologicalSpace Q] [LocallyCompactSpace Q] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] {π : Q → V →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v) (q₀ : Q) :
    ∃ N : ℝ, ∀ᶠ q in 𝓝 q₀, ‖π q‖ ≤ N := by
  obtain ⟨C, hC, hq⟩ := exists_compact_mem_nhds q₀
  obtain ⟨N, hN⟩ := banach_steinhaus (g := fun q : C => π q) fun v => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨M, fun q => hM q q.2⟩
  exact ⟨N, by filter_upwards [hq] with q h using hN ⟨q, h⟩⟩

/-- Bounded operators which converge strongly, applied to vectors which converge. -/
theorem tendsto_eval_strong {ι V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K] {l : Filter ι} {π : ι → V →L[ℝ] K} {π₀ : V →L[ℝ] K} {N : ℝ} (hN : ∀ᶠ i in l, ‖π i‖ ≤ N) {v : ι → V} {v₀ : V} (hv : Tendsto v l (𝓝 v₀)) (hπ : Tendsto (fun i => π i v₀) l (𝓝 (π₀ v₀))) :
    Tendsto (fun i => π i (v i)) l (𝓝 (π₀ v₀)) := by
  have h1 : Tendsto (fun i => π i (v i - v₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => N * ‖v i - v₀‖) ?_ ?_
    · filter_upwards [hN] with i hi using (π i).le_of_opNorm_le hi _
    · have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul N
      rwa [mul_zero] at h2
  have h3 := h1.add hπ
  rw [zero_add] at h3
  exact h3.congr fun i => by rw [map_sub, sub_add_cancel]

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

/-- The conditions of a stabilization are independent on a basis of the kernel `Λ_q`, and `dim Λ_q = dim K`. -/
theorem linearIndependent_of_good {π : c.φ.model.E 0 →L[ℝ] K} {q : Q} (hg : (stab hΛ hs π q).Good (opT hΛ hf hs q)) {b : Fin Λ.n → c.φ.model.E 0 × (Fin k → ℝ)} (hb : ∀ i, b i ∈ Λ.L q) (hl : LinearIndependent ℝ b) :
    Λ.n = finrank ℝ K ∧ LinearIndependent ℝ fun i => π (b i).1 := by
  let P : Λ.L q →ₗ[ℝ] K := ((π : c.φ.model.E 0 →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ (Λ.L q).subtype
  let e₀ := (kerΛ hΛ hf hs π q).symm.trans (Stab.kerE hg)
  have he₀ : ∀ v, (e₀ v : K) = P v := fun v => by
    obtain ⟨w, rfl⟩ := (kerΛ hΛ hf hs π q).surjective v
    exact congrArg (fun z => ((Stab.kerE hg z : (⊤ : Submodule ℝ K)) : K)) ((kerΛ hΛ hf hs π q).symm_apply_apply w)
  refine ⟨(Λ.finrank_eq q).symm.trans (e₀.finrank_eq.trans (finrank_top ℝ K)), ?_⟩
  have h1 : LinearIndependent ℝ fun i => (⟨b i, hb i⟩ : Λ.L q) := LinearIndependent.of_comp (Λ.L q).subtype hl
  have h2 := h1.map' ((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q →ₗ[ℝ] (⊤ : Submodule ℝ K))) (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e₀.injective))
  have h3 : (((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q →ₗ[ℝ] (⊤ : Submodule ℝ K))) ∘ fun i => (⟨b i, hb i⟩ : Λ.L q)) = fun i => π (b i).1 := funext fun i => he₀ _
  rwa [h3] at h2

/-- **`(φ_q, π)` stabilizes `T_q`** if the values of `π` on `dim K = dim Λ_q` vectors of the kernel `Λ_q` are independent. -/
theorem good_of_frame {π : c.φ.model.E 0 →L[ℝ] K} {q : Q} (hn : Λ.n = finrank ℝ K) {b : Fin Λ.n → c.φ.model.E 0 × (Fin k → ℝ)} (hb : ∀ i, b i ∈ Λ.L q) (hl : LinearIndependent ℝ fun i => π (b i).1) : (stab hΛ hs π q).Good (opT hΛ hf hs q) := by
  let P : Λ.L q →ₗ[ℝ] K := ((π : c.φ.model.E 0 →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ (Λ.L q).subtype
  have hs' : Function.Surjective P := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← hl.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn]), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨b i, hb i⟩, rfl⟩
  have hi : Function.Injective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((Λ.finrank_eq q).trans hn)).2 hs'
  refine Stab.good_of_ker (surj_opT hΛ hf hs q) (fun v hv hv' => ?_) fun w => ?_
  · have h3 : kerΛ hΛ hf hs π q ⟨v, hv⟩ = 0 := hi ((show P (kerΛ hΛ hf hs π q ⟨v, hv⟩) = 0 from hv').trans (map_zero _).symm)
    exact congrArg Subtype.val ((kerΛ hΛ hf hs π q).map_eq_zero_iff.1 h3)
  · obtain ⟨v, hv⟩ := hs' w
    have h5 := congrArg P ((kerΛ hΛ hf hs π q).apply_symm_apply v)
    exact ⟨((kerΛ hΛ hf hs π q).symm v).1, ((kerΛ hΛ hf hs π q).symm v).2, h5.trans hv⟩

/-- **The readings by conditions which vary strongly.** Let `π_q v → π_{q₀} v` for `q → q₀` and each `v`, with `‖π_q‖` bounded near `q₀`. For `q` near `q₀` the conditions `π_q` and `π_{q₀}` both stabilize `T_q`, and they give the same reading. -/
theorem eventually_read_strong_var {π : Q → c.φ.model.E 0 →L[ℝ] K} {q₀ : Q} (hπ : ∀ v, ContinuousAt (fun q => π q v) q₀) {N : ℝ} (hN : ∀ᶠ q in 𝓝 q₀, ‖π q‖ ≤ N) (hg : (stab hΛ hs (π q₀) q₀).Good (opT hΛ hf hs q₀)) :
    ∀ᶠ q in 𝓝 q₀, ∃ (h1 : (stab hΛ hs (π q₀) q).Good (opT hΛ hf hs q)) (h2 : (stab hΛ hs (π q) q).Good (opT hΛ hf hs q)), ∀ r : Or (opT hΛ hf hs q), Stab.read h2 r = Stab.read h1 r := by
  obtain ⟨U, hU, h0, b, hb, hbU⟩ := Λ.exists_frame q₀
  obtain ⟨hn, l0⟩ := linearIndependent_of_good hΛ hf hs hg (hbU q₀ h0).1 (hbU q₀ h0).2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 l0.eventually
  have cb : ∀ i, Tendsto (fun q => (b i q).1) (𝓝 q₀) (𝓝 (b i q₀).1) := fun i => continuous_fst.continuousAt.comp ((hb i).continuousAt (hU.mem_nhds h0))
  have t1 : Tendsto (fun q => fun i => π q₀ (b i q).1) (𝓝 q₀) (𝓝 fun i => π q₀ (b i q₀).1) := tendsto_pi_nhds.2 fun i => ((π q₀).continuous.tendsto _).comp (cb i)
  have t2 : Tendsto (fun q => fun i => π q (b i q).1) (𝓝 q₀) (𝓝 fun i => π q₀ (b i q₀).1) := tendsto_pi_nhds.2 fun i => tendsto_eval_strong hN (cb i) (hπ _)
  filter_upwards [t1.eventually (Metric.ball_mem_nhds _ hε), t2.eventually (Metric.ball_mem_nhds _ hε), hU.mem_nhds h0] with q w1 w2 hq
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, (stab hΛ hs (π q₀ + t • (π q - π q₀)) q).Good (opT hΛ hf hs q) := fun t ht =>
    good_of_frame hΛ hf hs hn (hbU q hq).1 (hball _ ((convex_ball _ ε).add_smul_sub_mem w1 w2 ht))
  have g1 : (stab hΛ hs (π q₀) q).Good (opT hΛ hf hs q) := by
    have h := hgood 0 ⟨le_rfl, zero_le_one⟩
    rwa [zero_smul, add_zero] at h
  have g2 : (stab hΛ hs (π q) q).Good (opT hΛ hf hs q) := by
    have h := hgood 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul, add_sub_cancel] at h
  refine ⟨g1, g2, fun r => Stab.read_seg (fun t => ?_) _ _ r⟩
  have h5 : ∀ c₀ : (Fin k → ℝ) →L[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K, c₀ + (t : ℝ) • (c₀ - c₀) = c₀ := fun c₀ => by rw [sub_self, smul_zero, add_zero]
  have h4 : (stab hΛ hs (π q₀) q).seg (stab hΛ hs (π q) q) t = stab hΛ hs (π q₀ + (t : ℝ) • (π q - π q₀)) q :=
    congrArg₂ Stab.mk (h5 _) (ContinuousLinearMap.ext fun _ => rfl)
  rw [h4]
  exact hgood _ t.2

/-- **The same on a locally compact parameter space**, for example on an interval: the bound follows from the continuity of `q ↦ π_q v` for each `v`. -/
theorem eventually_read_strong_var' [LocallyCompactSpace Q] {π : Q → c.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v) {q₀ : Q} (hg : (stab hΛ hs (π q₀) q₀).Good (opT hΛ hf hs q₀)) :
    ∀ᶠ q in 𝓝 q₀, ∃ (h1 : (stab hΛ hs (π q₀) q).Good (opT hΛ hf hs q)) (h2 : (stab hΛ hs (π q) q).Good (opT hΛ hf hs q)), ∀ r : Or (opT hΛ hf hs q), Stab.read h2 r = Stab.read h1 r :=
  (eventually_bounded_of_continuous hπ q₀).elim fun _ hN => eventually_read_strong_var hΛ hf hs (fun v => (hπ v).continuousAt) hN hg

end IsStabKernels

end Kernels

end SFT.Orientation
