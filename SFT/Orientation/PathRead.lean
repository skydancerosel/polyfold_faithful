import SFT.Orientation.PathSection
import SFT.Orientation.ReadKernel

/-!
# The transport of orientations along a path, read by a stabilization

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 6.6.4, 6.6.5 and Theorem 6.6.11.

Along an sc-smooth path `y` the text takes sc⁺-sections `S_q` with `(f + S_q)(y(q)) = 0` and `s₁, …, s_k`, such that `T_q ⊕ φ_q` is onto, for the linearization `T_q` of `f + S_q` at `y(q)` and `φ_q(λ) = Σ λᵢ sᵢ(q, y(q))`. The kernels `Λ_q` are a continuous family, and the
transport of an orientation is the continuation in `λ(Λ)`.

Let `π : E₀ → K` be a continuous linear map to a space of finite dimension, such that `(φ_q, π)` stabilizes `T_q` for all `q`. Then `π` identifies `Λ_q` with `K`.

* `IsStabKernels.kRead_push`: the readings in `λ(K)` do not change under the transport.
* **`IsStabKernels.read_push`**: the readings `Stab.read` by `(φ_q, π)` do not change under the transport.
* `IsStabKernels.eventually_good`: the set of the `q` where `(φ_q, π)` stabilizes `T_q` is open.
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

/-! ## 1. A constant family -/

theorem cont_const {Q K : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q] [NormedAddCommGroup K] [NormedSpace ℝ K] (L : Submodule ℝ K) [FiniteDimensional ℝ L] (a b : Q) (r : Module.Ray ℝ (maxPow L)) :
    ((SubspaceFamily.constUnit L).comp (ContinuousMap.const Q PUnit.unit)).cont a b r = r := by
  obtain ⟨o, ho⟩ := exists_lineOrientation_apply_eq (L := (SubspaceFamily.constUnit L).det) PUnit.unit r
  have h := ((SubspaceFamily.constUnit L).comp (ContinuousMap.const Q PUnit.unit)).cont_eq (LineOrientation.comp o (ContinuousMap.const Q PUnit.unit)) a b
  rw [LineOrientation.comp_apply, LineOrientation.comp_apply] at h
  subst ho
  exact h

theorem Stab.good_of_ker {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {k : ℕ} {𝒮 : Stab E F (Fin k → ℝ) K}
    {T : FredholmOp E F} (h1 : Function.Surjective (T.1.coprod 𝒮.c)) (h2 : ∀ v : E × (Fin k → ℝ), T.1 v.1 + 𝒮.c v.2 = 0 → 𝒮.π v.1 = 0 → v = 0) (h3 : ∀ w, ∃ v : E × (Fin k → ℝ), T.1 v.1 + 𝒮.c v.2 = 0 ∧ 𝒮.π v.1 = w) : 𝒮.Good T := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => h2 v (congrArg Prod.fst hv) (congrArg Prod.snd hv), fun y => ?_⟩
  obtain ⟨v, hv⟩ := h1 y.1
  obtain ⟨w, hw, hw'⟩ := h3 (y.2 - 𝒮.π v.1)
  refine ⟨v + w, Prod.ext ?_ ?_⟩
  · change T.1 (v.1 + w.1) + 𝒮.c (v.2 + w.2) = y.1
    rw [map_add, map_add, add_add_add_comm, hw, add_zero]; exact hv
  · change 𝒮.π (v.1 + w.1) = y.2
    rw [map_add, hw', add_sub_cancel]

theorem Stab.kRead_eq_map {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {k : ℕ} {𝒮 : Stab E F (Fin k → ℝ) K}
    {T : FredholmOp E F} (h : 𝒮.Good T) {W : Type*} [AddCommGroup W] [Module ℝ W] {L : Submodule ℝ W} [FiniteDimensional ℝ L] (i : LinearMap.ker ((T.1.coprod 𝒮.c : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L) (r : Or T) :
    Module.Ray.map (maxPowEquiv (i.symm.trans (Stab.kerE h))) (stabRayEquiv T.2 h.surj i (stabSign T.1 • r)) = Stab.kRead h r := by
  have := rayMap_smul_stabRayEquiv T.2 h.surj i (i.symm.trans (Stab.kerE h)) (Stab.kerE h) (fun v => (congrArg (Stab.kerE h) (i.symm_apply_apply v)).symm) 1 (stabSign T.1 • r)
  rw [one_smul] at this
  exact this.trans (congrArg (stabRayEquiv T.2 h.surj (Stab.kerE h)) (one_smul ℝˣ (stabSign T.1 • r)))

/-! ## 2. The readings along a path -/

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- The orientation at an operator `L`, read in `λ(K)`. -/
theorem kRead_gen {x : X} (p : ChartPoint B x) (hf : B.IsScFredholmSection f) (T : FredholmOp ↥p.T ↥p.K) (hL : T.1 ∈ p.linSet f) {k : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (𝒮 : Stab ↥p.T ↥p.K (Fin k → ℝ) K) (h : 𝒮.Good T)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {N : Submodule ℝ W} [FiniteDimensional ℝ N] (i : LinearMap.ker ((T.1.coprod 𝒮.c : ↥p.T × (Fin k → ℝ) →L[ℝ] ↥p.K) : ↥p.T × (Fin k → ℝ) →ₗ[ℝ] ↥p.K) ≃ₗ[ℝ] N) (o : p.Or f hf) :
    Module.Ray.map (maxPowEquiv (i.symm.trans (Stab.kerE h))) ((((p.orEquivRay hf hL).trans (MulAction.toPerm (stabSign T.1))).trans (stabRayEquiv T.2 h.surj i)) o) = Stab.kRead h (p.orEquivRay hf hL o) :=
  Stab.kRead_eq_map h i (p.orEquivRay hf hL o)

section Kernels

variable {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace IsStabKernels

variable (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet)
include hΛ

/-- `T_q ∈ Lin(f, y(q))`, the linearization of `f + S_q` at `y(q)`. -/
theorem mem_linSet (q : Q) : (chartPtOf c hc (hy q) (hs q)).stabT hf (hΛ.isScPlusSection q) (hΛ.zero q) ∈ (chartPtOf c hc (hy q) (hs q)).linSet f := (chartPtOf c hc (hy q) (hs q)).stabT_mem_linSet hf (hΛ.isScPlusSection q) (hΛ.zero q) (hs q)

/-- `T_q` as a Fredholm operator. -/
def opT (q : Q) : FredholmOp (chartPtOf c hc (hy q) (hs q)).T (chartPtOf c hc (hy q) (hs q)).K := ⟨(chartPtOf c hc (hy q) (hs q)).stabT hf (hΛ.isScPlusSection q) (hΛ.zero q), (chartPtOf c hc (hy q) (hs q)).isFredholm_of_mem_linSet hf _ (mem_linSet hΛ hf hs q)⟩

/-- `(φ_q, π)`. -/
def stab (π : c.φ.model.E 0 →L[ℝ] K) (q : Q) : Stab (chartPtOf c hc (hy q) (hs q)).T (chartPtOf c hc (hy q) (hs q)).K (Fin k → ℝ) K :=
  ⟨(chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q, π.comp (chartPtOf c hc (hy q) (hs q)).T.subtypeL⟩

/-- The orientation `o` at `y(q)`, at the operator `T_q`. -/
def orT (q : Q) (o : (chartPtOf c hc (hy q) (hs q)).Or f hf) : Or (opT hΛ hf hs q) := orEquivRay _ hf (mem_linSet hΛ hf hs q) o

/-- `T_q ⊕ φ_q` is onto, and `Λ_q` is its kernel. -/
theorem surj_opT (q : Q) : Function.Surjective ((opT hΛ hf hs q).1.coprod ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q)) :=
  (hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec _ (fun _ => rfl) _ fun μ => ChartPoint.coe_stabPhi _ _ _ μ).1

/-- `ker (T_q ⊕ φ_q) ≅ Λ_q`. -/
def kerΛ (π : c.φ.model.E 0 →L[ℝ] K) (q : Q) : LinearMap.ker (((opT hΛ hf hs q).1.coprod (stab hΛ hs π q).c : _ →L[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K) : ↥(chartPtOf c hc (hy q) (hs q)).T × (Fin k → ℝ) →ₗ[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K) ≃ₗ[ℝ] Λ.L q :=
  kerEquivMap (chartPtOf c hc (hy q) (hs q)).T.subtypeL Subtype.val_injective (hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec _ (fun _ => rfl) (stab hΛ hs π q).c fun μ => ChartPoint.coe_stabPhi (chartPtOf c hc (hy q) (hs q)) (fun i => s i q) (fun i => hΛ.isSection i q) μ).2

theorem coe_kerΛ (π : c.φ.model.E 0 →L[ℝ] K) (q : Q) (v) : (kerΛ hΛ hf hs π q v : c.φ.model.E 0 × (Fin k → ℝ)) = ((v.1.1 : ↥(chartPtOf c hc (hy q) (hs q)).T).1, v.1.2) := rfl

/-- **The set of the parameters where `(φ_q, π)` stabilizes `T_q` is open.** -/
theorem eventually_good {π : c.φ.model.E 0 →L[ℝ] K} {q₀ : Q} (hg : (stab hΛ hs π q₀).Good (opT hΛ hf hs q₀)) : ∀ᶠ q in 𝓝 q₀, (stab hΛ hs π q).Good (opT hΛ hf hs q) := by
  let P : ∀ q, Λ.L q →ₗ[ℝ] K := fun q => ((π : c.φ.model.E 0 →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ (Λ.L q).subtype
  let e₀ := (kerΛ hΛ hf hs π q₀).symm.trans (Stab.kerE hg)
  have he₀ : ∀ v, (e₀ v : K) = P q₀ v := fun v => by
    obtain ⟨w, rfl⟩ := (kerΛ hΛ hf hs π q₀).surjective v
    exact congrArg (fun z => ((Stab.kerE hg z : (⊤ : Submodule ℝ K)) : K)) ((kerΛ hΛ hf hs π q₀).symm_apply_apply w)
  have hn : Λ.n = finrank ℝ K := (Λ.finrank_eq q₀).symm.trans (e₀.finrank_eq.trans (finrank_top ℝ K))
  obtain ⟨U, hU, h0, b, hb, hbU⟩ := Λ.exists_frame q₀
  have l0 : LinearIndependent ℝ fun i => π (b i q₀).1 := by
    have h1 : LinearIndependent ℝ fun i => (⟨b i q₀, (hbU q₀ h0).1 i⟩ : Λ.L q₀) := LinearIndependent.of_comp (Λ.L q₀).subtype (hbU q₀ h0).2
    have h2 := h1.map' ((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q₀ →ₗ[ℝ] (⊤ : Submodule ℝ K))) (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e₀.injective))
    have h3 : (((⊤ : Submodule ℝ K).subtype ∘ₗ (e₀ : Λ.L q₀ →ₗ[ℝ] (⊤ : Submodule ℝ K))) ∘ fun i => (⟨b i q₀, (hbU q₀ h0).1 i⟩ : Λ.L q₀)) = fun i => π (b i q₀).1 := funext fun i => he₀ _
    rwa [h3] at h2
  have hc0 : ContinuousAt (fun q => fun i => π (b i q).1) q₀ := continuousAt_pi.2 fun i => π.continuous.continuousAt.comp (continuous_fst.continuousAt.comp ((hb i).continuousAt (hU.mem_nhds h0)))
  filter_upwards [hc0.eventually l0.eventually, hU.mem_nhds h0] with q h1 h2
  have hs' : Function.Surjective (P q) := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← h1.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn]), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨b i q, (hbU q h2).1 i⟩, rfl⟩
  have hi : Function.Injective (P q) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((Λ.finrank_eq q).trans hn)).2 hs'
  refine Stab.good_of_ker (surj_opT hΛ hf hs q) (fun v hv hv' => ?_) fun w => ?_
  · have h3 : kerΛ hΛ hf hs π q ⟨v, hv⟩ = 0 := hi ((show P q (kerΛ hΛ hf hs π q ⟨v, hv⟩) = 0 from hv').trans (map_zero _).symm)
    exact congrArg Subtype.val ((kerΛ hΛ hf hs π q).map_eq_zero_iff.1 h3)
  · obtain ⟨v, hv⟩ := hs' w
    obtain ⟨v', rfl⟩ := (kerΛ hΛ hf hs π q).surjective v
    exact ⟨v'.1, v'.2, hv⟩

variable [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

/-- The transport of Chapter 6 between two parameters. -/
def pushQ (a b : Q) : (chartPtOf c hc (hy a) (hs a)).Or f hf ≃ (chartPtOf c hc (hy b) (hs b)).Or f hf :=
  hΛ.push hf a b rfl rfl (hs a) (hs b) _ (exists_lift_of_smooth c (hy a) (hs a)).choose_spec _ (exists_lift_of_smooth c (hy b) (hs b)).choose_spec

/-- The orientation at `y(q)` read in `λ(Λ_q)`. -/
def orΛ (q : Q) (o : (chartPtOf c hc (hy q) (hs q)).Or f hf) : Module.Ray ℝ (Λ.det q) := hΛ.orRay hf q rfl (hs q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec o

theorem orΛ_push (a b : Q) (o : (chartPtOf c hc (hy a) (hs a)).Or f hf) : orΛ hΛ hf hs b (pushQ hΛ hf hs a b o) = Λ.cont a b (orΛ hΛ hf hs a o) := by
  have h := hΛ.push_eq_orRay hf a b rfl rfl (hs a) (hs b) _ (exists_lift_of_smooth c (hy a) (hs a)).choose_spec _ (exists_lift_of_smooth c (hy b) (hs b)).choose_spec
  have h' : pushQ hΛ hf hs a b o = (hΛ.orRay hf b rfl (hs b) _ (exists_lift_of_smooth c (hy b) (hs b)).choose_spec).symm (Λ.contEquiv a b (orΛ hΛ hf hs a o)) := congrArg (fun g => g o) h
  rw [h']
  exact Equiv.apply_symm_apply _ _

/-- `Λ_q ≅ K` by `π`. -/
def eΛ {π : c.φ.model.E 0 →L[ℝ] K} (hg : ∀ q, (stab hΛ hs π q).Good (opT hΛ hf hs q)) (q : Q) : Λ.L q ≃ₗ[ℝ] (⊤ : Submodule ℝ K) := (kerΛ hΛ hf hs π q).symm.trans (Stab.kerE (hg q))

theorem coe_eΛ {π : c.φ.model.E 0 →L[ℝ] K} (hg : ∀ q, (stab hΛ hs π q).Good (opT hΛ hf hs q)) (q : Q) (v : Λ.L q) : (eΛ hΛ hf hs hg q v : K) = π v.1.1 := by
  obtain ⟨w, rfl⟩ := (kerΛ hΛ hf hs π q).surjective v
  exact congrArg (fun z => ((Stab.kerE (hg q) z : (⊤ : Submodule ℝ K)) : K)) ((kerΛ hΛ hf hs π q).symm_apply_apply w)

/-- The reading in `λ(Λ_q)`, written out. -/
theorem orRay_eq (q : Q) :
    hΛ.orRay hf q rfl (hs q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec = ((orEquivRay (chartPtOf c hc (hy q) (hs q)) hf (mem_linSet hΛ hf hs q)).trans (MulAction.toPerm (stabSign ((chartPtOf c hc (hy q) (hs q)).stabT hf (hΛ.isScPlusSection q) (hΛ.zero q))))).trans
       (stabRayEquiv (W := c.φ.model.E 0 × (Fin k → ℝ)) (L := Λ.L q) ((chartPtOf c hc (hy q) (hs q)).isFredholm_of_mem_linSet hf _ (mem_linSet hΛ hf hs q)) (hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec ((chartPtOf c hc (hy q) (hs q)).stabT hf (hΛ.isScPlusSection q) (hΛ.zero q)) (fun _ => rfl) ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q) fun μ => ChartPoint.coe_stabPhi (chartPtOf c hc (hy q) (hs q)) (fun i => s i q) (fun i => hΛ.isSection i q) μ).1 (kerEquivMap (chartPtOf c hc (hy q) (hs q)).T.subtypeL Subtype.val_injective (hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec ((chartPtOf c hc (hy q) (hs q)).stabT hf (hΛ.isScPlusSection q) (hΛ.zero q)) (fun _ => rfl) ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q) fun μ => ChartPoint.coe_stabPhi (chartPtOf c hc (hy q) (hs q)) (fun i => s i q) (fun i => hΛ.isSection i q) μ).2)) := by
  exact rfl

theorem map_orΛ {π : c.φ.model.E 0 →L[ℝ] K} (hg : ∀ q, (stab hΛ hs π q).Good (opT hΛ hf hs q)) (q : Q) (o : (chartPtOf c hc (hy q) (hs q)).Or f hf) : Module.Ray.map (maxPowEquiv (eΛ hΛ hf hs hg q)) (orΛ hΛ hf hs q o) = Stab.kRead (hg q) (orT hΛ hf hs q o) := by
  have h1 := congrArg (fun g => Module.Ray.map (maxPowEquiv (eΛ hΛ hf hs hg q)) (g o)) (orRay_eq hΛ hf hs q)
  refine h1.trans ?_
  exact kRead_gen (chartPtOf c hc (hy q) (hs q)) hf (opT hΛ hf hs q) (mem_linSet hΛ hf hs q) (stab hΛ hs π q) (hg q) (kerΛ hΛ hf hs π q) o

/-- **The reading in `λ(K)` does not change under the transport.** -/
theorem kRead_push {π : c.φ.model.E 0 →L[ℝ] K} (hg : ∀ q, (stab hΛ hs π q).Good (opT hΛ hf hs q)) (a b : Q) (o : (chartPtOf c hc (hy a) (hs a)).Or f hf) :
    Stab.kRead (hg b) (orT hΛ hf hs b (pushQ hΛ hf hs a b o)) = Stab.kRead (hg a) (orT hΛ hf hs a o) := by
  have h3 := Λ.cont_map (fun _ => π.comp (ContinuousLinearMap.fst ℝ (c.φ.model.E 0) (Fin k → ℝ))) ((π.comp (ContinuousLinearMap.fst ℝ (c.φ.model.E 0) (Fin k → ℝ))).continuous.comp continuous_snd)
    ((SubspaceFamily.constUnit (⊤ : Submodule ℝ K)).comp (ContinuousMap.const Q PUnit.unit)) (eΛ hΛ hf hs hg) (coe_eΛ hΛ hf hs hg) a b (orΛ hΛ hf hs a o)
  rw [← map_orΛ, ← map_orΛ, orΛ_push]
  exact h3.symm.trans (cont_const _ _ _ _)

/-- **The readings by `(φ_q, π)` do not change under the transport.** -/
theorem read_push {π : c.φ.model.E 0 →L[ℝ] K} (hg : ∀ q, (stab hΛ hs π q).Good (opT hΛ hf hs q)) (a b : Q) (o : (chartPtOf c hc (hy a) (hs a)).Or f hf) :
    Stab.read (hg b) (orT hΛ hf hs b (pushQ hΛ hf hs a b o)) = Stab.read (hg a) (orT hΛ hf hs a o) :=
  (Stab.read_eq_iff_kRead_eq _ _ _ _).2 (kRead_push hΛ hf hs hg a b o)

end IsStabKernels

end Kernels

end SFT.Orientation
