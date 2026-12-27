import SFT.Orientation.PathPush
import SFT.Orientation.PathSub
import SFT.Perturbation.ParamOntoDense
import Polyfold.Chapter6.FamilySections

/-!
# The data along a path with given sections

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 6.6.4 and 6.6.5.

Let `γ` be a path in the domain of a chart, `S_q` sc⁺-sections with `(f + S_q)(γ(q)) = 0` and `T_q = (f + S_q)'(γ(q))`. The transport of the orientations along `γ` is computed with sc⁺-sections `s₁, …, s_k` for which `T_q ⊕ φ_q` is onto, `φ_q(λ) = Σ λᵢ sᵢ(q, γ(q))`. Here the sections are given.

* `exists_subspaceFamily_of_local`: a family of subspaces which is continuous near every point is a continuous family.
* **`IsStabKernels.exists_subfamily_of_surj`**: a selection of the sections with `T_q ⊕ φ_q` onto for all `q` has the property of the stabilized kernels.
* **`IsStabKernels.eventually_ontoSub`**: if the selection and the values of `T` on the kernel of `ρ : E → ℝᴹ` span the fibre at one parameter, they span it at the parameters nearby.
* `exists_isStabKernels_append`: given sections can be completed to sections with the property.
* **`exists_pathData_of_columns`**: the data with given sections `t₁, …, t_d`, when `T_q ⊕ φ_q` is onto for all `q ∈ [0, 1]`.
* `SpanAt`, **`exists_spanAt_Icc`**: the values of `T_q` on the kernel of `ρ` and finitely many members of a family with dense values span the fibres along `γ`.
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

/-! ## 1. Families of subspaces -/

/-- **A family of subspaces which is continuous near every point is continuous.** -/
theorem exists_subspaceFamily_of_local {Q W : Type*} [TopologicalSpace Q] [PreconnectedSpace Q] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : Q → Submodule ℝ W)
    (h : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧ ∃ Λ : SubspaceFamily U W, ∀ q : U, Λ.L q = L q) : ∃ Λ : SubspaceFamily Q W, Λ.L = L := by
  classical
  have hloc : IsLocallyConstant fun q => finrank ℝ (L q) := (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ => by
    obtain ⟨U, hU, h0, Λ, hΛ⟩ := h q₀
    filter_upwards [hU.mem_nhds h0] with q hq
    rw [← hΛ ⟨q, hq⟩, ← hΛ ⟨q₀, h0⟩, Λ.finrank_eq, Λ.finrank_eq]
  have hcst : ∀ q q', finrank ℝ (L q) = finrank ℝ (L q') := fun q q' => hloc.apply_eq_of_preconnectedSpace q q'
  rcases isEmpty_or_nonempty Q with he | ⟨⟨q₁⟩⟩
  · exact ⟨⟨L, 0, fun q => he.elim q, fun q => he.elim q, fun q => he.elim q⟩, rfl⟩
  refine ⟨⟨L, finrank ℝ (L q₁), fun q => ?_, fun q => hcst q q₁, fun q₀ => ?_⟩, rfl⟩
  · obtain ⟨U, hU, h0, Λ, hΛ⟩ := h q
    rw [← hΛ ⟨q, h0⟩]; exact Λ.finiteDimensional _
  · obtain ⟨U, hU, h0, Λ, hΛ⟩ := h q₀
    obtain ⟨V, hV, h0V, e, he, he'⟩ := Λ.exists_frame ⟨q₀, h0⟩
    have hn : Λ.n = finrank ℝ (L q₁) := by rw [← Λ.finrank_eq ⟨q₀, h0⟩, hΛ]; exact hcst _ _
    rw [← hn]
    refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val V hV, ⟨_, h0V, rfl⟩, fun i q => if hq : q ∈ U then e i ⟨q, hq⟩ else 0, fun i => ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [← hU.isOpenEmbedding_subtypeVal.continuousAt_iff]
      have e1 : ((fun q => if hq : q ∈ U then e i ⟨q, hq⟩ else 0) ∘ Subtype.val : U → W) = e i := funext fun q' => dif_pos q'.2
      exact (congrArg (fun g : U → W => ContinuousAt g q) e1).mpr ((he i).continuousAt (hV.mem_nhds hq))
    · rintro _ ⟨q, hq, rfl⟩
      have e1 : ∀ i, (if hq : (q : Q) ∈ U then e i ⟨q, hq⟩ else 0) = e i q := fun i => dif_pos q.2
      simp only [e1]
      rw [← hΛ q]; exact he' q hq

/-! ## 2. Selections of the sections -/

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- The map `φ` of a selection of the sections. -/
theorem stabPhi_select {x : X} (p : ChartPoint B x) {k m : ℕ} {s : Fin k → X → Y} (hs : ∀ i, IsSection P (s i)) {j : Fin m → Fin k} (hj : Injective j) (μ : Fin k → ℝ) (hμ : ∀ i ∉ range j, μ i = 0) :
    p.stabPhi (fun l => s (j l)) (fun l => hs (j l)) (fun l => μ (j l)) = p.stabPhi s hs μ := by
  refine Subtype.ext ?_
  rw [ChartPoint.coe_stabPhi, ChartPoint.coe_stabPhi]
  refine Finset.sum_of_injOn j hj.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun i _ hi => ?_) fun l _ => rfl
  rw [hμ i (fun ⟨l, hl⟩ => hi ⟨l, Finset.mem_coe.2 (Finset.mem_univ l), hl⟩), zero_smul]

section Select

variable {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
  (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet)

/-- The members of `Λ_q`. -/
theorem IsStabKernels.mem_iff (q : Q) (v : c.φ.model.E 0) (μ : Fin k → ℝ) :
    (v, μ) ∈ Λ.L q ↔ ∃ u : (chartPtOf c hc (hy q) (hs q)).T, u.1 = v ∧ (opT hΛ hf hs q).1 u + (chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) (fun i => hΛ.isSection i q) μ = 0 := by
  rw [(hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec (opT hΛ hf hs q).1 (fun _ => rfl) ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q) fun μ => ChartPoint.coe_stabPhi _ _ _ μ).2]
  constructor
  · rintro ⟨w, hw, hw'⟩
    refine ⟨w.1, congrArg Prod.fst hw', ?_⟩
    obtain rfl : w.2 = μ := congrArg Prod.snd hw'
    exact hw
  · rintro ⟨u, rfl, h⟩
    exact ⟨(u, μ), h, rfl⟩

/-- **The selection `j` of the sections and `T_q` on `ker ρ` span the fibre.** -/
def IsStabKernels.OntoSub {M m : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) (j : Fin m → Fin k) (q : Q) : Prop :=
  ∀ η : (chartPtOf c hc (hy q) (hs q)).K, ∃ v : (chartPtOf c hc (hy q) (hs q)).T, ρ v.1 = 0 ∧ ∃ μ : Fin m → ℝ,
    (opT hΛ hf hs q).1 v + (chartPtOf c hc (hy q) (hs q)).stabPhi (fun l => s (j l) q) (fun l => hΛ.isSection (j l) q) μ = η

/-- **This is an open condition**, when `ρ` is onto on the tangent spaces. -/
theorem IsStabKernels.eventually_ontoSub {M m : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) {j : Fin m → Fin k} (hj : Injective j) (hρ : ∀ q r, ∃ v : (chartPtOf c hc (hy q) (hs q)).T, ρ v.1 = r) {q₀ : Q} (h : IsStabKernels.OntoSub hΛ hf hs ρ j q₀) :
    ∀ᶠ q in 𝓝 q₀, IsStabKernels.OntoSub hΛ hf hs ρ j q := by
  classical
  let I' := {i : Fin k // i ∉ range j}
  have hρa : ∀ {q} (v v' : (chartPtOf c hc (hy q) (hs q)).T), ρ (v + v').1 = ρ v.1 + ρ v'.1 := fun v v' => map_add ρ (show c.φ.model.E 0 from v.1) v'.1
  have hρs : ∀ {q} (v v' : (chartPtOf c hc (hy q) (hs q)).T), ρ (v - v').1 = ρ v.1 - ρ v'.1 := fun v v' => map_sub ρ (show c.φ.model.E 0 from v.1) v'.1
  let e := Fintype.equivFin (I' ⊕ Fin M)
  let g : I' ⊕ Fin M → (c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] ℝ) := Sum.elim (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i.1).comp (ContinuousLinearMap.snd ℝ _ _)) fun m => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) m).comp ρ).comp (ContinuousLinearMap.fst ℝ _ _)
  let ℓ : c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] (Fin (Fintype.card (I' ⊕ Fin M)) → ℝ) := ContinuousLinearMap.pi fun i => g (e.symm i)
  have hℓ : ∀ (w : c.φ.model.E 0 × (Fin k → ℝ)) a, ℓ w = a ↔ (∀ i : I', w.2 i.1 = a (e (Sum.inl i))) ∧ ∀ m, ρ w.1 m = a (e (Sum.inr m)) := fun w a => by
    constructor
    · rintro rfl
      exact ⟨fun i => (congrArg (fun z => g z w) (e.symm_apply_apply (Sum.inl i))).symm, fun m => (congrArg (fun z => g z w) (e.symm_apply_apply (Sum.inr m))).symm⟩
    · rintro ⟨h1, h2⟩
      funext i
      obtain ⟨z, rfl⟩ := e.surjective i
      refine (congrArg (fun z => g z w) (e.symm_apply_apply z)).trans ?_
      cases z with
      | inl z => exact h1 z
      | inr z => exact h2 z
  have h0 : (Λ.L q₀).map (ℓ : c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] (Fin (Fintype.card (I' ⊕ Fin M)) → ℝ)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨v₁, hv₁⟩ := hρ q₀ fun m => a (e (Sum.inr m))
    let μ₁ : Fin k → ℝ := fun i => if hi : i ∉ range j then a (e (Sum.inl ⟨i, hi⟩)) else 0
    obtain ⟨v₂, hv₂, b, hb⟩ := h (-((opT hΛ hf hs q₀).1 v₁ + (chartPtOf c hc (hy q₀) (hs q₀)).stabPhi (fun i => s i q₀) (fun i => hΛ.isSection i q₀) μ₁))
    let μ₂ : Fin k → ℝ := extend j b 0
    have h3 : ∀ i ∉ range j, μ₂ i = 0 := fun i hi => extend_apply' _ _ _ hi
    have h4 : (fun l => μ₂ (j l)) = b := funext fun l => hj.extend_apply _ _ _
    have h5 := stabPhi_select (chartPtOf c hc (hy q₀) (hs q₀)) (fun i => hΛ.isSection i q₀) hj μ₂ h3
    rw [h4] at h5
    refine ⟨((v₁ + v₂).1, μ₁ + μ₂), (IsStabKernels.mem_iff hΛ hf hs q₀ _ _).2 ⟨v₁ + v₂, rfl, ?_⟩, (hℓ _ _).2 ⟨fun i => ?_, fun m => ?_⟩⟩
    · rw [h5] at hb
      rw [map_add, map_add, add_add_add_comm, hb, add_neg_cancel]
    · change μ₁ i.1 + μ₂ i.1 = _
      rw [h3 _ i.2, add_zero]; exact dif_pos i.2
    · refine (congrFun (hρa v₁ v₂) m).trans ?_
      rw [hv₂, add_zero, hv₁]
  filter_upwards [SubspaceFamily.eventually_map_eq_top Λ ℓ h0] with q hq η
  obtain ⟨⟨v, μ⟩, hv⟩ := surj_opT hΛ hf hs q η
  obtain ⟨⟨v', μ'⟩, hv', hℓ'⟩ := (hq ▸ Submodule.mem_top : ℓ (v.1, μ) ∈ (Λ.L q).map (ℓ : c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] (Fin (Fintype.card (I' ⊕ Fin M)) → ℝ)))
  obtain ⟨u, rfl, hu⟩ := (IsStabKernels.mem_iff hΛ hf hs q _ _).1 hv'
  obtain ⟨a1, a2⟩ := (hℓ _ _).1 hℓ'
  obtain ⟨b1, b2⟩ := (hℓ (v.1, μ) _).1 rfl
  have h3 : ∀ i ∉ range j, (μ - μ') i = 0 := fun i hi => sub_eq_zero.2 ((b1 ⟨i, hi⟩).trans (a1 ⟨i, hi⟩).symm)
  refine ⟨v - u, funext fun m => ?_, fun l => (μ - μ') (j l), ?_⟩
  · exact (congrFun (hρs v u) m).trans (sub_eq_zero.2 ((b2 m).trans (a2 m).symm))
  · rw [stabPhi_select (chartPtOf c hc (hy q) (hs q)) (fun i => hΛ.isSection i q) hj (μ - μ') h3, map_sub, map_sub, sub_add_sub_comm, hu, sub_zero]
    exact hv

end Select

/-- **A selection of the sections with `T_q ⊕ φ_q` onto for all `q`** has the property of the stabilized kernels. -/
theorem IsStabKernels.exists_subfamily_of_surj {Q : Type} [TopologicalSpace Q] [PreconnectedSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
    (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet) {m : ℕ} (j : Fin m → Fin k) (hj : Injective j)
    (hsurj : ∀ q, Surjective ((opT hΛ hf hs q).1.coprod ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun l => s (j l) q) fun l => hΛ.isSection (j l) q))) :
    ∃ Λ' : SubspaceFamily Q (c.φ.model.E 0 × (Fin m → ℝ)), IsStabKernels f c hc y hy S (fun i => s (j i)) Λ' := by
  have loc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧ ∃ Λ₁ : SubspaceFamily U (c.φ.model.E 0 × (Fin m → ℝ)), IsStabKernels f c hc (fun q : U => y q) (fun q => hy q) (fun q : U => S q) (fun i (q : U) => s (j i) q) Λ₁ := fun q₀ => by
    obtain ⟨N, hN, H⟩ := IsStabKernels.exists_subfamily hΛ hf hs q₀ j hj (hsurj q₀)
    exact ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, H (⟨Subtype.val, continuous_subtype_val⟩ : C(interior N, Q)) fun q => interior_subset q.2⟩
  let L : Q → Submodule ℝ (c.φ.model.E 0 × (Fin m → ℝ)) := fun q => (LinearMap.ker (((opT hΛ hf hs q).1.coprod ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun l => s (j l) q) fun l => hΛ.isSection (j l) q) : _ →L[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K) : ↥(chartPtOf c hc (hy q) (hs q)).T × (Fin m → ℝ) →ₗ[ℝ] ↥(chartPtOf c hc (hy q) (hs q)).K)).map
    ((((show ↥(chartPtOf c hc (hy q) (hs q)).T →L[ℝ] c.φ.model.E 0 from (chartPtOf c hc (hy q) (hs q)).T.subtypeL).prodMap (ContinuousLinearMap.id ℝ (Fin m → ℝ))) : ↥(chartPtOf c hc (hy q) (hs q)).T × (Fin m → ℝ) →L[ℝ] c.φ.model.E 0 × (Fin m → ℝ)) : ↥(chartPtOf c hc (hy q) (hs q)).T × (Fin m → ℝ) →ₗ[ℝ] c.φ.model.E 0 × (Fin m → ℝ))
  have hL : ∀ {U : Set Q} {Λ₁ : SubspaceFamily U (c.φ.model.E 0 × (Fin m → ℝ))}, IsStabKernels f c hc (fun q : U => y q) (fun q => hy q) (fun q : U => S q) (fun i (q : U) => s (j i) q) Λ₁ → ∀ q : U, Λ₁.L q = L q := fun h1 q =>
    (h1.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec (opT hΛ hf hs q).1 (fun _ => rfl) ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun l => s (j l) q) fun l => hΛ.isSection (j l) q) fun μ => ChartPoint.coe_stabPhi _ _ _ μ).2
  obtain ⟨Λ', hΛ'⟩ := exists_subspaceFamily_of_local L fun q₀ => by
    obtain ⟨U, hU, h0, Λ₁, h1⟩ := loc q₀
    exact ⟨U, hU, h0, Λ₁, hL h1⟩
  refine ⟨Λ', fun q => hΛ.isScPlusSection q, fun q => hΛ.zero q, fun i q => hΛ.isSection (j i) q, fun q => hΛ.exists_lift q, ?_⟩
  intro q x hx hxc z hz T hT φ hφ
  obtain ⟨U, hU, h0, Λ₁, h1⟩ := loc q
  have h2 := h1.spec ⟨q, h0⟩ hx hxc z hz T hT φ hφ
  rw [hΛ', ← hL h1 ⟨q, h0⟩]
  exact h2

/-! ## 3. Given sections -/

section Path

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)
  {c : StrongBundleChart PX P} (hc : B.IsChart c) {γ : (Fin 1 → ℝ) → X} (hγs : (rnPolyfold 1).IsScSmoothMap PX γ) (hγ : ∀ q, γ q ∈ c.φ.source) {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)}
  (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S)

include hS in
/-- The zeros of `f + S_q` as zeros over `ℝ × X`. -/
theorem eventually_isZeroAt_pullback (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q)) :
    ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd) (paramLift f hft.toIsScFredholmSection.isScSmooth.1) S) (q, γ q) := by
  filter_upwards [hz] with q hq
  have hG : IsSection (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd) (paramLift (n := 1) f hft.toIsScFredholmSection.isScSmooth.1) S) := (isSection_pullbackLift _).sectionAdd hS.1
  rw [isZeroAt_pullback_iff_pullbackSlice hG q (γ q), pullbackSlice_sectionAdd_paramLift hft.toIsScFredholmSection.isScSmooth.1 hS.1 q]
  exact hq

include hX hbump hft hγs hS in
/-- **Given sections `t₁, …, t_d` can be completed** to sections with the property of the stabilized kernels. -/
theorem exists_isStabKernels_append (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q))
    {d : ℕ} {t : Fin d → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (ht : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (t i)) :
    ∃ (k : ℕ) (s : Fin k → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)) (Λ : SubspaceFamily (Icc (0 : Fin 1 → ℝ) 1) (c.φ.model.E 0 × (Fin (d + k) → ℝ))),
      IsStabKernels f c hc (fun q : Icc (0 : Fin 1 → ℝ) 1 => γ q) (fun q => hγ q) (fun q => Polyfold.pullbackSlice S q) (fun i q => Polyfold.pullbackSlice (Fin.append t s i) q) Λ := by
  have hz' := eventually_isZeroAt_pullback hft hS hz
  obtain ⟨k, s, hs, hP⟩ := lemma_6_6_4 hX hbump hft hγs hS hz'
  have hst : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (Fin.append t s i) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact ht i
    · rw [Fin.append_right]; exact hs i
  have hG := theorem_3_1_18_tame hft.param hS
  have hP' := hP.and hz'
  refine ⟨k, s, exists_isStabKernels hft hγs hc (fun q _ => hγ q) hS hz' hst (hP'.mono fun q hq => ?_)⟩
  exact StrongBundle.isGeneralPositionGerm_paramSection_of_comp (prod_rn_isTame hX) hG hs hst (Fin.natAdd d) (fun i => (Fin.append_right _ _ _).symm) hq.2 hq.1

include hX hbump hγs hS in
/-- **The data along `γ` with the given sections `S` and `t₁, …, t_d`**, when `T_q ⊕ φ_q` is onto for all `q ∈ [0, 1]`. -/
theorem exists_pathData_of_columns (hs : ∀ q, γ q ∈ PX.smoothSet) (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q))
    {d : ℕ} {t : Fin d → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (ht : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (t i))
    (hon : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ h0 : IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q), ∀ η : (chartPtOf c hc (hγ q) (hs q)).K, ∃ (v : (chartPtOf c hc (hγ q) (hs q)).T) (μ : Fin d → ℝ),
      (show c.F 0 from ((chartPtOf c hc (hγ q) (hs q)).stabT hft.toIsScFredholmSection (hS.pullbackSlice q) h0 v).1) + ∑ i, μ i • c.principal (Polyfold.pullbackSlice (t i) q) (c.φ (γ q)) = η.1) :
    ∃ (D : PathData hft.toIsScFredholmSection c hc γ hγ) (h : D.k = d), D.S = S ∧ ∀ i, D.s (Fin.cast h.symm i) = t i := by
  obtain ⟨k, s, Λ, hΛ⟩ := exists_isStabKernels_append hX hbump hft hc hγs hγ hS hz ht
  have : PreconnectedSpace (Icc (0 : Fin 1 → ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 (convex_Icc 0 1).isPreconnected
  obtain ⟨Λ', hΛ'⟩ := IsStabKernels.exists_subfamily_of_surj hΛ hft.toIsScFredholmSection (fun q => hs q) (Fin.castAdd k) (Fin.castAdd_injective d k) fun q η => by
    obtain ⟨v, μ, h⟩ := hon q q.2 (hz.self_of_nhdsSet q q.2) η
    refine ⟨(v, μ), Subtype.ext (Eq.trans (congrArg (_ + ·) ?_) h)⟩
    refine (ChartPoint.coe_stabPhi _ _ _ μ).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.append_left]; rfl
  have e : (fun (i : Fin d) (q : Icc (0 : Fin 1 → ℝ) 1) => Polyfold.pullbackSlice (Fin.append t s (Fin.castAdd k i)) (q : Fin 1 → ℝ)) = fun (i : Fin d) (q : Icc (0 : Fin 1 → ℝ) 1) => Polyfold.pullbackSlice (t i) (q : Fin 1 → ℝ) := by
    funext i q; rw [Fin.append_left]
  exact ⟨⟨S, hS, eventually_isZeroAt_pullback hft hS hz, d, t, ht, Λ', e ▸ hΛ'⟩, rfl, rfl, fun i => rfl⟩

/-- The values of an operator with finite-dimensional cokernel on the kernel of `ρ : E → ℝᴹ` and finitely many vectors span the target. -/
theorem exists_fin_onto_ker {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (hT : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))) {M : ℕ} (ρ : E →L[ℝ] (Fin M → ℝ)) :
    ∃ (l : ℕ) (v : Fin l → F), ∀ w, ∃ (u : LinearMap.ker (ρ : E →ₗ[ℝ] Fin M → ℝ)) (τ : Fin l → ℝ), T u + ∑ j, τ j • v j = w := by
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := ℝ) (M := F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))
  obtain ⟨m', g', hg'⟩ := Module.Finite.exists_fin (R := ℝ) (M := LinearMap.range (ρ : E →ₗ[ℝ] Fin M → ℝ))
  choose b hb using fun i => Submodule.mkQ_surjective (LinearMap.range (T : E →ₗ[ℝ] F)) (g i)
  choose e he using fun i => (g' i).2
  refine ⟨m + m', Fin.append b fun i => T (e i), fun w => ?_⟩
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hg ▸ Submodule.mem_top : (LinearMap.range (T : E →ₗ[ℝ] F)).mkQ w ∈ Submodule.span ℝ (range g))
  have h1 : (LinearMap.range (T : E →ₗ[ℝ] F)).mkQ (w - ∑ i, α i • b i) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero, ← hα]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb]
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hg' ▸ Submodule.mem_top : (⟨ρ u, ⟨u, rfl⟩⟩ : LinearMap.range (ρ : E →ₗ[ℝ] Fin M → ℝ)) ∈ Submodule.span ℝ (range g'))
  have h2 : ∑ i, β i • ρ (e i) = ρ u := by
    have h3 := congrArg Subtype.val hβ
    rw [AddSubmonoidClass.coe_finsetSum] at h3
    exact (Finset.sum_congr rfl fun i _ => congrArg (β i • ·) (he i)).trans h3
  refine ⟨⟨u - ∑ i, β i • e i, ?_⟩, Fin.append α β, ?_⟩
  · change ρ (u - ∑ i, β i • e i) = 0
    rw [map_sub, map_sum, sub_eq_zero, ← h2]
    exact Finset.sum_congr rfl fun i _ => (map_smul ρ _ _).symm
  · have h3 : T u = w - ∑ i, α i • b i := hu
    change T (u - ∑ i, β i • e i) + _ = w
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [map_sub, h3, map_sum]
    simp only [map_smul]
    abel

/-- **The values of `T_q` on the tangent vectors in the kernel of `ρ` and the vectors `w₁, …, w_k` span the fibre over `γ(q)`.** -/
def SpanAt (hf : B.IsScFredholmSection f) (hs : ∀ q, γ q ∈ PX.smoothSet) {M : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) {k : ℕ} (w : Fin k → c.F 0) (q : Fin 1 → ℝ) : Prop :=
  ∀ (h0 : IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q)) (η : (chartPtOf c hc (hγ q) (hs q)).K), ∃ v : (chartPtOf c hc (hγ q) (hs q)).T, ρ v.1 = 0 ∧ ∃ μ : Fin k → ℝ,
    (show c.F 0 from ((chartPtOf c hc (hγ q) (hs q)).stabT hf (hS.pullbackSlice q) h0 v).1) + ∑ i, μ i • w i = η.1

/-- **There are finitely many such vectors in every dense subspace of the fibre.** -/
theorem exists_spanAt (hf : B.IsScFredholmSection f) (hs : ∀ q, γ q ∈ PX.smoothSet) {M : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) (q : Fin 1 → ℝ) {D : Submodule ℝ (chartPtOf c hc (hγ q) (hs q)).K} (hD : Dense (D : Set (chartPtOf c hc (hγ q) (hs q)).K)) :
    ∃ (k : ℕ) (d : Fin k → (chartPtOf c hc (hγ q) (hs q)).K), (∀ i, d i ∈ D) ∧ SpanAt hc hγ hS hf hs ρ (fun i => (d i).1) q := by
  by_cases h0 : IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q)
  swap
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun h => absurd h h0⟩
  set p := chartPtOf c hc (hγ q) (hs q) with hp
  set A : p.T →L[ℝ] p.K := p.stabT hf (hS.pullbackSlice q) h0 with hA
  have hA' : A.IsFredholm := p.isFredholm_of_mem_linSet hf _ (p.stabT_mem_linSet hf (hS.pullbackSlice q) h0 (hs q))
  let ρ' : p.T →L[ℝ] (Fin M → ℝ) := ρ ∘L (show ↥p.T →L[ℝ] c.φ.model.E 0 from p.T.subtypeL)
  obtain ⟨l, v, hv⟩ := exists_fin_onto_ker A hA'.finite_coker ρ'
  have : CompleteSpace (LinearMap.ker (ρ' : p.T →ₗ[ℝ] Fin M → ℝ)) := ρ'.isClosed_ker.completeSpace_coe
  obtain ⟨k, d, hd, hd'⟩ := exists_fin_dense_of_onto (A ∘L (LinearMap.ker (ρ' : p.T →ₗ[ℝ] Fin M → ℝ)).subtypeL) v hv hD
  refine ⟨k, d, hd, fun _ η => ?_⟩
  obtain ⟨u, τ, hu⟩ := hd' η
  refine ⟨u.1, u.2, τ, ?_⟩
  rw [← hu]
  exact congrArg ((show c.F 0 from (A u.1).1) + ·) (AddSubmonoidClass.coe_finsetSum (fun i => τ i • d i) Finset.univ).symm

include hX hbump hft hγs in
/-- **This is an open condition** in `[0, 1]` for vectors `w_i(q)` which are the values of sc⁺-sections, when `ρ` is onto on the tangent spaces. -/
theorem eventually_spanAt (hs : ∀ q, γ q ∈ PX.smoothSet) (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q))
    {M : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) (hρ : ∀ q r, ∃ v : (chartPtOf c hc (hγ q) (hs q)).T, ρ v.1 = r)
    {k : ℕ} {t : Fin k → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (ht : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (t i))
    {w : (Fin 1 → ℝ) → Fin k → c.F 0} (hw : ∀ i, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, c.principal (Polyfold.pullbackSlice (t i) q) (c.φ (γ q)) = w q i)
    {q₀ : Fin 1 → ℝ} (hq₀ : q₀ ∈ Icc (0 : Fin 1 → ℝ) 1) (h : SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (w q₀) q₀) :
    ∀ᶠ q in 𝓝[Icc 0 1] q₀, SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (w q) q := by
  obtain ⟨k', s, Λ, hΛ⟩ := exists_isStabKernels_append hX hbump hft hc hγs hγ hS hz ht
  have hsum : ∀ (q : Icc (0 : Fin 1 → ℝ) 1) (μ : Fin k → ℝ), (show c.F 0 from ((chartPtOf c hc (hγ q) (hs q)).stabPhi (fun l => Polyfold.pullbackSlice (Fin.append t s (Fin.castAdd k' l)) (q : Fin 1 → ℝ)) (fun l => hΛ.isSection (Fin.castAdd k' l) q) μ).1) = ∑ i, μ i • w q i := fun q μ => by
    refine (ChartPoint.coe_stabPhi _ _ _ μ).trans (Finset.sum_congr rfl fun i _ => congrArg (μ i • ·) ?_)
    rw [Fin.append_left]
    exact hw i q q.2
  have key : ∀ q : Icc (0 : Fin 1 → ℝ) 1, IsStabKernels.OntoSub hΛ hft.toIsScFredholmSection (fun q => hs q) ρ (Fin.castAdd k') q ↔ SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (w q) q := fun q => by
    constructor
    · intro H _ η
      obtain ⟨v, hv, μ, hμ⟩ := H η
      exact ⟨v, hv, μ, Eq.trans (congrArg (_ + ·) (hsum q μ).symm) (congrArg Subtype.val hμ)⟩
    · intro H η
      obtain ⟨v, hv, μ, hμ⟩ := H (hz.self_of_nhdsSet q q.2) η
      exact ⟨v, hv, μ, Subtype.ext (Eq.trans (congrArg (_ + ·) (hsum q μ)) hμ)⟩
  refine (eventually_nhds_subtype_iff (Icc (0 : Fin 1 → ℝ) 1) ⟨q₀, hq₀⟩ fun q => SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (w q) q).1 ?_
  exact (IsStabKernels.eventually_ontoSub hΛ hft.toIsScFredholmSection (fun q => hs q) ρ (Fin.castAdd_injective k k') (fun q r => hρ q r) ((key ⟨q₀, hq₀⟩).2 h)).mono fun q hq => (key q).1 hq

/-- More vectors keep the property. -/
theorem SpanAt.append {hf : B.IsScFredholmSection f} {hs : ∀ q, γ q ∈ PX.smoothSet} {M : ℕ} {ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)} {k k' : ℕ} {w : Fin k → c.F 0} {w' : Fin k' → c.F 0} {q : Fin 1 → ℝ}
    (h : SpanAt hc hγ hS hf hs ρ w q ∨ SpanAt hc hγ hS hf hs ρ w' q) : SpanAt hc hγ hS hf hs ρ (Fin.append w w') q := by
  rcases h with h | h
  · intro h0 η
    obtain ⟨v, hv, μ, hμ⟩ := h h0 η
    refine ⟨v, hv, Fin.append μ 0, Eq.trans (congrArg (_ + ·) ?_) hμ⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  · intro h0 η
    obtain ⟨v, hv, μ, hμ⟩ := h h0 η
    refine ⟨v, hv, Fin.append 0 μ, Eq.trans (congrArg (_ + ·) ?_) hμ⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]

include hX hbump hft hγs in
/-- **Finitely many members of a family span the fibres for all `q ∈ [0, 1]`**: the family consists of values `W_i(q)` of sc⁺-sections, and for each `q` it contains a dense subspace of the fibre. -/
theorem exists_spanAt_Icc (hs : ∀ q, γ q ∈ PX.smoothSet) (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q))
    {M : ℕ} (ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)) (hρ : ∀ q r, ∃ v : (chartPtOf c hc (hγ q) (hs q)).T, ρ v.1 = r)
    {ι : Type*} (W : ι → (Fin 1 → ℝ) → c.F 0) (hW : ∀ i, ∃ t : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X), (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection t ∧ ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, c.principal (Polyfold.pullbackSlice t q) (c.φ (γ q)) = W i q)
    (hD : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∃ D : Submodule ℝ (chartPtOf c hc (hγ q) (hs q)).K, Dense (D : Set (chartPtOf c hc (hγ q) (hs q)).K) ∧ ∀ d ∈ D, ∃ i, W i q = d.1) :
    ∃ (k : ℕ) (e : Fin k → ι), ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (fun i => W (e i) q) q := by
  refine isCompact_Icc.induction_on (p := fun U : Set (Fin 1 → ℝ) => ∃ (k : ℕ) (e : Fin k → ι), ∀ q ∈ U, SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (fun i => W (e i) q) q) ?_ ?_ ?_ ?_
  · exact ⟨0, Fin.elim0, fun q hq => absurd hq (notMem_empty q)⟩
  · rintro U V hUV ⟨k, e, h⟩
    exact ⟨k, e, fun q hq => h q (hUV hq)⟩
  · rintro U V ⟨k, e, h⟩ ⟨k', e', h'⟩
    refine ⟨k + k', Fin.append e e', fun q hq => ?_⟩
    have h1 := SpanAt.append hc hγ hS (hq.imp (h q) (h' q))
    have h2 : (fun i => W (Fin.append e e' i) q) = Fin.append (fun i => W (e i) q) fun i => W (e' i) q := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
    rw [h2]; exact h1
  · intro q₀ hq₀
    obtain ⟨D, hD1, hD2⟩ := hD q₀ hq₀
    obtain ⟨k, d, hd, h⟩ := exists_spanAt hc hγ hS hft.toIsScFredholmSection hs ρ q₀ hD1
    choose e he using fun i => hD2 _ (hd i)
    choose t ht ht' using fun i => hW (e i)
    have h1 : SpanAt hc hγ hS hft.toIsScFredholmSection hs ρ (fun i => W (e i) q₀) q₀ := by
      rw [show (fun i => W (e i) q₀) = fun i => (d i).1 from funext he]; exact h
    exact ⟨_, eventually_spanAt hX hbump hft hc hγs hγ hS hs hz ρ hρ ht (w := fun q i => W (e i) q) (fun i q hq => ht' i q hq) hq₀ h1, k, e, fun q hq => hq⟩

/-- The condition with all tangent vectors follows. -/
theorem SpanAt.zero {hf : B.IsScFredholmSection f} {hs : ∀ q, γ q ∈ PX.smoothSet} {M : ℕ} {ρ : c.φ.model.E 0 →L[ℝ] (Fin M → ℝ)} {k : ℕ} {w : Fin k → c.F 0} {q : Fin 1 → ℝ}
    (h : SpanAt hc hγ hS hf hs ρ w q) : SpanAt hc hγ hS hf hs (0 : c.φ.model.E 0 →L[ℝ] (Fin 0 → ℝ)) w q := fun h0 η =>
  (h h0 η).imp fun _ hv => ⟨rfl, hv.2⟩

include hX hbump hγs in
/-- **The data along `γ` with the given sections**, when `T_q` and the values `w_i(q)` of the sections span the fibres. -/
theorem exists_pathData_of_spanAt (hs : ∀ q, γ q ∈ PX.smoothSet) (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q))
    {k : ℕ} {t : Fin k → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (ht : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (t i))
    {w : (Fin 1 → ℝ) → Fin k → c.F 0} (hw : ∀ i, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, c.principal (Polyfold.pullbackSlice (t i) q) (c.φ (γ q)) = w q i)
    (h : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, SpanAt hc hγ hS hft.toIsScFredholmSection hs (0 : c.φ.model.E 0 →L[ℝ] (Fin 0 → ℝ)) (w q) q) :
    ∃ (D : PathData hft.toIsScFredholmSection c hc γ hγ) (h : D.k = k), D.S = S ∧ ∀ i, D.s (Fin.cast h.symm i) = t i :=
  exists_pathData_of_columns hX hbump hft hc hγs hγ hS hs hz ht fun q hq h0 η => by
    obtain ⟨v, -, μ, hμ⟩ := h q hq h0 η
    exact ⟨v, μ, Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => congrArg (μ i • ·) (hw i q hq))) hμ⟩

end Path

end SFT.Orientation
