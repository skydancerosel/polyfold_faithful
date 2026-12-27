import SFT.Invariance.FloorGermCompare

/-!
# Families of isomorphic objects and the derivative of the isomorphism

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3, Definition 7.1.4 and §12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17.

Let `f(u)`, `f'(u)` be two sc¹-families of objects near `y` and `y'`, with families of vectors over them, and let the objects at each parameter `u` near `0` be isomorphic by a morphism `φ_u : f'(u) → f(u)` which carries the one vectors to the other ones. No continuity of `φ_u` in `u` is assumed. Then one morphism `σ : y' → y` satisfies
`Df(0) = Tσ ∘ Df'(0)`, and `μ(σ, ·)` carries the vectors at `0` to each other.

* `exists_index_limit`: one index for all vectors and all forms, for families of maps of the forms which have a linear limit.
* `exists_crossT_ext`: the map `σ̂` in the charts extends to an sc¹-map on a relatively open set.
* **`exists_mor_of_family`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.SBLocalization

noncomputable section

namespace SFT

/-! ## 1. One index -/

section Index

variable {ι : Type*} [Finite ι] {V F : ScBanach} {U : Set (V 0)} {K N : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [T2Space N]

/-- **One index for all vectors and all forms**: as `exists_index_scDeriv`, where the maps of the forms at `u ≠ 0` are any maps whose limits along the rays are linear. -/
theorem exists_index_limit (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {f : V 0 → F 0} {g : ι → V 0 → F 0} (hf : IsSc1 (E := V) (F := F) U f) (hg : ∀ i, IsSc1 (E := V) (F := F) U (g i)) {n : V 0 → K → N} {m : ι → V 0 → K → N} {n₀ : K →ₗ[ℝ] N} {m₀ : ι → K →ₗ[ℝ] N}
    (hn : ∀ (v : V 1) (w : K), Tendsto (fun t : ℝ => n (t • V.toBase 1 v) w) (𝓝[≠] 0) (𝓝 (n₀ w))) (hm : ∀ i (v : V 1) (w : K), Tendsto (fun t : ℝ => m i (t • V.toBase 1 v) w) (𝓝[≠] 0) (𝓝 (m₀ i w)))
    (h : ∀ᶠ u in 𝓝 (0 : V 0), ∃ i, f u = g i u ∧ ∀ w, n u w = m i u w) : ∃ i, (∀ v, scDeriv (E := V) (F := F) U f 0 v = scDeriv (E := V) (F := F) U (g i) 0 v) ∧ ∀ w, n₀ w = m₀ i w := by
  let a : (V 1 × K) →ₗ[ℝ] (F 0 × N) := (((scDeriv (E := V) (F := F) U f 0).comp (V.toBase 1)).toLinearMap).prodMap n₀
  let b : ι → (V 1 × K) →ₗ[ℝ] (F 0 × N) := fun i => (((scDeriv (E := V) (F := F) U (g i) 0).comp (V.toBase 1)).toLinearMap).prodMap (m₀ i)
  obtain ⟨i, hi⟩ := exists_forall_eq_of_forall_exists a b fun p => by
    obtain ⟨v, w⟩ := p
    have c1 : Tendsto (fun t : ℝ => t • V.toBase 1 v) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => t • V.toBase 1 v := continuous_id.smul continuous_const
      simpa using h3.tendsto 0
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ i, f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w := (c1.eventually h).filter_mono nhdsWithin_le_nhds
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ t : ℝ in 𝓝[≠] 0, f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w := by
      by_contra hc
      have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ¬ (f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w) := eventually_all.2 fun i => not_frequently.1 fun h3 => hc ⟨i, h3⟩
      obtain ⟨t, ⟨i, h3⟩, h4⟩ := (h1.and h2).exists
      exact h4 i h3
    have d1 := hasDerivAt_ray hU h0 hf v
    have d2 := hasDerivAt_ray hU h0 (hg i) v
    have e0 : f ((0 : ℝ) • V.toBase 1 v) = g i ((0 : ℝ) • V.toBase 1 v) := tendsto_nhds_unique_of_frequently_eq (d1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (d2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hi.mono fun t ht => ht.1)
    refine ⟨i, Prod.ext ?_ ?_⟩
    · exact tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.1 d1) (hasDerivAt_iff_tendsto_slope.1 d2) (hi.mono fun t ht => by rw [slope_def_module, slope_def_module, ht.1, e0])
    · exact tendsto_nhds_unique_of_frequently_eq (hn v w) (hm i v w) (hi.mono fun t ht => ht.2 w)
  refine ⟨i, fun v => ?_, fun w => congrArg Prod.snd (hi (0, w))⟩
  exact congrFun ((V.denseRange_inclK 0 1).equalizer (scDeriv (E := V) (F := F) U f 0).continuous (scDeriv (E := V) (F := F) U (g i) 0).continuous (funext fun v => congrArg Prod.fst (hi (v, 0)))) v

end Index

/-! ## 2. The map of a morphism in the charts -/

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B)

include E in
include E in
/-- **The map `σ̂` in the charts extends** to an sc¹-map on a relatively open set of the partial quadrant. -/
theorem exists_crossT_ext (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (p : ChartPoint B x) (p' : ChartPoint B x') :
    ∃ (C U₀ : Set (p.c.φ.model.E 0)) (g : p.c.φ.model.E 0 → p'.c.φ.model.E 0), IsRelOpenInQuadrant p.c.φ.model.E C U₀ ∧ IsSc1 U₀ g ∧
      ∀ᶠ y in 𝓝 x, p.c.φ y ∈ U₀ ∧ p'.c.φ (X.tgt ((X.sheetAt σ).srcInv y)) = g (p.c.φ y) := by
  set S := X.sheetAt σ
  have hxS : x ∈ S.srcSet := EpStrongBundle.mem_srcSet hx
  let a : ChartPoint B x := restrPt B x (EpStrongBundle.isOpen_srcSet σ) hxS hs
  have ha : a.c.φ.source ⊆ S.srcSet := restrPt_sub _ _ _ _
  set a' := (E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx') with ha'
  have hhat : S.hat x = x' := by
    subst hx hx'
    exact congrArg X.tgt (S.isScDiffeoOn_src.left_inv σ (X.mem_sheetAt σ))
  have hc : ContinuousAt S.hat x := S.isScDiffeoOn_hat.isScSmoothOn.continuousOn.continuousAt (S.isScDiffeoOn_hat.isOpen_source.mem_nhds hxS)
  have hc' : Tendsto S.hat (𝓝 x) (𝓝 x') := by have := hc.tendsto; rwa [hhat] at this
  obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 ((hc'.eventually (p'.c.φ.isOpen_source.eventually_mem p'.mem_source)).and ((p.c.φ.isOpen_source.eventually_mem p.mem_source).and (a.c.φ.isOpen_source.eventually_mem a.mem_source)))
  have hNs : N ⊆ p.c.φ.source := fun y hy => (n1 hy).2.1
  obtain ⟨O, o1, o2⟩ := p.c.φ.exists_isOpen_image_eq hNs n2
  let R := (p.baseRet a).restrict o1
  have hsub : R.U ⊆ (p.baseRet a).U := inter_subset_left
  have hpts : ∀ u ∈ R.U, ∃ y ∈ N, r p.c.R u = p.c.φ y := fun u hu => by
    obtain ⟨y, hy, -, hyu⟩ := p.exists_eq_of_mem_baseRet a (hsub hu)
    have h1 : p.c.φ y ∈ p.c.φ.model.O ∩ O := ⟨p.c.φ.mapsTo_model y hy, by rw [← hyu]; exact hu.2⟩
    rw [← o2] at h1
    obtain ⟨y', hy', e⟩ := h1
    exact ⟨y', hy', hyu.trans e.symm⟩
  have hyS : ∀ y ∈ N, y ∈ S.srcSet := fun y hy => ha (n1 hy).2.2
  have hat : ∀ y ∈ N, S.hat y ∈ a'.c.φ.source ∧ a'.c.φ (S.hat y) = a.c.φ y := fun y hy => by
    have h1 : (E.morIso σ).ϕ (S.hat y) = y := (E.morIso σ).base.right_inv y (hyS y hy)
    refine ⟨⟨S.isScDiffeoOn_hat.mapsTo (hyS y hy), ?_⟩, congrArg a.c.φ h1⟩
    change (E.morIso σ).ϕ (S.hat y) ∈ a.c.φ.source
    rw [h1]; exact (n1 hy).2.2
  have hf := (p.isSc1_transition a).of_subset hsub
  have hG := a'.isSc1_transition p'
  have hmaps : MapsTo (p.c.φ.transition a.c.φ ∘ p.baseRet a) R.U (a'.baseRet p').U := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    refine (a'.baseRet p').retract_subset ?_
    rw [ChartPoint.baseRet_retract]
    change p.c.φ.transition a.c.φ (r p.c.R u) ∈ _
    rw [e, p.c.φ.transition_apply a.c.φ (hNs hy)]
    have h1 := a'.c.φ.mem_overlap p'.c.φ (hat y hy).1 (n1 hy).1
    rwa [(hat y hy).2] at h1
  refine ⟨_, R.U, _, R.relOpen, (theorem_1_3_1' R.isScDomain (a'.baseRet p').isScDomain hf hG hmaps).1, ?_⟩
  filter_upwards [n2.mem_nhds n3] with y hy
  have hyO : p.c.φ y ∈ p.c.φ.model.O ∩ O := o2 ▸ mem_image_of_mem _ hy
  have hr : r p.c.R (p.c.φ y) = p.c.φ y := r_eq_self p.c.isRetraction (p.c.r_image ▸ hyO.1)
  refine ⟨⟨(p.baseRet a).retract_subset ?_, ?_⟩, ?_⟩
  · rw [ChartPoint.baseRet_retract]; exact p.c.φ.mem_overlap a.c.φ (hNs hy) (n1 hy).2.2
  · change r p.c.R (p.c.φ y) ∈ O
    rw [hr]; exact hyO.2
  have h1 : a'.baseRet p' (a.c.φ y) = a.c.φ y := (a'.baseRet p').apply_eq_self_of_mem_retract (by
    rw [ChartPoint.baseRet_retract, ← (hat y hy).2]; exact a'.c.φ.mem_overlap p'.c.φ (hat y hy).1 (n1 hy).1)
  change _ = a'.c.φ.transition p'.c.φ (a'.baseRet p' (p.c.φ.transition a.c.φ (r p.c.R (p.c.φ y))))
  rw [hr, p.c.φ.transition_apply a.c.φ (hNs hy), h1, ← (hat y hy).2, a'.c.φ.transition_apply p'.c.φ (hat y hy).1]
  rfl

/-! ## 3. Isomorphic families -/

/-- **Isomorphic families of objects with vectors.** `f(u)`, `f'(u)` are sc¹-families in the charts `p` at `y` and `p'` at `y'`, and `m(u) w`, `m'(u) w` the coordinates of vectors over them, with linear limits `m₀`, `m₀'` along the rays. For each `u` near `0` let there be a morphism `φ` from the object `f'(u)` to the object `f(u)` which carries the vectors with the coordinates `m'(u) w` to
those with the coordinates `m(u) w`. Then for one morphism `σ : y' → y` the derivatives and the limits correspond to each other by `Tσ` and `μ(σ, ·)`. -/
theorem exists_mor_of_family {y y' : Obj} (hs : y ∈ X.PObj.smoothSet) (hs' : y' ∈ X.PObj.smoothSet) (p : ChartPoint B y) (p' : ChartPoint B y') {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {K : Type*} [AddCommGroup K] [Module ℝ K]
    {f : V 0 → p.c.φ.model.E 0} {f' : V 0 → p'.c.φ.model.E 0} (hf : IsSc1 (E := V) (F := p.c.φ.model.E) U f) (hf' : IsSc1 (E := V) (F := p'.c.φ.model.E) U f') (hO : MapsTo f U p.c.φ.model.O) (hO' : MapsTo f' U p'.c.φ.model.O) (hf0 : f 0 = p.c.φ y) (hf0' : f' 0 = p'.c.φ y')
    {m : V 0 → K → p.c.F 0} {m' : V 0 → K → p'.c.F 0} {m₀ : K →ₗ[ℝ] p.c.F 0} {m₀' : K →ₗ[ℝ] ↥p'.K}
    (hm : ∀ (v : V 1) (w : K), Tendsto (fun t : ℝ => m (t • V.toBase 1 v) w) (𝓝[≠] 0) (𝓝 (m₀ w))) (hm' : ∀ (v : V 1) (w : K), Tendsto (fun t : ℝ => m' (t • V.toBase 1 v) w) (𝓝[≠] 0) (𝓝 (m₀' w : p'.c.F 0)))
    (h : ∀ᶠ u in 𝓝 (0 : V 0), ∃ φ : Mor, X.src φ = p'.c.φ.symm (f' u) ∧ X.tgt φ = p.c.φ.symm (f u) ∧ ∀ w, ∃ (w₂ : W) (h2 : P w₂ = X.src φ), (p'.c w₂).2 = m' u w ∧ (p.c (E.μ ⟨(φ, w₂), h2⟩)).2 = m u w) :
    ∃ (σ : Mor) (h1 : X.src σ = y') (h2 : X.tgt σ = y), (∀ (v : V 0) (hv : scDeriv (E := V) (F := p'.c.φ.model.E) U f' 0 v ∈ p'.T), scDeriv (E := V) (F := p.c.φ.model.E) U f 0 v = (crossT E σ h1 h2 hs' hs p' p ⟨_, hv⟩).1) ∧
      ∀ w, m₀ w = (crossK E σ h1 h2 hs' hs p' p (m₀' w)).1 := by
  have := X.finite_mor y' y
  let I := {φ : Mor | X.src φ = y' ∧ X.tgt φ = y}
  have : Finite I := X.finite_mor y' y
  -- the objects converge
  have cf : ContinuousAt f 0 := hf.choose_spec.isSc0.continuousOn_base.continuousAt (hU.mem_nhds h0)
  have cf' : ContinuousAt f' 0 := hf'.choose_spec.isSc0.continuousOn_base.continuousAt (hU.mem_nhds h0)
  have hy0 : p.c.φ.symm (f 0) = y := by rw [hf0]; exact p.c.φ.symm_apply_apply p.mem_source
  have hy0' : p'.c.φ.symm (f' 0) = y' := by rw [hf0']; exact p'.c.φ.symm_apply_apply p'.mem_source
  have hU0 := hU.mem_nhds h0
  have cy : Tendsto (fun u => p.c.φ.symm (f u)) (𝓝 0) (𝓝 y) := by
    have h1 := (p.c.φ.continuousOn_invFun (f 0) (hO h0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cf.tendsto, mem_of_superset hU0 hO⟩)
    exact (congrArg 𝓝 hy0) ▸ h1
  have cy' : Tendsto (fun u => p'.c.φ.symm (f' u)) (𝓝 0) (𝓝 y') := by
    have h1 := (p'.c.φ.continuousOn_invFun (f' 0) (hO' h0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cf'.tendsto, mem_of_superset hU0 hO'⟩)
    exact (congrArg 𝓝 hy0') ▸ h1
  -- the morphisms lie in finitely many sheets
  obtain ⟨S₁, k1, S₂, k2, k3⟩ := Filter.mem_inf_iff_superset.1 (X.eventually_mem_sheets y' y)
  obtain ⟨N₁, k4, k5⟩ := Filter.mem_comap.1 k1
  obtain ⟨N₂, k6, k7⟩ := Filter.mem_comap.1 k2
  have hsh : ∀ᶠ u in 𝓝 (0 : V 0), ∀ φ : Mor, X.src φ = p'.c.φ.symm (f' u) → X.tgt φ = p.c.φ.symm (f u) → ∃ σ : I, φ = (X.sheetAt σ.1).srcInv (X.src φ) := by
    filter_upwards [cy'.eventually k4, cy.eventually k6] with u u1 u2 φ h1 h2
    exact k3 ⟨k5 (by rw [mem_preimage, h1]; exact u1), k7 (by rw [mem_preimage, h2]; exact u2)⟩
  -- the maps of the morphisms in the charts
  choose C U₀ g g1 g2 g3 using fun σ : I => exists_crossT_ext E σ.1 σ.2.1 σ.2.2 hs' p' p
  have hin : ∀ᶠ u in 𝓝 (0 : V 0), u ∈ U ∧ ∀ σ : I, f' u ∈ U₀ σ ∧ p.c.φ (X.tgt ((X.sheetAt σ.1).srcInv (p'.c.φ.symm (f' u)))) = g σ (f' u) := by
    filter_upwards [hU0, eventually_all.2 fun σ : I => cy'.eventually (g3 σ)] with u u1 u2
    refine ⟨u1, fun σ => ?_⟩
    have h1 := u2 σ
    rwa [p'.c.φ.apply_symm_apply (hO' u1)] at h1
  obtain ⟨U₁, l1, l2, l3⟩ := _root_.mem_nhds_iff.1 hin
  have hs1 : U₁ ⊆ U := fun u hu => (l1 hu).1
  have hmp : ∀ σ : I, MapsTo f' U₁ (U₀ σ) := fun σ u hu => ((l1 hu).2 σ).1
  have hf1 : IsSc1 (E := V) (F := p.c.φ.model.E) U₁ f := hf.of_subset hs1
  have hf1' : IsSc1 (E := V) (F := p'.c.φ.model.E) U₁ f' := hf'.of_subset hs1
  have hgf : ∀ σ : I, IsSc1 (E := V) (F := p.c.φ.model.E) U₁ (g σ ∘ f') := fun σ => (theorem_1_3_1' (relOpen_univ l2).isScDomain (g1 σ).isScDomain hf1' (g2 σ) (hmp σ)).1
  -- the vectors
  let vec : V 0 → K → W := fun u w => p'.c.toPartialEquiv.symm (f' u, m' u w)
  let v₀ : K → W := fun w => p'.c.toPartialEquiv.symm (p'.c.φ y', (m₀' w : p'.c.F 0))
  have ht₀ : ∀ w, (p'.c.φ y', (m₀' w : p'.c.F 0)) ∈ p'.c.toPartialEquiv.target := fun w => by
    have h1 := p'.mem_K_of_mem (m₀' w).2
    rw [p'.toBase_z] at h1
    rw [p'.c.target_eq]; exact h1
  have hP₀ : ∀ w, P (v₀ w) = y' ∧ p'.c (v₀ w) = (p'.c.φ y', (m₀' w : p'.c.F 0)) := fun w => by
    have h1 := p'.c.toPartialEquiv.map_target (ht₀ w)
    have h2 := p'.c.toPartialEquiv.right_inv (ht₀ w)
    refine ⟨?_, h2⟩
    have h3 := p'.c.covers _ h1
    rw [h2] at h3
    rw [p'.c.source_eq] at h1
    exact (p'.c.φ.toPartialEquiv.injOn p'.mem_source h1 h3).symm
  have hgood : ∀ᶠ u in 𝓝 (0 : V 0), u ∈ U ∧ ∃ σ : I, f u = (g σ ∘ f') u ∧ ∀ w, (f' u, m' u w) ∈ p'.c.toPartialEquiv.target ∧ m u w = (p.c ((E.morIso σ.1).Ψ (vec u w))).2 := by
    filter_upwards [h, hsh, hin] with u u1 u2 u3
    obtain ⟨φ, h1, h2, h3⟩ := u1
    obtain ⟨σ, e⟩ := u2 φ h1 h2
    refine ⟨u3.1, σ, ?_, fun w => ?_⟩
    · have h4 := (u3.2 σ).2
      rw [← h1, ← e, h2, p.c.φ.apply_symm_apply (hO u3.1)] at h4
      exact h4
    · obtain ⟨w₂, h4, h5, h6⟩ := h3 w
      have h7 : w₂ ∈ p'.c.toPartialEquiv.source := by
        rw [p'.c.source_eq, mem_preimage, h4, h1]; exact p'.c.φ.symm_mapsTo (hO' u3.1)
      have h8 : p'.c w₂ = (f' u, m' u w) := Prod.ext ((p'.c.covers _ h7).trans (by rw [h4, h1]; exact p'.c.φ.apply_symm_apply (hO' u3.1))) h5
      have h9 : vec u w = w₂ := (congrArg p'.c.toPartialEquiv.symm h8.symm).trans (p'.c.toPartialEquiv.left_inv h7)
      refine ⟨h8 ▸ p'.c.toPartialEquiv.map_source h7, h6.symm.trans ?_⟩
      have ha : (X.sheetAt σ.1).srcInv (P w₂) = φ := (congrArg _ h4).trans e.symm
      have hb : P w₂ = X.src ((X.sheetAt σ.1).srcInv (P w₂)) := by rw [ha]; exact h4
      have hc : E.μ ⟨(φ, w₂), h4⟩ = (E.morIso σ.1).Ψ w₂ := ((E.sectionAct_of_eq _ hb).trans (E.μ_congr (q' := ⟨(φ, w₂), h4⟩) (Prod.ext ha rfl))).symm
      rw [hc, h9]
  have hray : ∀ v : V 1, Tendsto (fun t : ℝ => t • V.toBase 1 v) (𝓝[≠] 0) (𝓝 0) := fun v => by
    have h3 : Continuous fun t : ℝ => t • V.toBase 1 v := continuous_id.smul continuous_const
    have h4 := h3.tendsto 0
    rw [zero_smul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hlim : ∀ (σ : I) (v : V 1) (w : K), Tendsto (fun t : ℝ => (p.c ((E.morIso σ.1).Ψ (vec (t • V.toBase 1 v) w))).2) (𝓝[≠] 0) (𝓝 (p.c ((E.morIso σ.1).Ψ (v₀ w))).2) := fun σ v w => by
    have a1 : Tendsto (fun t : ℝ => (f' (t • V.toBase 1 v), m' (t • V.toBase 1 v) w)) (𝓝[≠] 0) (𝓝 (p'.c.φ y', (m₀' w : p'.c.F 0))) := by
      have a2 := cf'.tendsto.comp (hray v)
      rw [hf0'] at a2
      exact a2.prodMk_nhds (hm' v w)
    have a3 : Tendsto (fun t : ℝ => vec (t • V.toBase 1 v) w) (𝓝[≠] 0) (𝓝 (v₀ w)) :=
      (p'.c.continuousOn_invFun _ (ht₀ w)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨a1, ((hray v).eventually hgood).mono fun t ht => by obtain ⟨-, σ, -, h3⟩ := ht; exact (h3 w).1⟩)
    have hsm : v₀ w ∈ P ⁻¹' (X.sheetAt σ.1).srcSet := by rw [mem_preimage, (hP₀ w).1]; exact EpStrongBundle.mem_srcSet σ.2.1
    have a4 : ContinuousAt (E.morIso σ.1).Ψ (v₀ w) := (E.morIso σ.1).zero.isScSmoothOn_inv.continuousOn.continuousAt ((E.morIso σ.1).zero.isScSmoothOn_inv.isOpen.mem_nhds hsm)
    have hso : IsOpen p.c.toPartialEquiv.source := by rw [p.c.source_eq]; exact p.c.φ.isOpen_source.preimage B.continuous
    have hsm2 : (E.morIso σ.1).Ψ (v₀ w) ∈ p.c.toPartialEquiv.source := by
      have b1 : (X.sheetAt σ.1).srcInv (P (v₀ w)) = σ.1 := (congrArg _ ((hP₀ w).1.trans σ.2.1.symm)).trans ((X.sheetAt σ.1).isScDiffeoOn_src.left_inv _ (X.mem_sheetAt σ.1))
      have b2 : P (v₀ w) = X.src ((X.sheetAt σ.1).srcInv (P (v₀ w))) := by rw [b1, σ.2.1]; exact (hP₀ w).1
      rw [p.c.source_eq, mem_preimage, show (E.morIso σ.1).Ψ (v₀ w) = _ from E.sectionAct_of_eq _ b2, E.P_μ]
      change X.tgt ((X.sheetAt σ.1).srcInv (P (v₀ w))) ∈ _
      rw [b1, σ.2.2]; exact p.mem_source
    have a5 : ContinuousAt p.c.toPartialEquiv ((E.morIso σ.1).Ψ (v₀ w)) := p.c.continuousOn_toFun.continuousAt (hso.mem_nhds hsm2)
    exact (continuous_snd.tendsto _).comp (a5.tendsto.comp (a4.tendsto.comp a3))
  -- one morphism
  let n₀ : I → K →ₗ[ℝ] p.c.F 0 := fun σ => p.K.subtype ∘ₗ (crossK E σ.1 σ.2.1 σ.2.2 hs' hs p' p : ↥p'.K →ₗ[ℝ] ↥p.K) ∘ₗ m₀'
  have hn₀ : ∀ (σ : I) w, n₀ σ w = (p.c ((E.morIso σ.1).Ψ (v₀ w))).2 := fun σ w => by
    have b0 : P (v₀ w) = X.src σ.1 := (hP₀ w).1.trans σ.2.1.symm
    have b1 : (X.sheetAt σ.1).srcInv (P (v₀ w)) = σ.1 := (congrArg _ b0).trans ((X.sheetAt σ.1).isScDiffeoOn_src.left_inv _ (X.mem_sheetAt σ.1))
    have b2 : P (v₀ w) = X.src ((X.sheetAt σ.1).srcInv (P (v₀ w))) := by rw [b1]; exact b0
    have b3 : (E.morIso σ.1).Ψ (v₀ w) = E.μ ⟨(σ.1, v₀ w), b0⟩ := (E.sectionAct_of_eq _ b2).trans (E.μ_congr (q' := ⟨(σ.1, v₀ w), b0⟩) (Prod.ext b1 rfl))
    rw [b3]
    exact crossK_snd E σ.1 σ.2.1 σ.2.2 hs' hs p' p b0 (m₀' w) (congrArg Prod.snd (hP₀ w).2).symm
  obtain ⟨σ, q1, q2⟩ := exists_index_limit (n := m) (m := fun σ u w => (p.c ((E.morIso σ.1).Ψ (vec u w))).2) (n₀ := m₀) (m₀ := n₀) l2 l3 hf1 hgf hm (fun σ v w => by rw [hn₀]; exact hlim σ v w)
    (hgood.mono fun u hu => by obtain ⟨-, σ, h1, h2⟩ := hu; exact ⟨σ, h1, fun w => (h2 w).2⟩)
  refine ⟨σ.1, σ.2.1, σ.2.2, fun v hv => ?_, fun w => q2 w⟩
  have hz : (0 : V 1) ∈ V.lvlSet U₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact l3
  have e1 : scDeriv (E := V) (F := p.c.φ.model.E) U f 0 v = scDeriv (E := V) (F := p.c.φ.model.E) U₁ f 0 v := congrArg (fun L : V 0 →L[ℝ] p.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ l2) hf hf1 hs1 subset_rfl (fun _ _ => rfl) hz)
  have e2 : scDeriv (E := V) (F := p'.c.φ.model.E) U f' 0 v = scDeriv (E := V) (F := p'.c.φ.model.E) U₁ f' 0 v := congrArg (fun L : V 0 →L[ℝ] p'.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ l2) hf' hf1' hs1 subset_rfl (fun _ _ => rfl) hz)
  have e3 : levelMap f' 1 (0 : V 1) = p'.z := levelMap_eq_of_toBase_eq (by rw [p'.toBase_z, map_zero, hf0'])
  have e4 := scDeriv_comp_apply' (relOpen_univ l2) (g1 σ) hf1' (g2 σ) (hmp σ) hz v
  rw [e3, ← e2] at e4
  rw [e1, q1 v, ← e4]
  exact (crossT_eq_scDeriv E σ.1 σ.2.1 σ.2.2 hs' hs p' p (g1 σ) (g2 σ) (g3 σ) ⟨_, hv⟩).symm

end SFT
