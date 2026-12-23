import GWMemoir.G1WD11

/-!
# The sign of the integral of `pr^*α` for an arbitrary orientation of the section

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6 (p. 439), Theorem 15.4.1
(pp. 701–702) and Theorem 16.6.6 (p. 739), for the bundle `g1wBundle g1wPT2` over
`|G1wObj × T²|`, the projection `pr : Z → T²` and a smooth `2`-form `α` on `T² = ℝ²/ℤ²`.

Let `o` be an orientation of `f = (0, w)`.  At `y = (1, z = 1, w = 0, m)` the operators
`(f - (σ, 0))'(y) = (v, e) ↦ (D((z, w) ↦ (-σ(z), w)) v, 0)`, `σ(1) = 0`, have the kernel
`0 × T_mM`, and each one with a bijective derivative gives with `o` an orientation of it.

* `kerPos_iff_not_of_det`: for two sc⁺-sections whose operators have one kernel and differ by an
  endomorphism of negative determinant, the induced orientations of the kernel are opposite.
* **`g1wFrPos_iff_not`**: hence for `det D((z, w) ↦ (-σ(z), w)) < 0` (the branches of `Λ`) the
  orientation of the sheet is opposite to the one at `σ₀(z) = 1 - z`, where the operator is
  `(v, e) ↦ (v, 0)`.
* `G1wFrPosIdRep o b m`: the frame `b` of the sheet at `m` is positive for the latter.
* **`g1w_integral_pr`**: `∫_Q pr^*α = -(1/24) ∫_{T²} α` if `G1wFrPosIdRep o b m₀` holds, and
  `+(1/24) ∫_{T²} α` if not, for every `m₀`, every pair that controls compactness and every
  admissible canonically oriented `Q`; `g1w_integral_pr_add_d_of_pos`,
  `g1w_integral_pr_add_d_of_neg`: the same for `pr^*α + dη`.
* `g1w_exists_admissible_two`: such perturbations exist.
* `g1wFrPosIdRep_g1wOrRep`: for the complex orientation with `T²` oriented by `b`, the condition for
  an orthonormal basis `b'` is `det_b(b'₁, b'₂) > 0`; so both cases occur.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization StrongBundle StrongRetr MPolyfold Linearization15
  EpGroupoid

/-! ### Two sections with operators of opposite determinant -/

section Gen

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {y : A.Obj}

/-- The orientations of a common kernel `N` induced by `o` at two operators which differ by an
endomorphism of negative determinant: a ray of `Λ^max N` is the one iff it is not the other. -/
theorem orKer_eq_iff_not_of_det (hf : A.B.IsScFredholmSection f) (p : ChartPoint A.B y)
    (o : p.Or f hf) {T₀ T₁ : ↥p.T →L[ℝ] ↥p.K} (h₀ : T₀ ∈ p.linSet f) (h₁ : T₁ ∈ p.linSet f)
    (hs₀ : Surjective T₀) (hs₁ : Surjective T₁) {N : Submodule ℝ (p.c.φ.model.E 0)}
    (hN₀ : (LinearMap.ker (T₀ : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N)
    (hN₁ : (LinearMap.ker (T₁ : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N)
    [FiniteDimensional ℝ ↥p.T] [FiniteDimensional ℝ ↥p.K] (hNf : FiniteDimensional ℝ N)
    (Γ : ↥p.K →ₗ[ℝ] ↥p.K) (hΓ : ∀ u, T₁ u = Γ (T₀ u)) (hdet : LinearMap.det Γ < 0)
    {w : maxPow N} (hw : w ≠ 0) :
    p.orKer o h₁ hs₁ hN₁ = rayOfNeZero ℝ w hw ↔ ¬ p.orKer o h₀ hs₀ hN₀ = rayOfNeZero ℝ w hw := by
  have hopp : p.orKer o h₁ hs₁ hN₁ = -p.orKer o h₀ hs₀ hN₀ :=
    g1w_surjRay_eq_neg (p.convex_linSet hf) _ o h₀ h₁ hs₀ hs₁ Γ hΓ p.T.subtypeL
      Subtype.val_injective hN₀ hN₁ hdet
  rw [hopp]
  generalize p.orKer o h₀ hs₀ hN₀ = r
  have hself := Module.Ray.ne_neg_self (rayOfNeZero ℝ w hw)
  rcases ray_eq_or_eq_neg_of_finrank_eq_one (finrank_maxPow (E := N)) hw r with e | e
  · rw [e]; exact iff_of_false hself.symm (not_not_intro rfl)
  · rw [e, neg_neg]; exact iff_of_true rfl hself.symm

/-- **Positive frames read through the operator in a chart.** -/
theorem kerPos_iff_orKer (hf : A.B.IsScFredholmSection f) (hys : y ∈ A.X.PObj.smoothSet)
    (o : Orx f hf y hys) (hsec : A.B.HasScPlusSectionsThrough) {s : A.Obj → A.W}
    (hs : IsScPlusSectionOn A s univ) (hfs : f y = s y) {L : Set A.X.PObj.TangentSpace}
    (hL : ∀ α ∈ L, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace) (hvL : ∀ i, v i ∈ L)
    (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source)
    {N : Submodule ℝ (c.φ.model.E 0)} (hker : chartVec c.isChart '' L = (N : Set (c.φ.model.E 0)))
    (hsu : Surjective (subOp hf.isScSmooth hs (chartPtOf c hc hyc hys) (subset_univ _) hfs))
    (hN : (LinearMap.ker ((subOp hf.isScSmooth hs (chartPtOf c hc hyc hys) (subset_univ _) hfs :
      ↥(chartPtOf c hc hyc hys).T →L[ℝ] ↥(chartPtOf c hc hyc hys).K) :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)).map
      ((chartPtOf c hc hyc hys).T.subtypeL :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0) = N)
    (hNn : finrank ℝ N = n) (hmem : ∀ j, chartVec c.isChart (v j) ∈ N)
    (hne : wedge (fun j => (⟨chartVec c.isChart (v j), hmem j⟩ : N)) hNn.symm ≠ 0) :
    KerPos hf hys o hsec hs hfs L v ↔
      (chartPtOf c hc hyc hys).orKer (toChartOr hf hys c hc hyc o)
        (subOp_mem_linSet hf isOpen_univ hs (chartPtOf c hc hyc hys) (subset_univ _) hfs hys hsec)
        hsu hN = rayOfNeZero ℝ _ hne := by
  let p := chartPtOf c hc hyc hys
  have hdim := (congrArg (fun N : Submodule ℝ (p.c.φ.model.E 0) => finrank ℝ N) hN).trans hNn
  have hker' : chartVec c.isChart '' L = kerSet c f s p.z :=
    hker.trans ((kerSet_eq_coe_map_ker hf.isScSmooth hs p (subset_univ _) hfs).trans
      (congrArg (fun N : Submodule ℝ (p.c.φ.model.E 0) => (N : Set (p.c.φ.model.E 0))) hN)).symm
  refine (kerPos_iff_chart hf hys o hsec hs hfs hL v c hc hyc hker' hsu hdim).trans ?_
  refine (mem_kerFrames_iff hf isOpen_univ hs p (subset_univ _) hfs hys hsec hsu
    (toChartOr hf hys c hc hyc o) L hdim rfl
    (subOp_mem_linSet hf isOpen_univ hs p (subset_univ _) hfs hys hsec) hsu hN hNn v).trans ?_
  exact ⟨fun ⟨_, _, _, e⟩ => e, fun e => ⟨hvL, hmem, hne, e⟩⟩

/-- **Positive frames for two sc⁺-sections whose operators have the same kernel and differ by an
endomorphism of negative determinant** (2021 pp. 701–702): a frame of the kernel is positive for the
one iff it is not positive for the other. -/
theorem kerPos_iff_not_of_det (hf : A.B.IsScFredholmSection f) (hys : y ∈ A.X.PObj.smoothSet)
    (o : Orx f hf y hys) (hsec : A.B.HasScPlusSectionsThrough) {s₀ s₁ : A.Obj → A.W}
    (hs₀ : IsScPlusSectionOn A s₀ univ) (hs₁ : IsScPlusSectionOn A s₁ univ)
    (hfs₀ : f y = s₀ y) (hfs₁ : f y = s₁ y) {L : Set A.X.PObj.TangentSpace}
    (hL : ∀ α ∈ L, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = y) {n : ℕ}
    (v : Fin n → A.X.PObj.TangentSpace) (hvL : ∀ i, v i ∈ L)
    (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source)
    {N : Submodule ℝ (c.φ.model.E 0)} (hker : chartVec c.isChart '' L = (N : Set (c.φ.model.E 0)))
    (hsu₀ : Surjective (subOp hf.isScSmooth hs₀ (chartPtOf c hc hyc hys) (subset_univ _) hfs₀))
    (hsu₁ : Surjective (subOp hf.isScSmooth hs₁ (chartPtOf c hc hyc hys) (subset_univ _) hfs₁))
    (hN₀ : (LinearMap.ker ((subOp hf.isScSmooth hs₀ (chartPtOf c hc hyc hys) (subset_univ _) hfs₀ :
      ↥(chartPtOf c hc hyc hys).T →L[ℝ] ↥(chartPtOf c hc hyc hys).K) :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)).map
      ((chartPtOf c hc hyc hys).T.subtypeL :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0) = N)
    (hN₁ : (LinearMap.ker ((subOp hf.isScSmooth hs₁ (chartPtOf c hc hyc hys) (subset_univ _) hfs₁ :
      ↥(chartPtOf c hc hyc hys).T →L[ℝ] ↥(chartPtOf c hc hyc hys).K) :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)).map
      ((chartPtOf c hc hyc hys).T.subtypeL :
        ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0) = N)
    [FiniteDimensional ℝ ↥(chartPtOf c hc hyc hys).T]
    [FiniteDimensional ℝ ↥(chartPtOf c hc hyc hys).K] (hNf : FiniteDimensional ℝ N)
    (hNn : finrank ℝ N = n) (hmem : ∀ j, chartVec c.isChart (v j) ∈ N)
    (hli : LinearIndependent ℝ fun j => (⟨chartVec c.isChart (v j), hmem j⟩ : N))
    (Γ : ↥(chartPtOf c hc hyc hys).K →ₗ[ℝ] ↥(chartPtOf c hc hyc hys).K)
    (hΓ : ∀ u, subOp hf.isScSmooth hs₁ (chartPtOf c hc hyc hys) (subset_univ _) hfs₁ u =
      Γ (subOp hf.isScSmooth hs₀ (chartPtOf c hc hyc hys) (subset_univ _) hfs₀ u))
    (hdet : LinearMap.det Γ < 0) :
    KerPos hf hys o hsec hs₁ hfs₁ L v ↔ ¬ KerPos hf hys o hsec hs₀ hfs₀ L v := by
  have hne := (wedge_ne_zero_iff hNn.symm).2 hli
  rw [kerPos_iff_orKer hf hys o hsec hs₁ hfs₁ hL v hvL c hc hyc hker hsu₁ hN₁ hNn hmem hne,
    kerPos_iff_orKer hf hys o hsec hs₀ hfs₀ hL v hvL c hc hyc hker hsu₀ hN₀ hNn hmem hne]
  exact orKer_eq_iff_not_of_det hf (chartPtOf c hc hyc hys) _ _ _ hsu₀ hsu₁ hN₀ hN₁ hNf Γ hΓ
    hdet hne

end Gen

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-! ### The chart point -/

section ChartPt

variable (hM : IsLocallyRn PM n) {c : StrongBundleChart PM (g1wPM : M → M)}
  (hc : (g1wZ0 PM).IsChart c) {m : M} (hmc : m ∈ c.φ.source)

include hmc in
theorem mem_g1wChM_one :
    ((g1wOne, m) : G1wObj × M) ∈ (g1wChM (PM := PM) g1wOne c isOpen_univ).φ.source :=
  ((g1wCh g1wOne).prod c).mem_restrictInter_source isOpen_univ ⟨mem_g1wCh g1wOne, hmc⟩
    (mem_univ _)

/-- **The chart point at `(1, z = 1, w = 0, m)`** in the product chart centred there, for a parameter
space of dimension `n`. -/
abbrev g1wPn : ChartPoint (g1wAM PM).B ((g1wOne, m) : G1wObj × M) :=
  chartPtOf (g1wChM g1wOne c isOpen_univ) (isChart_g1wChM g1wOne hc isOpen_univ)
    (mem_g1wChM_one hmc) (mem_smoothSet_g1wAM hM (g1wOne, m))

theorem g1wPn_z_fst : ((g1wPn hM hc hmc).c.φ.model.E.toBase 1 (g1wPn hM hc hmc).z :
    (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0 := by
  rw [(g1wPn hM hc hmc).toBase_z]
  exact g1wCh_self g1wOne

/-- The subspace `0 × E'` of `ℝ⁴ × E'`. -/
def g1wPnN : Submodule ℝ ((g1wPn hM hc hmc).c.φ.model.E 0) :=
  LinearMap.range (LinearMap.inr ℝ (Fin 4 → ℝ) (c.φ.model.E 0))

theorem mem_g1wPnN {v : (g1wPn hM hc hmc).c.φ.model.E 0} :
    v ∈ g1wPnN hM hc hmc ↔ (v : (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0 :=
  ⟨by rintro ⟨w, rfl⟩; rfl, fun h => ⟨(v : (Fin 4 → ℝ) × c.φ.model.E 0).2, Prod.ext h.symm rfl⟩⟩

theorem finrank_g1wPnN : finrank ℝ (g1wPnN hM hc hmc) = finrank ℝ (c.φ.model.E 0) :=
  LinearMap.finrank_range_of_inj LinearMap.inr_injective

variable (hR : ∀ w, c.R w = w)

include hR in
/-- All of `ℝ⁴ × E'` is tangent. -/
theorem g1wPn_T (v : (g1wPn hM hc hmc).c.φ.model.E 0) : v ∈ (g1wPn hM hc hmc).T := by
  let q := g1wPn hM hc hmc
  have hr : r q.c.R = id := r_g1wChM isOpen_univ g1wOne hR
  have hDr : scDeriv q.c.U (r q.c.R) q.z = ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt q.c.relOpen
      (isScSmooth_id q.c.relOpen.isScDomain 1).isSc1 q.mem_U (hasFDerivAt_id _)
  exact ⟨v, congrArg (fun S : q.c.φ.model.E 0 →L[ℝ] q.c.φ.model.E 0 => S v) hDr⟩

include hR in
/-- All of `ℝ⁴ × F'` is the fibre. -/
theorem g1wPn_K (v : (g1wPn hM hc hmc).c.F 0) : v ∈ (g1wPn hM hc hmc).K := by
  let q := g1wPn hM hc hmc
  exact (mem_rangeS_ρCLM_iff q.c.isRetraction q.mem_O q.mem_U).2
    ⟨(q.c.φ.model.E.toBase 1 q.z, v), ⟨q.mem_U, mem_univ _⟩, g1wChM_R isOpen_univ g1wOne hR _⟩

variable [Subsingleton (c.F 0)]

/-- `K_z ≅ ℝ⁴`. -/
def g1wPnK : ↥(g1wPn hM hc hmc).K ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective
    ((LinearMap.fst ℝ (Fin 4 → ℝ) (c.F 0)).comp (g1wPn hM hc hmc).K.subtype)
    ⟨fun _ _ h => Subtype.ext (Prod.ext h (Subsingleton.elim (α := c.F 0) _ _)),
      fun u => ⟨⟨((u, 0) : (Fin 4 → ℝ) × c.F 0), g1wPn_K hM hc hmc hR _⟩, rfl⟩⟩

theorem g1wPnK_apply (v : ↥(g1wPn hM hc hmc).K) :
    g1wPnK hM hc hmc hR v = (v.1 : (Fin 4 → ℝ) × c.F 0).1 := rfl

/-- The global sc⁺-section `(σ, 0)`. -/
theorem isScPlusSectionOn_g1wBrM {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    IsScPlusSectionOn (g1wAM PM) (g1wBrM PM σ) univ :=
  IsScPlusSectionOn.of_isScPlusSection (isScPlusSection_g1wBrM hσ) isOpen_univ

/-- The operator `(f - (σ, 0))'(1, 1, 0, m)` in the chart point. -/
abbrev g1wPnOp (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0) :
    ↥(g1wPn hM hc hmc).T →L[ℝ] ↥(g1wPn hM hc hmc).K :=
  subOp (A := g1wAM PM) hf.isScSmooth (isScPlusSectionOn_g1wBrM hσ) (g1wPn hM hc hmc)
    (subset_univ _) (g1wFM_one_eq h m)

/-- **`(f - (σ, 0))'(1, 1, 0, m) (v, e) = (D((z, w) ↦ (-σ(z), w)) v, 0)`.** -/
theorem g1wPnK_op (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0) (v : ↥(g1wPn hM hc hmc).T) :
    g1wPnK hM hc hmc hR (g1wPnOp hM hc hmc hf hσ h v) =
      fderiv ℝ (g1wSub σ) g1wOne.2 (v.1 : (Fin 4 → ℝ) × c.φ.model.E 0).1 := by
  rw [g1wPnK_apply, coe_subOp]
  have hD := subDeriv_g1wFM isOpen_univ hM hσ g1wOne hc hR (g1wPn hM hc hmc).mem_U
    (g1wPn_z_fst hM hc hmc)
  exact congrArg (fun S : (Fin 4 → ℝ) × c.φ.model.E 0 →L[ℝ] (Fin 4 → ℝ) × c.F 0 =>
    (S (v.1 : (Fin 4 → ℝ) × c.φ.model.E 0)).1) hD

include hR in
theorem surjective_g1wPnOp (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0) (hb : Bijective (fderiv ℝ (g1wSub σ) g1wOne.2)) :
    Surjective (g1wPnOp hM hc hmc hf hσ h) := fun k => by
  obtain ⟨u, hu⟩ := hb.2 (g1wPnK hM hc hmc hR k)
  refine ⟨⟨((u, 0) : (Fin 4 → ℝ) × c.φ.model.E 0), g1wPn_T hM hc hmc hR _⟩, ?_⟩
  exact (g1wPnK hM hc hmc hR).injective ((g1wPnK_op hM hc hmc hR hf hσ h _).trans hu)

include hR in
/-- **The kernel of the operator is `0 × E'`.** -/
theorem map_ker_g1wPnOp (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)) {σ : ℂ → ℂ}
    (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0) (hb : Bijective (fderiv ℝ (g1wSub σ) g1wOne.2)) :
    (LinearMap.ker ((g1wPnOp hM hc hmc hf hσ h :
      ↥(g1wPn hM hc hmc).T →L[ℝ] ↥(g1wPn hM hc hmc).K) :
        ↥(g1wPn hM hc hmc).T →ₗ[ℝ] ↥(g1wPn hM hc hmc).K)).map
      ((g1wPn hM hc hmc).T.subtypeL :
        ↥(g1wPn hM hc hmc).T →ₗ[ℝ] (g1wPn hM hc hmc).c.φ.model.E 0) = g1wPnN hM hc hmc := by
  have key : ∀ v : ↥(g1wPn hM hc hmc).T, g1wPnOp hM hc hmc hf hσ h v = 0 ↔
      (v.1 : (Fin 4 → ℝ) × c.φ.model.E 0).1 = 0 := fun v => by
    rw [← (g1wPnK hM hc hmc hR).map_eq_zero_iff, g1wPnK_op hM hc hmc hR hf hσ h v]
    exact ⟨fun h0 => hb.1 (h0.trans (map_zero _).symm), fun h0 =>
      (congrArg (fderiv ℝ (g1wSub σ) g1wOne.2) h0).trans (map_zero _)⟩
  ext v
  rw [mem_g1wPnN]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (key w).1 hw
  · intro hv
    exact ⟨⟨v, g1wPn_T hM hc hmc hR v⟩, (key _).2 hv, rfl⟩

end ChartPt

/-! ### The sheet in the chart -/

/-- The sheet `{(1, 1, 0)} × M` through `(1, 1, 0, m)`, in the product chart: the image of
`w ∈ T_mM` is `(0, w)`. -/
theorem chartVec_g1wChM_in {c : StrongBundleChart PM (g1wPM : M → M)}
    {α : PM.TangentSpace} (hα : PM.levelVal 1 (PM.tangentProj α) ∈ c.φ.source) :
    (chartVec (g1wChM (PM := PM) g1wOne c isOpen_univ).isChart
        (MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) α) : (Fin 4 → ℝ) × c.φ.model.E 0) =
      (0, chartVec c.isChart α) :=
  chartVec_tangentMap_of_scOperator (isScSmoothMap_g1wIn PM) c.isChart
    (g1wChM (PM := PM) g1wOne c isOpen_univ).isChart
    (ScBanach.prodInrOp (g1wCh g1wOne).φ.model.E c.φ.model.E)
    (fun _ hx => ⟨mem_g1wChM_one hx, Prod.ext (g1wCh_self g1wOne) rfl⟩) hα

/-- **The chart vectors of the sheet are `0 × E'`**, if `T_mM` has a frame of `n = dim E'`
vectors. -/
theorem chartVec_image_sheet (hM : IsLocallyRn PM n) {c : StrongBundleChart PM (g1wPM : M → M)}
    (hc : (g1wZ0 PM).IsChart c) {m : M} (hmc : m ∈ c.φ.source)
    [FiniteDimensional ℝ (c.φ.model.E 0)] (hn : finrank ℝ (c.φ.model.E 0) = n)
    (hu : PM.IsSmoothSubmanifold univ) {w : Fin n → PM.TangentSpace}
    (hw : ∀ j, w j ∈ PM.submanifoldTangent univ m)
    (hwi : LinearIndependent ℝ fun j => chartVec c.isChart (w j)) :
    chartVec (g1wPn hM hc hmc).c.isChart ''
        (g1wAM PM).X.PObj.submanifoldTangent ((fun m : M => (g1wOne, m)) '' univ) (g1wOne, m) =
      g1wPnN hM hc hmc := by
  obtain ⟨N, hN, -⟩ := exists_submodule_chartTangent c.isChart hu (mem_univ m) hmc
  have hNt : N = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← hwi.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rw [hN]
    exact ⟨w j, hw j, rfl⟩
  have hT : (g1wAM PM).X.PObj.submanifoldTangent ((fun m : M => (g1wOne, m)) '' univ)
      (g1wOne, m) = MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) ''
        PM.submanifoldTangent univ m :=
    submanifoldTangent_image_prodMk (isScSmoothMap_g1wIn PM) hu (mem_univ m)
  have hl : ∀ α ∈ PM.submanifoldTangent univ m,
      PM.levelVal 1 (PM.tangentProj α) ∈ c.φ.source := fun α hα => by
    rw [levelVal_tangentProj_of_mem hα]; exact hmc
  rw [hT]
  ext v
  refine Iff.trans ?_ (mem_g1wPnN hM hc hmc).symm
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact congrArg Prod.fst (chartVec_g1wChM_in (hl α hα))
  · intro hv
    have hv2 : (v : (Fin 4 → ℝ) × c.φ.model.E 0).2 ∈ PM.chartTangent c.isChart univ m := by
      rw [← hN, hNt]; exact mem_univ _
    obtain ⟨α, hα, hαv⟩ := hv2
    exact ⟨_, ⟨α, hα, rfl⟩, (chartVec_g1wChM_in (hl α hα)).trans (Prod.ext hv.symm hαv)⟩

/-! ### The sign at a branch and at the identity -/

/-- **The orientation of the sheet at a branch is opposite to the one at the identity** (2021
pp. 701–702): for a frame `w` of `T_mM` and `σ(1) = 0` with
`det D((z, w) ↦ (-σ(z), w)) < 0`, the frame `(0, w)` of the sheet is positive for the orientation of
`ker (f - (σ, 0))'` induced by `o` iff it is not positive for the one of `ker (f - (σ₀, 0))'`,
`σ₀(z) = 1 - z`, where the operator is `(v, e) ↦ (v, 0)`. -/
theorem g1wFrPos_iff_not (hM : IsLocallyRn PM n)
    {hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM)}
    (hsec : (g1wAM PM).B.HasScPlusSectionsThrough)
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy) (m : M)
    (hu : PM.IsSmoothSubmanifold univ) {w : Fin n → PM.TangentSpace}
    (hw : ∀ j, w j ∈ PM.submanifoldTangent univ m) {φ : MChart M} (hφ : PM.IsChart φ)
    (hmφ : m ∈ φ.source) (hwi : LinearIndependent ℝ fun j => chartVec hφ (w j))
    {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (h : σ 1 = 0)
    (hb : Bijective (fderiv ℝ (g1wSub σ) g1wOne.2))
    (hdet : LinearMap.det (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0) :
    G1wFrPos hM hsec oo m hσ h
        (fun j => MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) (w j)) ↔
      ¬ G1wFrPos hM hsec oo m contDiff_g1wSg0 g1wSg0_one
        (fun j => MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) (w j)) := by
  obtain ⟨c, hc, hmc, hR, hF, hE, hn⟩ := exists_flatChart_g1wZ0 hM m
  have hwm : ∀ j, PM.levelVal 1 (PM.tangentProj (w j)) = m := fun j =>
    levelVal_tangentProj_of_mem (hw j)
  have hwi' : LinearIndependent ℝ fun j => chartVec c.isChart (w j) :=
    linearIndependent_chartVec_of_chart hφ c.isChart hmφ hmc hwm hwi
  have hb₀ : Bijective (fderiv ℝ (g1wSub g1wSg0) g1wOne.2) := by
    rw [fderiv_g1wSub_g1wSg0]; exact bijective_id
  have hL := chartVec_image_sheet hM hc hmc hn hu hw hwi'
  have hNn : finrank ℝ (g1wPnN hM hc hmc) = n := (finrank_g1wPnN hM hc hmc).trans hn
  set p := g1wPn hM hc hmc with hp
  set L := (g1wAM PM).X.PObj.submanifoldTangent ((fun m : M => (g1wOne, m)) '' univ) (g1wOne, m)
    with hLdef
  set v : Fin n → (g1wAM PM).X.PObj.TangentSpace :=
    fun j => MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) (w j) with hv
  have hys := mem_smoothSet_g1wAM hM (g1wOne, m)
  have hLy : ∀ α ∈ L, (g1wAM PM).X.PObj.levelVal 1 ((g1wAM PM).X.PObj.tangentProj α) =
      (g1wOne, m) := fun α hα => hα.1
  have hvL : ∀ j, v j ∈ L := fun j => by
    have hT : L = MPolyfold.tangentMap (isScSmoothMap_g1wIn PM) ''
        PM.submanifoldTangent univ m :=
      submanifoldTangent_image_prodMk (isScSmoothMap_g1wIn PM) hu (mem_univ m)
    rw [hT]
    exact mem_image_of_mem _ (hw j)
  have hvec : ∀ j, (chartVec p.c.isChart (v j) : (Fin 4 → ℝ) × c.φ.model.E 0) =
      (0, chartVec c.isChart (w j)) := fun j =>
    chartVec_g1wChM_in (by rw [hwm j]; exact hmc)
  have hmem : ∀ j, chartVec p.c.isChart (v j) ∈ g1wPnN hM hc hmc := fun j =>
    (mem_g1wPnN hM hc hmc).2 (congrArg Prod.fst (hvec j))
  have hli : LinearIndependent ℝ fun j =>
      (⟨chartVec p.c.isChart (v j), hmem j⟩ : g1wPnN hM hc hmc) := by
    refine LinearIndependent.of_comp ((LinearMap.snd ℝ (Fin 4 → ℝ) (c.φ.model.E 0)).comp
      (g1wPnN hM hc hmc).subtype) ?_
    convert hwi' using 1
    funext j
    exact congrArg Prod.snd (hvec j)
  have hNf : FiniteDimensional ℝ (g1wPnN hM hc hmc) :=
    inferInstanceAs (FiniteDimensional ℝ
      (LinearMap.range (LinearMap.inr ℝ (Fin 4 → ℝ) (c.φ.model.E 0))))
  -- the two operators differ by an endomorphism of negative determinant
  let κ := g1wPnK hM hc hmc hR
  let Γ : ↥p.K →ₗ[ℝ] ↥p.K := (κ.symm : (Fin 4 → ℝ) →ₗ[ℝ] ↥p.K) ∘ₗ
    (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ (κ : ↥p.K →ₗ[ℝ] (Fin 4 → ℝ))
  have hΓdet : LinearMap.det Γ < 0 := by
    have e := LinearMap.det_conj
      (fderiv ℝ (g1wSub σ) g1wOne.2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) κ.symm
    rw [LinearEquiv.symm_symm] at e
    exact e.trans_lt hdet
  have hΓ : ∀ u, g1wPnOp hM hc hmc hf hσ h u =
      Γ (g1wPnOp hM hc hmc hf contDiff_g1wSg0 g1wSg0_one u) := fun u => by
    refine κ.injective ?_
    have e0 := g1wPnK_op hM hc hmc hR hf contDiff_g1wSg0 g1wSg0_one u
    rw [fderiv_g1wSub_g1wSg0] at e0
    have e1 := g1wPnK_op hM hc hmc hR hf hσ h u
    refine e1.trans ((κ.apply_symm_apply _).trans ?_).symm
    exact congrArg (fderiv ℝ (g1wSub σ) g1wOne.2) e0
  have : FiniteDimensional ℝ ↥p.K := Module.Finite.equiv κ.symm
  have : FiniteDimensional ℝ (p.c.φ.model.E 0) :=
    inferInstanceAs (FiniteDimensional ℝ ((Fin 4 → ℝ) × c.φ.model.E 0))
  have : FiniteDimensional ℝ ↥p.T := inferInstance
  exact kerPos_iff_not_of_det hf hys (oo _ hys) hsec (isScPlusSectionOn_g1wBrM contDiff_g1wSg0)
    (isScPlusSectionOn_g1wBrM hσ) (g1wFM_one_eq g1wSg0_one m) (g1wFM_one_eq h m) hLy v hvL _
    (isChart_g1wChM g1wOne hc isOpen_univ) (mem_g1wChM_one hmc) hL
    (surjective_g1wPnOp hM hc hmc hR hf contDiff_g1wSg0 g1wSg0_one hb₀)
    (surjective_g1wPnOp hM hc hmc hR hf hσ h hb)
    (map_ker_g1wPnOp hM hc hmc hR hf contDiff_g1wSg0 g1wSg0_one hb₀)
    (map_ker_g1wPnOp hM hc hmc hR hf hσ h hb) hNf hNn hmem hli Γ hΓ hΓdet

/-! ### The integral over `T²` for every orientation of the section -/

section Torus

open scoped Manifold

open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

local notation "Λ₁" => stdLattice 1

/-- The vectors `g1wTVec m v` are tangent to `T²`. -/
theorem g1wTVec_mem (m : G1wT2) (v : StdE 1) :
    g1wTVec Λ₁ m v ∈ g1wPT2.submanifoldTangent univ m := by
  have h : v ∈ (g1wTP Λ₁).chartTangent (isChart_g1wTCh Λ₁ m) univ m := by
    rw [chartTangent_g1wTP Λ₁ isOpen_univ (mem_univ m) (mem_g1wTCh Λ₁ m)]
    exact mem_univ v
  obtain ⟨α, hα, hv⟩ := h
  have e : α = g1wTVec Λ₁ m v := chartVec_injOn (isChart_g1wTCh Λ₁ m) (mem_g1wTCh Λ₁ m)
    (levelVal_tangentProj_of_mem hα) (levelVal_g1wTVec Λ₁ m v)
    (hv.trans (chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ m) v).symm)
  rw [← e]
  exact hα

/-- **The frame `(b₁, b₂)` of the sheet `{(1, z = 1, w = 0)} × T²` at `m` is positive for the
orientation of `ker (f - (σ₀, 0))'` induced by `o`**, `σ₀(z) = 1 - z`; the operator is
`(v, e) ↦ (v, 0)`.  This is a condition on `o` at the point `(1, 1, 0, m)`. -/
def G1wFrPosIdRep (o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2))
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (m : G1wT2) : Prop :=
  ∃ (hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2))
    (hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough)
    (oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy),
    HEq oo o.o ∧ G1wFrPos isLocallyRn_g1wPT2 hsec oo m contDiff_g1wSg0 g1wSg0_one
      (fun j => MPolyfold.tangentMap (isScSmoothMap_g1wIn g1wPT2) (g1wTVec Λ₁ m (b j)))

open Classical in
/-- **`W = -2/24` if the frame is positive at the identity, `W = 2/24` otherwise.** -/
theorem frWt_g1wOne_id {hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2)}
    {hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy}
    {T : (g1wAM g1wPT2).Obj → (g1wAM g1wPT2).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (g1wLamW g1wPT2) hf hsec oo 2 T)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e : StdE 1) :
    G1WLat.frWt (P := (g1wXM g1wPT2).PObj) (T (g1wObjT e)) (g1wFrT b e) =
      if G1wFrPos isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e) contDiff_g1wSg0 g1wSg0_one
        (g1wFrT b e) then -(2 / 24) else 2 / 24 := by
  have hli : LinearIndependent ℝ fun j =>
      chartVec (isChart_g1wTCh Λ₁ (torusPi Λ₁ e)) (g1wTVec Λ₁ (torusPi Λ₁ e) (b j)) := by
    have h : (fun j => chartVec (isChart_g1wTCh Λ₁ (torusPi Λ₁ e))
        (g1wTVec Λ₁ (torusPi Λ₁ e) (b j))) = fun j => (b j : StdE 1) :=
      funext fun j => chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ _) (b j)
    rw [h]
    exact b.orthonormal.linearIndependent
  have key := frWt_g1wOne hT e (g1wFrT b e)
    (¬ G1wFrPos isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e) contDiff_g1wSg0 g1wSg0_one (g1wFrT b e))
    fun σ hσ h hb hdet => g1wFrPos_iff_not isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e)
      (isSmoothSubmanifold_g1wTP Λ₁ isOpen_univ) (fun j => g1wTVec_mem _ (b j))
      (isChart_g1wTCh Λ₁ _) (mem_g1wTCh Λ₁ _) hli hσ h hb hdet
  rw [key]
  by_cases h1 : G1wFrPos isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e) contDiff_g1wSg0 g1wSg0_one
      (g1wFrT b e)
  · rw [if_neg (not_not_intro h1), if_pos h1]
  · rw [if_pos h1, if_neg h1]

open Classical in
/-- **`∫_Q pr^*α = ± (1/2) (2/24) ∫_{T²} α` for a perturbed solution set of `g1wT`** (Definition
9.5.6): the sign is `-` iff the frame `b` of the sheet at `m₀` is positive for the orientation
induced by `o` at the identity (`G1wFrPosIdRep`); `m₀ ∈ T²` is any point. -/
theorem integral_g1wT_eq {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (ht : Q.t = g1wT g1wPT2) (hcan : IsCanonicalSolutionSet o Q)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (m₀ : G1wT2)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    Q.integral (g1wPrForm α hα) =
        (if G1wFrPosIdRep o b m₀ then -1 else 1) * ((2 : ℝ)⁻¹ * (2 / 24) * g1wTInt Λ₁ b α) ∧
      Q.integralEff (g1wPrForm α hα) = Q.integral (g1wPrForm α hα) := by
  have H1 := torus_pi_surjective Λ₁ m₀
  obtain ⟨e, rfl⟩ := H1
  have H2 := integral_g1wT ho ht hcan b
  obtain ⟨hf, hsec, oo, T, hoo, hT, hI⟩ := H2
  have H3 := hI e α hα
  obtain ⟨h1, h2⟩ := H3
  refine ⟨?_, h2⟩
  have hiff : G1wFrPosIdRep o b (torusPi Λ₁ e) ↔
      G1wFrPos isLocallyRn_g1wPT2 hsec oo (torusPi Λ₁ e) contDiff_g1wSg0 g1wSg0_one
        (g1wFrT b e) := by
    constructor
    · rintro ⟨hf', hsec', oo', hoo', h⟩
      have e' : oo' = oo := eq_of_heq (hoo'.trans hoo.symm)
      subst e'
      exact h
    · exact fun h => ⟨hf, hsec, oo, hoo, h⟩
  rw [h1, frWt_g1wOne_id hT b e, if_congr hiff rfl rfl]
  split_ifs <;> ring

variable {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ}
  {U : Set (g1wAM g1wPT2).X.OrbitSpace}

open Classical in
/-- **`∫_Q pr^*α = ± (1/24) ∫_{T²} α` for every pair `(n, U)` that controls compactness and every
admissible canonically oriented perturbation `Q`** (Theorem 16.6.6). -/
theorem g1w_integral_pr {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q)
    (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (m₀ : G1wT2)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    Q.integral (g1wPrForm α hα) =
        (if G1wFrPosIdRep o b m₀ then -1 else 1) * (1 / 24 * g1wTInt Λ₁ b α) ∧
      Q.integralEff (g1wPrForm α hα) = Q.integral (g1wPrForm α hα) := by
  have H4 := g1w_integral_eq_of_pair ho hcc hQ hcan
  obtain ⟨Q₁, ht, c₁, he⟩ := H4
  have H5 := he _ (d_g1wPrForm α hα)
  obtain ⟨h3, h4⟩ := H5
  have H6 := integral_g1wT_eq ho ht c₁ b m₀ α hα
  obtain ⟨h1, h2⟩ := H6
  refine ⟨h3.trans (h1.trans ?_), h4.trans (h2.trans h3.symm)⟩
  congr 2
  norm_num

/-- **`∫_Q (pr^*α + dη) = -(1/24) ∫_{T²} α`** if the frame `b` of the sheet is positive at the
identity at one point `m₀`. -/
theorem g1w_integral_pr_add_d_of_pos
    {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q)
    {b : OrthonormalBasis (Fin 2) ℝ (StdE 1)} {m₀ : G1wT2} (hpos : G1wFrPosIdRep o b m₀)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α)
    (η : ScForm (g1wBundle g1wPT2).polyfold 1) :
    Q.integral (g1wPrForm α hα + ScForm.d η) = -(1 / 24) * g1wTInt Λ₁ b α ∧
      Q.integralEff (g1wPrForm α hα + ScForm.d η) = -(1 / 24) * g1wTInt Λ₁ b α := by
  classical
  have H7 := g1w_integral_pr ho hcc hQ hcan b m₀ α hα
  obtain ⟨h1, h2⟩ := H7
  have H8 := g1w_integral_add_d ho Q (g1wPrForm α hα) η
  obtain ⟨h3, h4⟩ := H8
  have h5 : Q.integral (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α := by
    rw [h1, if_pos hpos]; ring
  exact ⟨h3.trans h5, h4.trans (h2.trans h5)⟩

/-- **`∫_Q (pr^*α + dη) = (1/24) ∫_{T²} α`** if the frame `b` of the sheet is not positive at the
identity at one point `m₀`. -/
theorem g1w_integral_pr_add_d_of_neg
    {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q)
    {b : OrthonormalBasis (Fin 2) ℝ (StdE 1)} {m₀ : G1wT2} (hneg : ¬ G1wFrPosIdRep o b m₀)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α)
    (η : ScForm (g1wBundle g1wPT2).polyfold 1) :
    Q.integral (g1wPrForm α hα + ScForm.d η) = 1 / 24 * g1wTInt Λ₁ b α ∧
      Q.integralEff (g1wPrForm α hα + ScForm.d η) = 1 / 24 * g1wTInt Λ₁ b α := by
  classical
  have H9 := g1w_integral_pr ho hcc hQ hcan b m₀ α hα
  obtain ⟨h1, h2⟩ := H9
  have H10 := g1w_integral_add_d ho Q (g1wPrForm α hα) η
  obtain ⟨h3, h4⟩ := H10
  have h5 : Q.integral (g1wPrForm α hα) = 1 / 24 * g1wTInt Λ₁ b α := by
    rw [h1, if_neg hneg, one_mul]
  exact ⟨h3.trans h5, h4.trans (h2.trans h5)⟩

/-- Admissible canonically oriented perturbed solution sets exist for every pair `(n, U)` that
controls compactness. -/
theorem g1w_exists_admissible_two {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ho : o.a = g1wRep isLocallyRn_g1wPT2)
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U) :
    ∃ Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1,
      Q.IsAdmissible n U ∧ IsCanonicalSolutionSet o Q := by
  have H : CanonicalGermInput o (1 + 1) := canonicalGermInput_g1wRep isLocallyRn_g1wPT2 ho
  have h1 := theorem_16_6_6_canonical_exists_all
    (admitsBumpFunctions_g1wBundle isLocallyRn_g1wPT2)
    (g1wBundle_boundary_eq_empty isLocallyRn_g1wPT2)
    (hasCompactSolutionSet_g1wFredholmSection isLocallyRn_g1wPT2) hcc.1 hcc.2.1 hcc
    (m := 1) (o := o) ⟨H.tame, H.index⟩
  obtain ⟨Q, a, i⟩ := h1
  exact ⟨Q, a, i.isCanonicalSolutionSet⟩

/-- **The condition `G1wFrPosIdRep` for the complex orientation**, `T²` oriented by the basis `b`:
the frame `b'` is positive at the identity iff `det_b(b'₁, b'₂) > 0`. -/
theorem g1wFrPosIdRep_g1wOrRep (b : Basis (Fin 2) ℝ (StdE 1))
    (b' : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (m : G1wT2) :
    G1wFrPosIdRep (g1wOrRep (g1wOrT2 b)) b' m ↔ 0 < b.det fun j => b' j := by
  have hd : LinearMap.det (fderiv ℝ (g1wSub g1wSg0) g1wOne.2 :
      (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 := by
    rw [fderiv_g1wSub_g1wSg0]
    exact LinearMap.det_id
  constructor
  · rintro ⟨hf, hsec, oo, hoo, h⟩
    have e : oo = g1wOrC (g1wOrT2 b) := eq_of_heq hoo
    subst e
    have h1 := (g1wFrPos_iff hsec (isG1wComplex_g1wOrC (g1wOrT2 b)) m contDiff_g1wSg0 g1wSg0_one
      (by rw [hd]; exact one_ne_zero) fun j => b' j).1 h
    rwa [hd, one_mul] at h1
  · intro h
    refine ⟨(g1wOrRep (g1wOrT2 b)).hF.2, (g1wOrRep (g1wOrT2 b)).hsec, g1wOrC (g1wOrT2 b), HEq.rfl,
      (g1wFrPos_iff _ (isG1wComplex_g1wOrC (g1wOrT2 b)) m contDiff_g1wSg0 g1wSg0_one
        (by rw [hd]; exact one_ne_zero) fun j => b' j).2 ?_⟩
    rwa [hd, one_mul]

end Torus

end GWMemoir
