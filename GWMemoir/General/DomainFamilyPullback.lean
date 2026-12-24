import GWMemoir.General.DomainFamilyHolomorphic
import GWMemoir.General.StructureCharts
import GWMemoir.General.VaryingStructures

/-!
# Families of complex structures pulled back by families of maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20 and 26–28: tools for the freezing of gluing parameters.

Let `θ_t : N → M` be local diffeomorphisms which are holomorphic from `(N, K_t)` to `(M, κ_t)`.  If the
structures `κ_t` depend continuously on `t` in the `C^∞`-topology, or smoothly on a parameter in a normed
space, then so do the structures `K_t`.

## Main results

* `Intertwines K κ θ y`: `κ ∘ Tθ = Tθ ∘ K` at the point `y`.
* `smoothFamilyAt_iff_chartAt`: smoothness of a family of fields is tested in the charts of the atlas.
* **`smoothJ_of_intertwines`**, **`continuousAt_of_intertwines`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Smoothness of a family of fields** is tested in the charts of the atlas. -/
theorem smoothFamilyAt_iff_chartAt {A : W → M → E2 →L[ℝ] E2} {w₀ : W} : SmoothFamilyAt A w₀ ↔
    ∀ x₀, ContDiffAt ℝ ∞ (fun p : W × E2 => readE (chartAt E2 x₀) (A p.1) p.2) (w₀, chartAt E2 x₀ x₀) := by
  refine forall_congr' fun x₀ => ?_
  have hx₀ := mem_chart_source E2 x₀
  have hc := smoothChart_chartAt x₀
  constructor
  · intro h
    rw [← contMDiffAt_iff_contDiffAt]
    have h3 : ContMDiffAt 𝓘(ℝ, W × E2) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun p : W × E2 => (p.1, (chartAt E2 x₀).symm p.2)) (w₀, chartAt E2 x₀ x₀) := by
      refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, chartAt E2 x₀ x₀)
        (hc.smooth_symm _ ((chartAt E2 x₀).map_source hx₀)) contDiff_snd.contMDiff.contMDiffAt
    have h4 := ContMDiffAt.comp (w₀, chartAt E2 x₀ x₀) (g := fun z : W × M =>
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A z.1) x₀ z.2)
      (by simpa only [(chartAt E2 x₀).left_inv hx₀] using h) h3
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (w₀, chartAt E2 x₀ x₀))).eventually
      ((chartAt E2 x₀).open_target.mem_nhds ((chartAt E2 x₀).map_source hx₀))] with p hp
    change _ = inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A p.1) x₀ ((chartAt E2 x₀).symm p.2)
    rw [inTC_eq_readE _ ((chartAt E2 x₀).map_target hp), (chartAt E2 x₀).right_inv hp]
  · intro h
    have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × E2) ∞
        (fun z : W × M => (z.1, chartAt E2 x₀ z.2)) (w₀, x₀) := by
      refine ContMDiffAt.prodMk_space contMDiffAt_fst ?_
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, x₀) (hc.smooth x₀ hx₀) contMDiffAt_snd
    have h4 := ContMDiffAt.comp (w₀, x₀) (g := fun p : W × E2 => readE (chartAt E2 x₀) (A p.1) p.2)
      h.contMDiffAt h3
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (w₀, x₀))).eventually
      ((chartAt E2 x₀).open_source.mem_nhds hx₀)] with z hz
    exact inTC_eq_readE _ hz

/-- **A holomorphic map** `θ : (N, K) → (M, κ)` at the point `y`. -/
def Intertwines (K : AlmostComplexStructure E2 N) (κ : AlmostComplexStructure E2 M) (θ : N → M) (y : N) :
    Prop := ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y T ∧
      ∀ v, T (K.J y v) = κ.J (θ y) (T v)

lemma Intertwines.congr {K : AlmostComplexStructure E2 N} {κ : AlmostComplexStructure E2 M} {θ θ' : N → M}
    {y : N} (h : Intertwines K κ θ y) (e : θ' =ᶠ[𝓝 y] θ) : Intertwines K κ θ' y := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1.congr_of_eventuallyEq e, fun v => by rw [e.eq_of_nhds]; exact h2 v⟩

/-- The equation in charts. -/
lemma Intertwines.read {K : AlmostComplexStructure E2 N} {κ : AlmostComplexStructure E2 M} {θ : N → M}
    {ψ : OpenPartialHomeomorph N E2} {φ : OpenPartialHomeomorph M E2} (hψ : SmoothChart ψ)
    (hφ : SmoothChart φ) {z : E2} (hz : z ∈ ψ.target) (hz' : θ (ψ.symm z) ∈ φ.source)
    (h : Intertwines K κ θ (ψ.symm z)) :
    (fderiv ℝ (fun z => φ (θ (ψ.symm z))) z).comp (readE ψ K.J z) =
      (readE φ κ.J (φ (θ (ψ.symm z)))).comp (fderiv ℝ (fun z => φ (θ (ψ.symm z))) z) := by
  obtain ⟨T, h1, h2⟩ := h
  have hy := ψ.map_target hz
  have h3 := hψ.hasMFDerivAt_symm hy
  rw [ψ.right_inv hz] at h3
  have h4 : HasFDerivAt (fun z => φ (θ (ψ.symm z)))
      ((dc φ (θ (ψ.symm z))).comp (T.comp (dci ψ (ψ.symm z)))) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hφ.hasMFDerivAt hz').comp z (h1.comp z h3))
  rw [h4.fderiv]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  rw [readE_apply hz', hφ.dci_dc hz', ← h2, readE]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hψ.dci_dc hy]

/-- The structure `K` is determined by `κ` and `θ`. -/
lemma eq_inverse_comp {T A B : E2 →L[ℝ] E2} (hT : T.IsInvertible) (h : T.comp A = B.comp T) :
    A = T.inverse.comp (B.comp T) := by
  obtain ⟨e, rfl⟩ := hT
  rw [← h, ContinuousLinearMap.inverse_equiv]
  ext1 v
  simp

section Smooth

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The reading of a family of maps is smooth. -/
lemma contDiffAt_read_pullback {θ : P × N → M} {p₀ : P} {y₀ : N}
    (h : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (p₀, y₀)) :
    ContDiffAt ℝ ∞ (fun q : P × E2 => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)))
      (p₀, chartAt E2 y₀ y₀) := by
  have hy₀ := mem_chart_source E2 y₀
  rw [← contMDiffAt_iff_contDiffAt]
  have h3 : ContMDiffAt 𝓘(ℝ, P × E2) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
      (fun p : P × E2 => (p.1, (chartAt E2 y₀).symm p.2)) (p₀, chartAt E2 y₀ y₀) := by
    refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (p₀, chartAt E2 y₀ y₀)
      ((smoothChart_chartAt y₀).smooth_symm _ ((chartAt E2 y₀).map_source hy₀)) contDiff_snd.contMDiff.contMDiffAt
  have e : θ (p₀, (chartAt E2 y₀).symm (chartAt E2 y₀ y₀)) = θ (p₀, y₀) := by
    rw [(chartAt E2 y₀).left_inv hy₀]
  have h4 : ContMDiffAt 𝓘(ℝ, P × E2) 𝓘(ℝ, E2) ∞ (fun q : P × E2 => θ (q.1, (chartAt E2 y₀).symm q.2))
      (p₀, chartAt E2 y₀ y₀) :=
    ContMDiffAt.comp (p₀, chartAt E2 y₀ y₀) (g := θ) (by simpa only [(chartAt E2 y₀).left_inv hy₀] using h) h3
  exact ContMDiffAt.comp (p₀, chartAt E2 y₀ y₀) (g := chartAt E2 (θ (p₀, y₀)))
    (by change ContMDiffAt _ _ _ _ (θ (p₀, (chartAt E2 y₀).symm (chartAt E2 y₀ y₀)))
        rw [e]; exact (smoothChart_chartAt _).smooth _ (mem_chart_source E2 _)) h4

lemma tendsto_symm_family (p₀ : P) (y₀ : N) :
    Tendsto (fun q : P × E2 => (q.1, (chartAt E2 y₀).symm q.2)) (𝓝 (p₀, chartAt E2 y₀ y₀)) (𝓝 (p₀, y₀)) := by
  have h1 := (chartAt E2 y₀).continuousAt_symm ((chartAt E2 y₀).map_source (mem_chart_source E2 y₀))
  have h2 : ContinuousAt (fun q : P × E2 => (q.1, (chartAt E2 y₀).symm q.2)) (p₀, chartAt E2 y₀ y₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := (chartAt E2 y₀).symm) (f := Prod.snd)
      (x := (p₀, chartAt E2 y₀ y₀)) h1 continuousAt_snd)
  simpa only [ContinuousAt, (chartAt E2 y₀).left_inv (mem_chart_source E2 y₀)] using h2

/-- The derivative of the reading at the centre is invertible. -/
lemma isInvertible_read {θ : N → M} {y₀ : N} {T : E2 →L[ℝ] E2}
    (h : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y₀ T) (hT : Injective T) :
    (fderiv ℝ (fun z => chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z))) (chartAt E2 y₀ y₀)).IsInvertible := by
  have hy₀ := mem_chart_source E2 y₀
  have hs := smoothChart_chartAt y₀
  have hs' := smoothChart_chartAt (θ y₀)
  have hθ := mem_chart_source E2 (θ y₀)
  have e := (chartAt E2 y₀).left_inv hy₀
  have h4 : HasFDerivAt (fun z => chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z)))
      ((dc (chartAt E2 (θ y₀)) (θ y₀)).comp (T.comp (dci (chartAt E2 y₀) y₀))) (chartAt E2 y₀ y₀) := by
    refine hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (chartAt E2 y₀ y₀) (g := chartAt E2 (θ y₀))
      (f := fun z => θ ((chartAt E2 y₀).symm z)) (by beta_reduce; rw [e]; exact hs'.hasMFDerivAt hθ) ?_)
    · exact HasMFDerivAt.comp (chartAt E2 y₀ y₀) (g := θ) (f := (chartAt E2 y₀).symm) (by rw [e]; exact h)
        (hs.hasMFDerivAt_symm hy₀)
  rw [h4.fderiv]
  have hinj : Injective ((dc (chartAt E2 (θ y₀)) (θ y₀)).comp (T.comp (dci (chartAt E2 y₀) y₀))) := by
    intro v w hvw
    simp only [ContinuousLinearMap.comp_apply] at hvw
    have h5 := congrArg (dci (chartAt E2 (θ y₀)) (θ y₀)) hvw
    rw [hs'.dci_dc hθ, hs'.dci_dc hθ] at h5
    have h6 := congrArg (dc (chartAt E2 y₀) y₀) (hT h5)
    rwa [hs.dc_dci hy₀, hs.dc_dci hy₀] at h6
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext1 v; rfl⟩

/-- The formula for the reading of the structure upstairs. -/
lemma eventually_readE_eq {θ : P × N → M} {p₀ : P} {y₀ : N} {T : E2 →L[ℝ] E2}
    (hθ : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (p₀, y₀))
    (hT : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => θ (p₀, y)) y₀ T) (hT' : Injective T) :
    ∀ᶠ q in 𝓝 (p₀, chartAt E2 y₀ y₀), ∀ (K : AlmostComplexStructure E2 N) (κ : AlmostComplexStructure E2 M),
      Intertwines K κ (fun y => θ (q.1, y)) ((chartAt E2 y₀).symm q.2) →
      readE (chartAt E2 y₀) K.J q.2 =
        (fderiv ℝ (fun z => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2).inverse.comp
          ((readE (chartAt E2 (θ (p₀, y₀))) κ.J (chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)))).comp
            (fderiv ℝ (fun z => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2)) := by
  have hy₀ := mem_chart_source E2 y₀
  have hr := contDiffAt_read_pullback hθ
  have hd : ContinuousAt (fun q : P × E2 =>
      fderiv ℝ (fun z => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2)
      (p₀, chartAt E2 y₀ y₀) :=
    (ContDiffAt.fderiv (m := 0) (n := ∞) (f := fun (q : P × E2) (z : E2) =>
      chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) (g := Prod.snd)
      (ContDiffAt.comp (((p₀, chartAt E2 y₀ y₀), chartAt E2 y₀ y₀) : (P × E2) × E2)
        (g := fun q : P × E2 => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)))
        (f := fun r : (P × E2) × E2 => (r.1.1, r.2)) hr (by fun_prop)) contDiffAt_snd (by simp)).continuousAt
  have hinv := isInvertible_read (θ := fun y => θ (p₀, y)) hT hT'
  have hi : ∀ᶠ q in 𝓝 (p₀, chartAt E2 y₀ y₀),
      (fderiv ℝ (fun z => chartAt E2 (θ (p₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2).IsInvertible :=
    hd.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  filter_upwards [hi, (continuousAt_snd (p := (p₀, chartAt E2 y₀ y₀))).eventually
    ((chartAt E2 y₀).open_target.mem_nhds ((chartAt E2 y₀).map_source hy₀)),
    (tendsto_symm_family p₀ y₀).eventually (hθ.continuousAt.eventually
      ((chartAt E2 (θ (p₀, y₀))).open_source.mem_nhds (mem_chart_source E2 _)))] with q h1 h2 h3 K κ h4
  exact eq_inverse_comp h1 (h4.read (smoothChart_chartAt y₀) (smoothChart_chartAt _) h2 h3)

/-- **Smooth families of structures.** -/
theorem smoothJ_of_intertwines {K : W → AlmostComplexStructure E2 N} {κ : W → AlmostComplexStructure E2 M}
    {w₀ : W} (hκ : SmoothJ κ w₀)
    (h : ∀ y₀, ∃ θ : W × N → M, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w₀, y₀) ∧
      (∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => θ (w₀, y)) y₀ T ∧ Injective T) ∧
      ∀ᶠ z in 𝓝 (w₀, y₀), Intertwines (K z.1) (κ z.1) (fun y => θ (z.1, y)) z.2) : SmoothJ K w₀ := by
  refine smoothFamilyAt_iff_chartAt.2 fun y₀ => ?_
  obtain ⟨θ, hθ, ⟨T, hT, hT'⟩, he⟩ := h y₀
  have hy₀ := mem_chart_source E2 y₀
  have hr := contDiffAt_read_pullback hθ
  have hd : ContDiffAt ℝ ∞ (fun q : W × E2 =>
      fderiv ℝ (fun z => chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2)
      (w₀, chartAt E2 y₀ y₀) :=
    ContDiffAt.fderiv (m := ∞) (n := ∞) (f := fun (q : W × E2) (z : E2) =>
      chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) (g := Prod.snd)
      (ContDiffAt.comp (((w₀, chartAt E2 y₀ y₀), chartAt E2 y₀ y₀) : (W × E2) × E2)
        (g := fun q : W × E2 => chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)))
        (f := fun r : (W × E2) × E2 => (r.1.1, r.2)) hr (by fun_prop)) contDiffAt_snd (by simp)
  have hinv := isInvertible_read (θ := fun y => θ (w₀, y)) hT hT'
  have h1 : ContDiffAt ℝ ∞ (fun q : W × E2 => (fderiv ℝ (fun z =>
      chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm z))) q.2).inverse) (w₀, chartAt E2 y₀ y₀) := by
    obtain ⟨e, he⟩ := hinv
    have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e : E2 →L[ℝ] E2) := contDiffAt_map_inverse e
    exact ContDiffAt.comp (w₀, chartAt E2 y₀ y₀) (g := ContinuousLinearMap.inverse) (by rw [← he]; exact h2) hd
  have hκ' := smoothFamilyAt_iff_chartAt.1 hκ (θ (w₀, y₀))
  have h3 : ContDiffAt ℝ ∞ (fun q : W × E2 => readE (chartAt E2 (θ (w₀, y₀))) (κ q.1).J
      (chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)))) (w₀, chartAt E2 y₀ y₀) :=
    ContDiffAt.comp (w₀, chartAt E2 y₀ y₀)
      (g := fun p : W × E2 => readE (chartAt E2 (θ (w₀, y₀))) (κ p.1).J p.2)
      (f := fun q : W × E2 => (q.1, chartAt E2 (θ (w₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2))))
      (by simpa only [(chartAt E2 y₀).left_inv hy₀] using hκ') (contDiffAt_fst.prodMk hr)
  refine (h1.clm_comp (h3.clm_comp hd)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_readE_eq hθ hT hT', (tendsto_symm_family w₀ y₀).eventually he] with q h4 h5
  exact h4 _ _ h5

/-- **Continuous families of structures**, in the `C^∞`-topology.  The maps `θ` depend on the parameter
through a continuous function with values in a normed space. -/
theorem continuousAt_of_intertwines [T2Space M] [T2Space N] {T : Type} [TopologicalSpace T]
    {K : T → AlmostComplexStructure E2 N} {κ : T → AlmostComplexStructure E2 M}
    {t₀ : T} (hκ : ContinuousAt κ t₀) {a : T → P} (ha : ContinuousAt a t₀)
    (h : ∀ y₀, ∃ θ : P × N → M, (∀ᶠ z in 𝓝 (a t₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ z) ∧
      (∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => θ (a t₀, y)) y₀ T ∧ Injective T) ∧
      ∀ᶠ z in 𝓝 (t₀, y₀), Intertwines (K z.1) (κ z.1) (fun y => θ (a z.1, y)) z.2) : ContinuousAt K t₀ := by
  refine tendsto_acs_of_pointJetConv fun y₀ => ?_
  obtain ⟨θ, hθ, ⟨T', hT, hT'⟩, he⟩ := h y₀
  have hy₀ := mem_chart_source E2 y₀
  set H : P × E2 → E2 := fun q => chartAt E2 (θ (a t₀, y₀)) (θ (q.1, (chartAt E2 y₀).symm q.2)) with hH
  have hθ₀ := hθ.self_of_nhds
  -- the readings converge
  have hHs : ∀ᶠ q in 𝓝 (a t₀, chartAt E2 y₀ y₀), ContDiffAt ℝ ∞ H q := by
    filter_upwards [(tendsto_symm_family (a t₀) y₀).eventually hθ,
      (tendsto_symm_family (a t₀) y₀).eventually (hθ₀.continuousAt.eventually
        ((chartAt E2 (θ (a t₀, y₀))).open_source.mem_nhds (mem_chart_source E2 _))),
      (continuousAt_snd (p := (a t₀, chartAt E2 y₀ y₀))).eventually
        ((chartAt E2 y₀).open_target.mem_nhds ((chartAt E2 y₀).map_source hy₀))] with q h1 h2 h3
    rw [← contMDiffAt_iff_contDiffAt]
    have h5 : ContMDiffAt 𝓘(ℝ, P × E2) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
        (fun p : P × E2 => (p.1, (chartAt E2 y₀).symm p.2)) q := by
      refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q
        ((smoothChart_chartAt y₀).smooth_symm _ h3) contDiff_snd.contMDiff.contMDiffAt
    exact ContMDiffAt.comp q (g := chartAt E2 (θ (a t₀, y₀)))
      (f := fun q : P × E2 => θ (q.1, (chartAt E2 y₀).symm q.2)) ((smoothChart_chartAt _).smooth _ h2)
      (ContMDiffAt.comp q (g := θ) h1 h5)
  have hid : PointJetConv ⊤ (𝓝 t₀) (fun (_ : T) (z : E2) => z) (fun z => z) (chartAt E2 y₀ y₀) :=
    PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id)
  have j1 : PointJetConv ⊤ (𝓝 t₀) (fun t (z : E2) => H (a t, z)) (fun z => H (a t₀, z)) (chartAt E2 y₀ y₀) :=
    PointJetConv.smooth_comp (g := fun z : E2 => (a t₀, z)) hHs ((PointJetConv.of_const ha).prodMk hid)
  have j2 := j1.fderiv_top
  have hinv : (fderiv ℝ (fun z => H (a t₀, z)) (chartAt E2 y₀ y₀)).IsInvertible :=
    isInvertible_read (θ := fun y => θ (a t₀, y)) hT hT'
  have j3 : PointJetConv ⊤ (𝓝 t₀) (fun t z => (fderiv ℝ (fun z => H (a t, z)) z).inverse)
      (fun z => (fderiv ℝ (fun z => H (a t₀, z)) z).inverse) (chartAt E2 y₀ y₀) := by
    refine PointJetConv.smooth_comp (g := fun z => fderiv ℝ (fun z => H (a t₀, z)) z) ?_ j2
    filter_upwards [ContinuousLinearEquiv.isOpen.mem_nhds hinv] with S hS
    obtain ⟨e, rfl⟩ := hS
    exact contDiffAt_map_inverse e
  have e0 : H (a t₀, chartAt E2 y₀ y₀) = chartAt E2 (θ (a t₀, y₀)) (θ (a t₀, y₀)) := by
    rw [hH]; simp only [(chartAt E2 y₀).left_inv hy₀]
  have j4 : PointJetConv ⊤ (𝓝 t₀) (fun t => readE (chartAt E2 (θ (a t₀, y₀))) (κ t).J)
      (readE (chartAt E2 (θ (a t₀, y₀))) (κ t₀).J) (H (a t₀, chartAt E2 y₀ y₀)) := by
    rw [e0]
    exact smoothConv_iff_pointJetConv.1 (smoothConv_readE hκ (smoothChart_chartAt _) (mem_chart_target E2 _))
  have j5 := j3.clm_comp ((PointJetConv.comp (g := fun z => H (a t₀, z)) j4 j1).clm_comp j2)
  have ht : Tendsto (fun q : T × E2 => (a q.1, q.2)) (𝓝 t₀ ×ˢ 𝓝 (chartAt E2 y₀ y₀))
      (𝓝 (a t₀, chartAt E2 y₀ y₀)) := by
    rw [nhds_prod_eq]; exact ha.tendsto.prodMap tendsto_id
  have ht' : Tendsto (fun q : T × E2 => (q.1, (chartAt E2 y₀).symm q.2)) (𝓝 t₀ ×ˢ 𝓝 (chartAt E2 y₀ y₀))
      (𝓝 (t₀, y₀)) := by
    have h1 := (chartAt E2 y₀).continuousAt_symm ((chartAt E2 y₀).map_source hy₀)
    rw [ContinuousAt, (chartAt E2 y₀).left_inv hy₀] at h1
    rw [nhds_prod_eq]; exact tendsto_id.prodMap h1
  have hform := eventually_readE_eq hθ₀ hT hT'
  have hk : ∀ᶠ q in 𝓝 t₀ ×ˢ 𝓝 (chartAt E2 y₀ y₀), readE (chartAt E2 y₀) (K q.1).J q.2 =
      (fderiv ℝ (fun z => H (a q.1, z)) q.2).inverse.comp
        ((readE (chartAt E2 (θ (a t₀, y₀))) (κ q.1).J (H (a q.1, q.2))).comp
          (fderiv ℝ (fun z => H (a q.1, z)) q.2)) := by
    filter_upwards [ht.eventually hform, ht'.eventually he] with q h1 h2
    exact h1 _ _ h2
  refine j5.congr hk ?_
  have h6 : Tendsto (fun z : E2 => (t₀, z)) (𝓝 (chartAt E2 y₀ y₀)) (𝓝 (t₀, chartAt E2 y₀ y₀)) :=
    (Continuous.prodMk_right t₀).continuousAt
  rw [nhds_prod_eq] at h6
  exact h6.eventually hk

end Smooth

end GWMemoir.General
