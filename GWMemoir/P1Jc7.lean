import GWMemoir.P1Jc6
import GWMemoir.P1Frm7

/-!
# The value of the invariant for an almost complex structure `J` on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = S²`, `ω = omS2`, an almost complex structure `J` tamed by `ω`, genus `0`, three marked points
and the class `[ℙ¹]`.  The polyfold, the section `∂̄_J` and the evaluation are those of
`GWMemoir.P1Jc6`, for a biholomorphic map `ψ : (S², jStd) → (S², J)`.

* **`p1jc_pullback_toScForm`**: `g^*(toScForm τ) = toScForm (g^*τ)` for smooth maps `g` between
  manifolds;
* `p1jcPb g α = g^*α` on `S²`; `p1jc_pb_smooth`; **`p1jc_pb_int`**, **`P1jcUnif.pos`**,
  **`P1jcUnif.int_pb`**: `∫_{S²} ψ^*α = ∫_{S²} α` for every `2`-form `α`, since `ψ` preserves the
  orientation (`J` is tamed by `ω`);
* **`p1jc_tau_pullback`**: `(ψ³)^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃) = pr₁^*ψ^*α₁ ∧ pr₂^*ψ^*α₂ ∧ pr₃^*ψ^*α₃`;
* `P1jcInv s o ev`: the invariant of an oriented Fredholm section `(s, o)` of index `6` and a map
  `ev : Z → (S²)³` is `(α₁, α₂, α₃) ↦ ∏ᵢ ∫_{S²} αᵢ`, for every control pair and every admissible
  perturbation;
* `P1fbModel.orientJ`, `P1fbModel.AdmissibleJ`: the natural orientation of `∂̄_J` and the admissible
  perturbations of `∂̄_J`;
* **`P1fbModel.jc_value`**: the value `∏ᵢ ∫_{S²} αᵢ` of the invariant for `J` on every model with the
  natural orientation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. The pull-back of a form by a smooth map, on the polyfolds -/

section Pull

open MPolyfold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {X' : Type 1} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M') {k : ℕ}

/-- `g^*` of the family of forms of `τ` is the family of forms of `σ = g^*τ`. -/
theorem p1jc_formPullback {g : X → X'} (hg : ContMDiff I I' ∞ (h' ∘ g ∘ h.symm))
    (D : M → F →L[ℝ] F')
    (hD : ∀ w, HasFDerivAt (extChartAt I' (h' (g (h.symm w))) ∘ (h' ∘ g ∘ h.symm) ∘
      (extChartAt I w).symm) (D w) (extChartAt I w w))
    (τ : ManifoldForm I' M' k) (σ : ManifoldForm I M k)
    (e : ∀ w (v : Fin k → F), σ w v =
      τ (h' (g (h.symm w))) fun i => D w (v i)) :
    MPolyfold.formPullback (p1ev_isScSmoothMap_of_contMDiff h h' hg) (formFamily h' τ) =
      formFamily h σ := by
  funext x
  refine AlternatingMap.ext fun α => ?_
  rw [MPolyfold.formPullback_apply, formFamily_apply, formFamily_apply]
  set y := (manifoldMPolyfold I M h).levelVal 1 x with hy
  have hw : h.symm (h y) = y := h.symm_apply_apply y
  refine Eq.trans ?_ (e (h y) _).symm
  have key : ∀ z : X, z = y → (show F' [⋀^Fin k]→L[ℝ] ℝ from τ (h' (g y)))
      (fun i => (tangentChartMap (isChart_baseChart h'
        (liftLevelOneMap (p1ev_isScSmoothMap_of_contMDiff h h' hg) x))
        (tangentFiberMap (p1ev_isScSmoothMap_of_contMDiff h h' hg) x (α i)).1).2) =
      (show F' [⋀^Fin k]→L[ℝ] ℝ from τ (h' (g z))) fun i => D (h y)
        ((tangentChartMap (isChart_baseChart h x) (α i).1).2) := by
    rintro _ rfl
    refine congrArg _ (funext fun i => ?_)
    rw [coe_tangentFiberMap_apply]
    refine t4zl_tangentChartMap_of_hasFDerivAt (p1ev_isScSmoothMap_of_contMDiff h h' hg)
      (isChart_baseChart h x) ((chartAt H (h y)).isOpen_extend_target (I := I))
      (isRelOpen_manifoldChart (I := I) h _)
      (isChart_baseChart h' (liftLevelOneMap (p1ev_isScSmoothMap_of_contMDiff h h' hg) x))
      (α := (α i).1) (y := y) ?_ (mem_baseChart_source h x)
      (mem_baseChart_source h' (liftLevelOneMap (p1ev_isScSmoothMap_of_contMDiff h h' hg) x)) ?_
    · exact congrArg _ (α i).2
    · have h1 := hD (h y)
      rw [hw] at h1
      exact h1
  exact key _ hw

variable (I M I' M') in
/-- **`g^*(toScForm τ) = toScForm (g^*τ)`** for a smooth map `g` between manifolds. -/
theorem p1jc_pullback_toScForm {g : X → X'} (hg : ContMDiff I I' ∞ (h' ∘ g ∘ h.symm))
    (D : M → F →L[ℝ] F')
    (hD : ∀ w, HasFDerivAt (extChartAt I' (h' (g (h.symm w))) ∘ (h' ∘ g ∘ h.symm) ∘
      (extChartAt I w).symm) (D w) (extChartAt I w w))
    (τ : ManifoldForm I' M' k) (hτ : ManifoldForm.ContMDiffForm I' ∞ τ)
    (σ : ManifoldForm I M k) (hσ : ManifoldForm.ContMDiffForm I ∞ σ)
    (e : ∀ w (v : Fin k → F), σ w v =
      τ (h' (g (h.symm w))) fun i => D w (v i)) :
    ScMap.pullback (p1jcScMap h h' hg) k (toScForm I' M' h' τ hτ) = toScForm I M h σ hσ := by
  have h1 := toStructure_pullback_toTrivialScMap (manifoldStructure I M h)
    (manifoldMPolyfold I' M' h') (f := g) (p1ev_isScSmoothMap_of_contMDiff h h' hg)
    (fun _ => rfl) (F := g) (fun _ => rfl) rfl k
    ((manifoldStructure I' M' h').X.epFormsInftyOf k 0
      ⟨formFamily h' τ, formFamily_mem_epForms h' hτ⟩)
  have h2 := h1.trans (EP.epFormsInftyPullback_of _ _ _ _)
  have h3 := ScForm.mk_toStructure (manifoldStructure I M h) rfl
    (ScMap.pullback (p1jcScMap h h' hg) k (toScForm I' M' h' τ hτ))
  refine h3.symm.trans ?_
  unfold toScForm
  refine congrArg (ScForm.mk (manifoldStructure I M h) rfl) (h2.trans ?_)
  refine congrArg ((manifoldStructure I M h).X.epFormsInftyOf k 0) (Subtype.ext ?_)
  exact p1jc_formPullback h h' hg D hD τ σ e

end Pull

/-! ## 2. The pull-back of forms on `S²` by a diffeomorphism -/

section Sphere

/-- The derivative of a smooth map `S² → S²` in the charts at `q` and `g(q)`. -/
lemma p1jc_D_hasFDerivAt {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) :
    HasFDerivAt (extChartAt 𝓘(ℝ, E2) (g q) ∘ g ∘ (extChartAt 𝓘(ℝ, E2) q).symm) (p1jcD g q)
      (extChartAt 𝓘(ℝ, E2) q q) := by
  have h := ((hg q).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [← hasFDerivWithinAt_univ]
  have e : range 𝓘(ℝ, E2) = univ := by simp
  rw [e] at h
  exact h

/-- **The pull-back `(g^*α)_q(v₁, …) = α_{g(q)}(dg v₁, …)`** of a form on `S²`. -/
def p1jcPb (g : S2 → S2) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k) : ManifoldForm 𝓘(ℝ, E2) S2 k :=
  fun q => ((α (g q) : E2 [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap (p1jcD g q) :
    E2 [⋀^Fin k]→L[ℝ] ℝ)

lemma p1jcPb_apply (g : S2 → S2) {k : ℕ} (α : ManifoldForm 𝓘(ℝ, E2) S2 k) (q : S2)
    (v : Fin k → E2) : p1jcPb g α q v = α (g q) fun i => p1jcD g q (v i) := rfl

lemma p1jc_pb_co (g : S2 → S2) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (q : S2) :
    p1fmCo (p1jcPb g α) q = (p1jcD g q).det * p1fmCo α (g q) :=
  alternatingMap_comp_eq_det_mul p1Basis2 (α (g q)) (p1jcD g q) _

/-- The derivative of the inverse of a chart of the maximal atlas. -/
lemma p1jc_symm_hasFDerivAt {e : OpenPartialHomeomorph S2 E2}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) {q : S2} (hq : q ∈ e.source) :
    HasFDerivAt (extChartAt 𝓘(ℝ, E2) q ∘ e.symm) (p1fmDInv e q) (e q) := by
  have h := hasFDerivWithinAt_chartChangeDeriv (I := 𝓘(ℝ, E2)) (n := ∞) (by simp) he
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) q) hq (mem_chart_source E2 q)
  simpa using h

/-- **Two charts with `e⁻¹ = g ∘ e'⁻¹`**: `dg ∘ (de')⁻¹ = (de)⁻¹`. -/
lemma p1jc_dinv {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {e e' : OpenPartialHomeomorph S2 E2} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (hge : ∀ y ∈ e'.target, y ∈ e.target ∧ e.symm y = g (e'.symm y)) {q : S2}
    (hq : q ∈ e'.source) :
    (p1jcD g q).comp (p1fmDInv e' q) = p1fmDInv e (g q) := by
  have hy := e'.map_source hq
  have h0 := hge _ hy
  rw [e'.left_inv hq] at h0
  have hgq : g q ∈ e.source := h0.2 ▸ e.map_target h0.1
  have hey : e (g q) = e' q := by rw [← h0.2, e.right_inv h0.1]
  have h1 := p1jc_symm_hasFDerivAt he hgq
  rw [hey] at h1
  have h2 := p1jc_symm_hasFDerivAt he' hq
  have h3 := p1jc_D_hasFDerivAt hg q
  have h4 : (extChartAt 𝓘(ℝ, E2) q ∘ e'.symm) (e' q) = extChartAt 𝓘(ℝ, E2) q q := by
    simp only [Function.comp_apply, e'.left_inv hq]
  have h5 := (h4 ▸ h3 : HasFDerivAt _ (p1jcD g q) ((extChartAt 𝓘(ℝ, E2) q ∘ e'.symm) (e' q))).comp
    (e' q) h2
  refine h5.unique (h1.congr_of_eventuallyEq ?_)
  have hc : ContinuousAt e'.symm (e' q) := e'.continuousAt_symm hy
  have hn : e'.symm ⁻¹' (extChartAt 𝓘(ℝ, E2) q).source ∈ 𝓝 (e' q) :=
    hc.preimage_mem_nhds (by
      rw [e'.left_inv hq]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q)
  filter_upwards [hn, e'.open_target.mem_nhds hy] with y h6 h7
  simp only [Function.comp_apply]
  rw [(extChartAt 𝓘(ℝ, E2) q).left_inv h6, (hge y h7).2]

/-- **The chart expression of `g^*α` in `e'` is that of `α` in `e`** if `e⁻¹ = g ∘ e'⁻¹`. -/
theorem p1jc_pb_chartForm {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {e e' : OpenPartialHomeomorph S2 E2} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2)
    (hge : ∀ y ∈ e'.target, y ∈ e.target ∧ e.symm y = g (e'.symm y)) {k : ℕ}
    (α : ManifoldForm 𝓘(ℝ, E2) S2 k) {y : E2} (hy : y ∈ e'.target) :
    ManifoldForm.chartForm 𝓘(ℝ, E2) e' (p1jcPb g α) y =
      ManifoldForm.chartForm 𝓘(ℝ, E2) e α y := by
  have h := p1jc_dinv hg he he' hge (e'.map_target hy)
  have h2 := (hge y hy).2
  ext v
  have a1 : ManifoldForm.chartForm 𝓘(ℝ, E2) e' (p1jcPb g α) y v =
      α (g (e'.symm y)) fun i => ((p1jcD g (e'.symm y)).comp (p1fmDInv e' (e'.symm y))) (v i) := rfl
  have a2 : ManifoldForm.chartForm 𝓘(ℝ, E2) e α y v =
      α (e.symm y) fun i => p1fmDInv e (e.symm y) (v i) := rfl
  rw [a1, a2, h, h2]

/-- The chart `e ∘ g` for a diffeomorphism `g`. -/
def p1jcCh (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (e : OpenPartialHomeomorph S2 E2) :
    OpenPartialHomeomorph S2 E2 := g.toHomeomorph.transOpenPartialHomeomorph e

variable (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {e : OpenPartialHomeomorph S2 E2}

lemma p1jcCh_target : (p1jcCh g e).target = e.target := rfl

lemma p1jcCh_source : (p1jcCh g e).source = g ⁻¹' e.source := rfl

lemma p1jcCh_symm (y : E2) : (p1jcCh g e).symm y = g.symm (e.symm y) := rfl

theorem p1jcCh_mem (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2) :
    p1jcCh g e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 := by
  refine (p1jcCh g e).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas he).comp g.contMDiff.contMDiffOn fun _ h => h
  · exact g.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)

/-- **The pull-back of a smooth form by a diffeomorphism is smooth.** -/
theorem p1jc_pb_smooth {k : ℕ} {α : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (p1jcPb g α) := fun x => by
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E2)) (n := ∞) x
  have he := p1jcCh_mem g.symm hc
  have h := hα.contDiffOn_chartForm (by simp) he
  have e1 : ((p1jcCh g.symm (chartAt E2 x)).extend 𝓘(ℝ, E2)).target =
      (extChartAt 𝓘(ℝ, E2) x).target := by simp [extChartAt, p1jcCh_target]
  rw [e1] at h
  refine h.congr fun y hy => ?_
  have hy' : y ∈ (chartAt E2 x).target := by simpa using hy
  exact p1jc_pb_chartForm g.contMDiff he hc (fun z hz => ⟨hz, rfl⟩) α hy'

/-! ## 3. The integral of the pull-back -/

/-- **`∫_{S²} g^*α = ∫_{S²} α`** for a diffeomorphism `g` for which the chart `χ̂ ∘ g` is
positive. -/
theorem p1jc_pb_int (hp : P1fmPos (p1jcCh g t4fChi)) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    p1fmInt (p1jcPb g α) = p1fmInt α := by
  have hn : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have hχ : t4fChi ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 := p1fmCh_mem (-1) hn
  have he' := p1jcCh_mem g hχ
  have h := (p1fmCf_integral_eq he' hχ hp (p1fmCh_pos (-1) hn) (p1jcPb g α)).1
  have h1 : ((p1jcCh g t4fChi) '' ((p1jcCh g t4fChi).source ∩ t4fChi.source) : Set E2)
      =ᵐ[volume] univ := by
    have := p1fm_ae (p1jcCh g t4fChi) (-1) hn
    rwa [p1jcCh_target, t4fChi_target] at this
  have h2 : (t4fChi '' ((p1jcCh g t4fChi).source ∩ t4fChi.source) : Set E2)
      =ᵐ[volume] univ := by
    refine Filter.EventuallyLE.antisymm (Eventually.of_forall fun _ _ => trivial)
      (ae_le_set.2 (Set.Subsingleton.measure_zero (fun y hy z hz => ?_) _))
    have key : ∀ y ∈ univ \ t4fChi '' ((p1jcCh g t4fChi).source ∩ t4fChi.source),
        g (t4fChi.symm y) ∈ (p1fmCh (-1) hn).sourceᶜ := fun y hy hs =>
      hy.2 ⟨t4fChi.symm y, ⟨hs, t4fChi.map_target (by rw [t4fChi_target]; trivial)⟩,
        t4fChi.right_inv (by rw [t4fChi_target]; trivial)⟩
    have h3 := g.injective (p1fmCh_compl_subsingleton (-1) hn (key y hy) (key z hz))
    rw [← t4fChi.right_inv (x := y) (by rw [t4fChi_target]; trivial),
      ← t4fChi.right_inv (x := z) (by rw [t4fChi_target]; trivial), h3]
  rw [setIntegral_congr_set h1, setIntegral_congr_set h2, setIntegral_univ, setIntegral_univ] at h
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  exact congrArg (fun f => f p1Basis2) (p1jc_pb_chartForm g.contMDiff hχ he'
    (fun z hz => ⟨hz, (g.apply_symm_apply _).symm⟩) α (by
      rw [p1jcCh_target, t4fChi_target]; trivial))

/-- `α_w(v₀, v₁) = α_w(e₀, e₁) det(v₀, v₁)`. -/
lemma p1jc_co_det (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (w : S2) (v : Fin 2 → E2) :
    α w v = p1fmCo α w * p1Basis2.det v :=
  congrArg (fun f => f v) (p1fm_eq_co_det (α w))

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

/-- **`ψ` preserves the orientation of `ω`** when `J` is tamed by `ω`: the chart `χ̂ ∘ ψ` is
positive. -/
theorem P1jcUnif.pos (hJ : P1jcTame J) : P1fmPos (p1jcCh U.ψ t4fChi) := by
  intro w hw
  have hn : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have hχ : t4fChi ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 := p1fmCh_mem (-1) hn
  set e' := p1jcCh U.ψ t4fChi with he'
  have h := p1jc_dinv U.ψ.contMDiff hχ (p1jcCh_mem U.ψ hχ)
    (fun z hz => ⟨hz, (U.ψ.apply_symm_apply _).symm⟩) hw
  have h1 : 0 < omS2Map (U.ψ w) (p1fmDInv t4fChi (U.ψ w) (p1Basis2 0))
      (p1fmDInv t4fChi (U.ψ w) (p1Basis2 1)) := p1fmCh_pos (-1) hn _ hw
  rw [← h] at h1
  set f : Fin 2 → E2 := fun i => p1fmDInv e' w (p1Basis2 i) with hf
  have h2 : 0 < p1jcPb U.ψ p1fmOm w f := by
    rw [p1jcPb_apply, p1fmOm_apply]; exact h1
  obtain ⟨v, hv⟩ : ∃ v : E2, v ≠ 0 := exists_ne 0
  have hv' : p1jcD U.ψ w v ≠ 0 := fun h0 => hv (U.D_inj w (h0.trans (map_zero _).symm))
  set p : Fin 2 → E2 := ![v, (show E2 →L[ℝ] E2 from jStdMap w) v] with hpdef
  have h3 : 0 < p1jcPb U.ψ p1fmOm w p := by
    rw [p1jcPb_apply, p1fmOm_apply]
    change 0 < omS2Map (U.ψ w) (p1jcD U.ψ w v) (p1jcD U.ψ w (jStdMap w v))
    rw [U.holo]
    exact hJ _ _ hv'
  have h4 : 0 < p1fmOm w p := by
    rw [p1fmOm_apply]; exact p1jc_tame_jStd w v hv
  have h5 : 0 < p1fmOm w f := by
    rw [p1jc_co_det] at h2 h3 h4 ⊢
    set a := p1fmCo (p1jcPb U.ψ p1fmOm) w
    set b := p1fmCo p1fmOm w
    set d := p1Basis2.det p
    set d' := p1Basis2.det f
    have h6 : 0 < (a * d') * (a * d) * (b * d) := mul_pos (mul_pos h2 h3) h4
    have h7 : (a * d') * (a * d) * (b * d) = (b * d') * (a * d) ^ 2 := by ring
    rw [h7] at h6
    exact pos_of_mul_pos_left h6 (sq_nonneg _)
  rw [p1fmOm_apply] at h5
  exact h5

/-- **`∫_{S²} ψ^*α = ∫_{S²} α`** for the complex orientation. -/
theorem P1jcUnif.int_pb (hJ : P1jcTame J) (α : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    p1fmInt (p1jcPb U.ψ α) = p1fmInt α := p1jc_pb_int U.ψ (U.pos hJ) α

/-! ## 4. The form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` under `ψ³` -/

/-- The derivative of `g³` in the charts. -/
lemma p1jc_cube_hasFDerivAt {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    (w : Fin 3 → S2) :
    HasFDerivAt (extChartAt (powModel E2 3) (p1jcCube g w) ∘ p1jcCube g ∘
      (extChartAt (powModel E2 3) w).symm) (ContinuousLinearMap.piMap fun i => p1jcD g (w i))
      (extChartAt (powModel E2 3) w w) := by
  rw [hasFDerivAt_pi']
  intro i
  exact (p1jc_D_hasFDerivAt hg (w i)).comp (extChartAt (powModel E2 3) w w)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).hasFDerivAt

/-- **`(g³)^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃) = pr₁^*g^*α₁ ∧ pr₂^*g^*α₂ ∧ pr₃^*g^*α₃`**, pointwise. -/
lemma p1jc_form_cube (g : S2 → S2) (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2)
    (v : Fin 6 → Fin 3 → E2) :
    p1fmForm (fun i => p1jcPb g (α i)) w v =
      p1fmForm α (p1jcCube g w) fun j =>
        ContinuousLinearMap.piMap (fun i => p1jcD g (w i)) (v j) := by
  have e : (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm (fun i => p1jcPb g (α i)) w) =
      (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from
        p1fmForm α (p1jcCube g w)).compContinuousLinearMap
          (ContinuousLinearMap.piMap fun i => p1jcD g (w i)) := by
    refine p1fm_form6_ext ?_
    rw [p1fm_form_basis]
    refine Eq.trans ?_ (alternatingMap_comp_eq_det_mul p1Basis
      (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1fmForm α (p1jcCube g w))
      (ContinuousLinearMap.piMap fun i => p1jcD g (w i)) p1Basis).symm
    rw [p1fm_form_basis, p1fm_det_piMap, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => p1jc_pb_co g (α i) (w i)
  exact congrArg (fun f => f v) e

/-- **`(g³)^*(toScForm τ) = toScForm σ`** if `σ = (g³)^*τ`. -/
theorem p1jc_cube_pullback {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {k : ℕ}
    (τ σ : ManifoldForm (powModel E2 3) (Fin 3 → S2) k)
    (hτ : ManifoldForm.ContMDiffForm (powModel E2 3) ∞ τ)
    (hσ : ManifoldForm.ContMDiffForm (powModel E2 3) ∞ σ)
    (he : ∀ w (v : Fin k → Fin 3 → E2), σ w v = τ (p1jcCube g w) fun j =>
      ContinuousLinearMap.piMap (fun i => p1jcD g (w i)) (v j)) :
    ScMap.pullback (p1jcCubeSc hg) k
        (toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift τ hτ) =
      toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift σ hσ := by
  have h := p1jc_pullback_toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift (powModel E2 3)
    (Fin 3 → S2) Homeomorph.ulift (g := fun w => ULift.up (p1jcCube g w.down))
    (p1jc_cube_smooth hg) (fun w => ContinuousLinearMap.piMap fun i => p1jcD g (w i))
    (fun w => p1jc_cube_hasFDerivAt hg w) τ hτ σ hσ he
  unfold p1jcCubeSc
  convert h using 1

/-- **`(ψ³)^*τ(α₁, α₂, α₃) = τ(ψ^*α₁, ψ^*α₂, ψ^*α₃)`** on the polyfold `(S²)³`. -/
theorem p1jc_tau_pullback (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    ScMap.pullback (p1jcCubeSc g.contMDiff) 6 (p1fmTau α hα) =
      p1fmTau (fun i => p1jcPb g (α i)) fun i => p1jc_pb_smooth g (hα i) :=
  p1jc_cube_pullback g.contMDiff _ _ _ _ (p1jc_form_cube g α)

/-- The same after an sc-smooth map `f : Z → (S²)³`: `(ψ³ ∘ f)^*τ(α) = f^*τ(ψ^*α)`. -/
theorem p1jc_comp_pullback {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (f : ScMap c (powClass E2 S2 3)) (hd : (powClass E2 S2 3).IsEffective)
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    ScMap.pullback (ScMap.comp hd f (p1jcCubeSc g.contMDiff)) 6 (p1fmTau α hα) =
      ScMap.pullback f 6 (p1fmTau (fun i => p1jcPb g (α i)) fun i => p1jc_pb_smooth g (hα i)) := by
  rw [ScMap.pullback_comp, LinearMap.comp_apply, p1jc_tau_pullback g hα]

end Sphere

/-! ## 5. The invariant of an oriented section -/

section Inv

open Polyfold.GroupoidalCategory Polyfold.SBLocalization

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  {c : StrongPolyfoldBundle pr}

/-- An orientation of `s` as an orientation of `s'`, for `s' = s`. -/
def p1jcOr {s s' : FredholmSection c} (e : s' = s) (o : OrientationRep s) : OrientationRep s' :=
  e.symm ▸ o

/-- **The invariant of the oriented Fredholm section `(s, o)` with the map `ev : Z → (S²)³`**:
the solution set is compact, the index is `6`, control pairs exist, and for every control pair
`(n, V)` (2021 p. 739) admissible perturbations with the orientation inherited from `o` exist and
all of them give `∫ ev^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃) = ∏ᵢ ∫_{S²} αᵢ` for all smooth `2`-forms
`αᵢ` on `S²`. -/
def P1jcInv (s : FredholmSection c) (o : OrientationRep s)
    (ev : ScMap c.polyfold (powClass E2 S2 3)) : Prop :=
  s.1.HasCompactSolutionSet ∧
  (∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x ((6 : ℕ) : ℤ)) ∧
  (∃ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V) ∧
  ∀ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V →
    (∃ P : OrientedPerturbation s.1 5, P.IsAdmissible n V ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
    ∀ P : OrientedPerturbation s.1 5, (P.IsAdmissible n V ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) →
      ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
        (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
        P.integral (ScMap.pullback ev 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)

theorem P1jcInv.transport {s s' : FredholmSection c} (e : s' = s) {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} (h : P1jcInv s o ev) :
    P1jcInv s' (p1jcOr e o) ev := by
  subst e; exact h

/-- **The invariant from its value on the forms of disc data**, when `∂Z = ∅`. -/
theorem P1jcInv.of_disc {s : FredholmSection c} {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} (hbd : c.polyfold.boundary = ∅)
    (h1 : s.1.HasCompactSolutionSet)
    (h2 : ∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x ((6 : ℕ) : ℤ))
    (h3 : ∃ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V)
    (h4 : ∀ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V →
      (∃ P : OrientedPerturbation s.1 5, P.IsAdmissible n V ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
      ∀ P : OrientedPerturbation s.1 5, (P.IsAdmissible n V ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) →
        ∀ D : P1DiscData, P.integral (ScMap.pullback ev 6 (p1Tau D)) = 1) : P1jcInv s o ev := by
  refine ⟨h1, h2, h3, fun n V hn => ⟨(h4 n V hn).1, fun P hP α hα => ?_⟩⟩
  obtain ⟨D⟩ := p1DiscData_nonempty
  have a1 := p1fm_suborbifold_value hbd ev P.toCompactOrientedSuborbifold hα D
  exact a1.trans ((congrArg (_ * ·) ((h4 n V hn).2 P hP D)).trans (mul_one _))

/-- The invariant for `ev` gives the invariant for `ψ³ ∘ ev`. -/
theorem P1jcInv.cube {s : FredholmSection c} {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} (h : P1jcInv s o ev)
    {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J) :
    P1jcInv s o (p1jcEv ev U) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun n V hn => ⟨(h.2.2.2 n V hn).1, fun P hP α hα => ?_⟩⟩
  rw [p1jcEv, p1jc_comp_pullback ev _ U.ψ hα]
  refine ((h.2.2.2 n V hn).2 P hP _ fun i => p1jc_pb_smooth U.ψ (hα i)).trans ?_
  exact Finset.prod_congr rfl fun i _ => U.int_pb hJ (α i)

end Inv

/-! ## 6. The value on the models -/

namespace P1fbModel

open Polyfold.GroupoidalCategory Polyfold.SBLocalization

variable (M : P1fbModel) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

/-- **The natural orientation of `∂̄_J`** for `J`: under `∂̄_J (ψ ∘ α) = dψ ∘ ∂̄_{jStd} α`, with `dψ`
complex linear, it is the natural orientation of the section `M.dbar` (`P1fbModel.dbarJ_eq`). -/
def orientJ (hJ : P1jcTame J) (h : M.Oriented) : OrientationRep (M.dbarJ U hJ) :=
  p1jcOr (M.dbarJ_eq U hJ) (M.orient h)

/-- **An admissible perturbation of `(∂̄_J, o)` for the control pair `(n, V)`** (2021 p. 739), as
`P1fbModel.Admissible` for the section `∂̄_J` of `J`. -/
def AdmissibleJ (hJ : P1jcTame J) (h : M.Oriented) (n : M.WPt → ℝ) (V : Set M.ZPt)
    (P : OrientedPerturbation (M.dbarJ U hJ).1 5) : Prop :=
  P.IsAdmissible n V ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (M.orientJ U hJ h) P

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The invariant of `∂̄_{jStd}` on a model (`p1fb_model_value`, `p1fm_model_value`). -/
theorem inv_jStd (h : M.Oriented) : P1jcInv M.dbar (M.orient h) M.ev :=
  have hv := p1fb_model_value M h
  P1jcInv.of_disc hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2

/-- The section `∂̄_{jStd}` with the evaluation of the maps `ψ ∘ α`. -/
theorem inv_ev (hJ : P1jcTame J) (h : M.Oriented) : P1jcInv M.dbar (M.orient h) (M.evJ U) :=
  have h1 : P1jcInv M.dbar (M.orient h) (p1jcEv M.ev U) := (M.inv_jStd h).cube U hJ
  h1

/-- **The invariant of `∂̄_J` on a model.** -/
theorem inv_J (hJ : P1jcTame J) (h : M.Oriented) :
    P1jcInv (M.dbarJ U hJ) (M.orientJ U hJ h) (M.evJ U) :=
  P1jcInv.transport (M.dbarJ_eq U hJ) (M.inv_ev U hJ h)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The invariant for `J` on a model.**  `W → Z` a model with the natural orientation, `J` an
almost complex structure on `S²` tamed by `ω`: the section `∂̄_J` of the maps `ψ ∘ α` has compact
solution set and index `6`; control pairs exist; for every control pair `(n, V)` admissible
perturbations exist, and all of them give
`∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∏ᵢ ∫_{S²} αᵢ` for all smooth `2`-forms `αᵢ`. -/
theorem jc_value (hJ : P1jcTame J) (h : M.Oriented) :
    M.Z.boundary = ∅ ∧ (M.dbarJ U hJ).1.HasCompactSolutionSet ∧ Index_4_6 (M.orientJ U hJ h) 6 ∧
      (∃ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V) ∧
      ∀ (n : M.WPt → ℝ) (V : Set M.ZPt), (M.dbarJ U hJ).1.ControlsCompactness n V →
        (∃ P, M.AdmissibleJ U hJ h n V P) ∧ ∀ P, M.AdmissibleJ U hJ h n V P →
          ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
            (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
            P.integral (ScMap.pullback (M.evJ U) 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i) := by
  exact ⟨(p1fb_model_value M h).2.1, M.inv_J U hJ h⟩

end P1fbModel

end GWMemoir
