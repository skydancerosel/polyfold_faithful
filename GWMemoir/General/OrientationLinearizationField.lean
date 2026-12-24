import GWMemoir.General.CoreParametrix
import GWMemoir.General.OrientationGaugeOperators
import GWMemoir.General.OrientationTangent

/-!
# The linearizations near a map on a surface without nodes, and their complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11, §4.2 and §4.4.

Let `D` be good data at a stable map `α` on a surface without nodes.  There are no gluing parameters, and the filled
section `f̂(v, η)` is the Cauchy–Riemann section itself, on a full open set.

* `GoodData.formOf_scDeriv_fill_eta`: the derivative of `f̂` in the direction of `η` at all points of level `1`;
* **`GoodData.continuousOn_scDeriv_fill`**: `z ↦ D f̂(z)` is continuous on level `1` for the norm of `L(E₀, F₀)`;
* `GoodData.gaugeOp`: `η ↦ M⁻¹ J M η` at the points of the family; `GoodData.tangentField`: **the complex structures `J_p`**
  of the tangent spaces, equal to `η ↦ M⁻¹ J M η` on the sections which vanish on the stabilization `Σ`;
  `tangentField_sq`, **`continuousOn_tangentField`**, `isScOperator_tangentField`, `finitePart_tangentField`;
* **`GoodData.exists_scPlus_tangentField`**: `D f̂(z) + J D f̂(z) J_z` is an sc⁺-operator at every smooth point `z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

lemma notMem_nodalPts_of_isEmpty {m : ℕ} {X : NodalSurface m} [h : IsEmpty X.nodes] (y : X.S) :
    y ∉ nodalPts X := by
  rintro ⟨e, he, -⟩; exact h.false ⟨e, he⟩

/-! ## 1. The linearizations -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- For a surface without nodes, `f̂(v, η)` is the Cauchy–Riemann section. -/
theorem formOf_fill_of_isEmpty [IsEmpty α.dom.nodes] {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    D.formOf J (fill hβ hU p) = crSection α.u J D.L (D.strAt p) (D.secOf p) := by
  funext y
  have h3 : (y : α.dom.S) ∈ D.A.glueCore p.1 := fun x _ => (notMem_nodalPts_of_isEmpty x.1 x.2).elim
  rw [formOf_fill hβ hU hp, HolAtlas.filledCR_core h3]

/-- **The derivative of `f̂` in the direction of `η`** at a point of level `1`. -/
theorem formOf_scDeriv_fill_eta [IsEmpty α.dom.nodes] {z : D.ParSp 1}
    (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (w : D.Eu 1) :
    D.formOf J (scDeriv D.fillDom (fill hβ hU) z (D.etaInc (D.Eu.toBase 1 w))) =
      crDer α.u J D.L (D.strAt (D.ParSp.toBase 1 z)) (D.secOf (D.ParSp.toBase 1 z))
        (D.sec (D.Eu.toBase 1 w)) := by
  have hf : IsSc1 D.fillDom (fill hβ hU) := (isScSmooth_fill hβ hU).isSc1
  have hfd := p1ncd_hasFDerivAt D.isOpen_fillDom hf hz
  set p := D.ParSp.toBase 1 z with hp
  have ek : ∀ t : ℝ, D.ParSp.toBase 1 (z + t • ((0, (0, w)) : D.ParSp 1)) =
      p + t • D.etaInc (D.Eu.toBase 1 w) := fun t => by
    rw [map_add, map_smul]; congr 1
  have h3 := hasDerivAt_line hfd ((0, (0, w)) : D.ParSp 1)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • D.etaInc (D.Eu.toBase 1 w) ∈ D.fillDom := by
    have hc : Continuous fun t : ℝ => p + t • D.etaInc (D.Eu.toBase 1 w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (by
      rw [zero_smul, add_zero]; exact D.isOpen_fillDom.mem_nhds hz)
  funext y
  let ev : D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E) :=
    ⟨(LinearMap.proj y : Form E α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
  have h4 := ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  refine (HasDerivAt.deriv (h4.congr_of_eventuallyEq ?_)).symm
  filter_upwards [hev] with t ht
  rw [Function.comp_apply, Function.comp_apply, ek t]
  refine Eq.trans ?_ (congrFun (D.formOf_fill_of_isEmpty hβ hU ht) y).symm
  have e1 : D.strAt (p + t • D.etaInc (D.Eu.toBase 1 w)) = D.strAt p :=
    congrArg D.family.𝔡.j (show p.2.1 + t • (0 : D.family.𝔡.E) = p.2.1 by rw [smul_zero, add_zero])
  have e2 : D.secOf (p + t • D.etaInc (D.Eu.toBase 1 w)) = D.secOf p + t • D.sec (D.Eu.toBase 1 w) := by
    change D.sec (p.2.2 + t • (D.Eu.toBase 1 w)) = _
    rw [sec, sec, map_add, map_add, map_smul, map_smul]; rfl
  rw [e1, e2]

/-- **The operators `D_η f̂(z)` depend continuously on `z` in the operator norm.** -/
theorem exists_etaFamily [IsEmpty α.dom.nodes] {z₀ : D.ParSp 1} (hz₀ : D.ParSp.toBase 1 z₀ ∈ D.fillDom) :
    ∃ B : D.ParSp 1 → (D.centre.sections 0 →L[ℝ] D.Fu J 0), ContinuousAt B z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ∀ w, scDeriv D.fillDom (fill hβ hU) z (D.etaInc w) = B z (D.incE w) ∧
        ∀ v, D.formOf J (B z v) = crDer α.u J D.L (D.strAt (D.ParSp.toBase 1 z))
          (D.secOf (D.ParSp.toBase 1 z)) (D.centre.sec v) := by
  have hc := (D.ParSp.toBase 1).continuous
  have hnn := fun y : α.dom.S => notMem_nodalPts_of_isEmpty y
  have hV : D.family.𝔡.V ∈ 𝓝 (D.ParSp.toBase 1 z₀).2.1 :=
    D.family.𝔡.isOpen_V.mem_nhds (D.v_mem_of_fillDom hz₀)
  obtain ⟨ε, h1, h2⟩ := id hU
  have e1 : ∀ v, D.centre.secL 0 v = D.centre.sec v := fun v => by
    rw [IsCentre.secL_apply]; rfl
  let k₀ : D.ParSp 1 → D.centre.sections 0 := fun z => D.incE (D.ParSp.toBase 1 z).2.2
  obtain ⟨B, hB, hBv⟩ := IsCentre.exists_opFamily (X := α.dom) (u := α.u) (A := D.A) (δ := δ) D.centre (J := J) (L := D.L) 0
    (P := D.ParSp 1) (p₀ := z₀) (W := D.family.𝔡.E) (v := fun z => (D.ParSp.toBase 1 z).2.1)
    (k := k₀) (j := D.family.𝔡.j) (ρ := fun _ => 1)
    ((continuous_fst.comp (continuous_snd.comp hc)).continuousAt)
    ((D.incE.continuous.comp (continuous_snd.comp (continuous_snd.comp hc))).continuousAt)
    (by
      filter_upwards [hV] with v hv
      exact ⟨D.family.𝔡.smooth v hv, D.isUnit_deltaMap hv⟩)
    contMDiff_const (fun y hy => (hnn y hy).elim)
    (fun y _ => h1 _ (by rw [e1]; exact h2 _ hz₀.1.2 y))
  have hBv' : ∀ᶠ z in 𝓝 z₀, ∀ v, D.formOf J (B z v) = crDer α.u J D.L (D.strAt (D.ParSp.toBase 1 z))
          (D.secOf (D.ParSp.toBase 1 z)) (D.centre.sec v) := by
    filter_upwards [hBv] with z hz v
    have h3 := hz v
    simp only [one_smul, e1] at h3
    exact h3
  refine ⟨B, hB, ?_⟩
  filter_upwards [hBv', hc.continuousAt.preimage_mem_nhds (D.isOpen_fillDom.mem_nhds hz₀)] with z hz hzd w
  refine ⟨?_, hz⟩
  have hd : DenseRange (D.Eu.toBase 1) := D.Eu.denseRange_inclK 0 1
  refine congrFun (hd.equalizer
    ((scDeriv D.fillDom (fill hβ hU) z).continuous.comp D.etaInc.continuous)
    ((B z).continuous.comp D.incE.continuous) (funext fun k => ?_)) w
  refine D.centre.form_injective (JJ := D.JJ J) ?_
  exact (D.formOf_scDeriv_fill_eta hβ hU hzd k).trans (hz _).symm

/-- **The derivative of `f̂` is continuous on level `1` in the operator norm of `L(E₀, F₀)`**, for a surface
without nodes. -/
theorem continuousOn_scDeriv_fill [IsEmpty α.dom.nodes] :
    ContinuousOn (scDeriv D.fillDom (fill hβ hU)) (D.ParSp.lvlSet D.fillDom 1) := by
  intro z₀ hz₀
  have hf : IsSc1 D.fillDom (fill hβ hU) := (isScSmooth_fill hβ hU).isSc1
  have ho : D.ParSp.lvlSet D.fillDom 1 ∈ 𝓝 z₀ := (D.ParSp.isOpen_lvlSet D.isOpen_fillDom 1).mem_nhds hz₀
  refine ContinuousAt.continuousWithinAt ?_
  -- the finite-dimensional directions
  let i₁ : D.family.𝔡.E →L[ℝ] D.ParSp 0 :=
    (ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ) ((D.Vsp.prod D.Eu) 0)).comp
      (ContinuousLinearMap.inl ℝ (D.Vsp 0) (D.Eu 0))
  let π₁ : D.ParSp 0 →L[ℝ] D.family.𝔡.E :=
    (ContinuousLinearMap.fst ℝ (D.Vsp 0) (D.Eu 0)).comp (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _)
  let π₂ : D.ParSp 0 →L[ℝ] D.Eu 0 :=
    (ContinuousLinearMap.snd ℝ (D.Vsp 0) (D.Eu 0)).comp (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _)
  have hsplit : ∀ x : D.ParSp 0, x = i₁ (π₁ x) + D.etaInc (π₂ x) := fun x => by
    refine Prod.ext (Subsingleton.elim (α := α.dom.nodes → ℂ) _ _) (Prod.ext ?_ ?_)
    · exact (add_zero _).symm
    · exact (zero_add _).symm
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  have h1 : ContinuousAt (fun z => (scDeriv D.fillDom (fill hβ hU) z).comp i₁) z₀ := by
    refine (continuousOn_clm_apply.2 fun e => ?_).continuousAt ho
    exact hf.isSc1With_scDeriv.continuousOn_deriv.comp
      (continuousOn_id.prodMk continuousOn_const) fun z hz => hz
  obtain ⟨B, hB, hBv⟩ := D.exists_etaFamily hβ hU hz₀
  have h2 : ContinuousAt (fun z => ((scDeriv D.fillDom (fill hβ hU) z).comp i₁).comp π₁ +
      ((B z).comp D.incE).comp π₂) z₀ :=
    (h1.clm_comp continuousAt_const).add ((hB.clm_comp continuousAt_const).clm_comp continuousAt_const)
  refine h2.congr ?_
  filter_upwards [hBv] with z hz
  refine ContinuousLinearMap.ext fun x => ?_
  conv_rhs => rw [hsplit x, map_add, (hz _).1]
  rfl


/-! ## 2. The complex structures of the tangent spaces -/

private lemma metricNorm_smul_le {g : RiemMetric E Q} {q : Q} {w : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    metricNorm g (⟨q, t • w⟩ : TangentBundle 𝓘(ℝ, E) Q) ≤ metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  refine Real.sqrt_le_sqrt ?_
  let b : E →L[ℝ] E →L[ℝ] ℝ := g.inner q
  have h0 : 0 ≤ b w w := by
    by_cases hw : w = 0
    · rw [hw, map_zero]
    · exact (g.pos q w hw).le
  change b (t • w) (t • w) ≤ b w w
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left h0 (mul_le_one₀ ht.2 ht.1 ht.2)

section Units

variable (hR : D.IsWithinExpRadius)

include hU hR

/-- `Γ` and the derivative of `exp` along the fibre are invertible at the sections of the family. -/
lemma units_secOf {p : D.ParSp 0} (hp : p ∈ D.fillDom) (y : α.dom.S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    vecAt α.u (t • D.secOf p) y ∈ transportUnits D.L J ∧ IsUnit (D.L.dex (α.u y) (t • D.secOf p y)) := by
  obtain ⟨ε, h1, h2⟩ := id hU
  obtain ⟨ρ, h3⟩ := id hR
  exact ⟨h1 _ ((metricNorm_smul_le ht).trans_lt (h2 _ hp.1.2 y)),
    isUnit_dex_of_lt ρ ((metricNorm_smul_le ht).trans_lt (h3 _ hp.1.2 y))⟩

/-- At the smooth points of the family the sections satisfy the conditions of the linear theory. -/
theorem isCoreSection_secOf [IsEmpty α.dom.nodes] {p : D.ParSp 0} (hp : p ∈ D.fillDom) (hs : p ∈ D.ParSp.smooth) :
    IsCoreSection J D.L α.u (D.secOf p) := by
  have h1 : ∀ n, SecClass (3 + n) (δ n) α.u (D.secOf p) := fun n => by
    obtain ⟨x, hx⟩ := D.ParSp.mem_smooth_iff.1 hs n
    refine D.centre.mem_sections_level.1 (D.isScOperator_incE_mem ⟨x.2.2, ?_⟩)
    rw [← hx, toBase_eta]
  have h2 := isCoreSection_cut (J := J) (L := D.L) D.centre.smooth D.centre.nonneg D.centre.lt h1
    (fun y t ht => D.units_secOf hU hR hp y ht) (χ := fun _ => 1) contMDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) fun y hy => (notMem_nodalPts_of_isEmpty y hy).elim
  have e : (fun y => (1 : ℝ) • D.secOf p y) = D.secOf p := funext fun y => one_smul ℝ _
  rwa [e] at h2

lemma gaugeJ_sq_secOf {p : D.ParSp 0} (hp : p ∈ D.fillDom) (y : α.dom.S) (v : E) :
    gaugeJ J D.L (α.u y) (D.secOf p y) (gaugeJ J D.L (α.u y) (D.secOf p y) v) = -v := by
  have h1 := D.units_secOf hU hR hp y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h1
  have h2 : IsUnit (gaugeMat α.u J D.L (D.secOf p) y) := h1.1.2.ringInverse.mul h1.2
  set M := gaugeMat α.u J D.L (D.secOf p) y
  have a1 : ∀ v, M (Ring.inverse M v) = v := fun v =>
    congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ h2)
  have a2 : ∀ v, Ring.inverse M (M v) = v := fun v =>
    congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ h2)
  change Ring.inverse M (J.J (α.u y) (M (Ring.inverse M (J.J (α.u y) (M v))))) = -v
  have h3 : ∀ w, J.J (α.u y) (J.J (α.u y) w) = -w := fun w =>
    congrArg (fun T : E →L[ℝ] E => T w) (J.sq (α.u y))
  rw [a1, h3, map_neg, a2]

end Units

variable (J) in
/-- `T` is the operator `η ↦ M⁻¹ J M η` at the point `p` of the family. -/
def IsGaugeOp (p : D.ParSp 0) (T : D.centre.sections 0 →L[ℝ] D.centre.sections 0) : Prop :=
  ∀ x y, (D.centre.sec (T x) y : E) = gaugeJ J D.L (α.u y) (D.secOf p y) (D.centre.sec x y)

lemma IsGaugeOp.unique {p : D.ParSp 0} {T T' : D.centre.sections 0 →L[ℝ] D.centre.sections 0}
    (h : D.IsGaugeOp J p T) (h' : D.IsGaugeOp J p T') : T = T' :=
  ContinuousLinearMap.ext fun x => D.centre.sec_injective (funext fun y => (h x y).trans (h' x y).symm)

variable (J) in
open Classical in
/-- **The operator `η ↦ M⁻¹ J M η`** of the space of sections at the point `p` of the family. -/
def gaugeOp (p : D.ParSp 0) : D.centre.sections 0 →L[ℝ] D.centre.sections 0 :=
  if h : ∃ T, D.IsGaugeOp J p T then h.choose else 0

section GaugeOp

variable [IsEmpty α.dom.nodes] (hR : D.IsWithinExpRadius)

include hU hR

private lemma gaugeOp_aux {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) :
    ∃ B : D.ParSp 0 → (D.centre.sections 0 →L[ℝ] D.centre.sections 0), ContinuousAt B p₀ ∧
      ∀ᶠ p in 𝓝 p₀, D.IsGaugeOp J p (B p) := by
  have e1 : ∀ v, D.centre.secL 0 v = D.centre.sec v := fun v => by rw [IsCentre.secL_apply]; rfl
  let k₀ : D.ParSp 0 → D.centre.sections 0 := fun p => D.incE p.2.2
  have h1 := fun y => D.units_secOf hU hR hp₀ y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h1
  obtain ⟨B, h2, h3⟩ := IsCentre.exists_gaugeFamily (X := α.dom) (u := α.u) (A := D.A) (δ := δ) (J := J)
    (L := D.L) D.centre.smooth D.centre 0 (k := k₀) (p₀ := p₀)
    ((D.incE.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt)
    (fun y => by rw [e1]; exact (h1 y).1) (fun y => by rw [e1]; exact (h1 y).2)
  refine ⟨B, h2, h3.mono fun p hp x y => ?_⟩
  have := hp x y
  simp only [e1] at this
  exact this

theorem isGaugeOp_gaugeOp {p : D.ParSp 0} (hp : p ∈ D.fillDom) : D.IsGaugeOp J p (D.gaugeOp J p) := by
  obtain ⟨B, -, h⟩ := D.gaugeOp_aux hU hR hp
  have h1 : ∃ T, D.IsGaugeOp J p T := ⟨_, h.self_of_nhds⟩
  rw [gaugeOp, dif_pos h1]; exact h1.choose_spec

/-- **The operators `η ↦ M⁻¹ J M η` depend continuously on the point of the family** in the operator norm. -/
theorem continuousOn_gaugeOp : ContinuousOn (D.gaugeOp J) D.fillDom := fun p hp => by
  obtain ⟨B, h1, h2⟩ := D.gaugeOp_aux hU hR hp
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [h2, D.isOpen_fillDom.mem_nhds hp] with q hq hqd
  exact IsGaugeOp.unique D hq (D.isGaugeOp_gaugeOp hU hR hqd)

theorem gaugeOp_sq {p : D.ParSp 0} (hp : p ∈ D.fillDom) (x) : D.gaugeOp J p (D.gaugeOp J p x) = -x := by
  refine D.centre.sec_injective (funext fun y => ?_)
  rw [D.isGaugeOp_gaugeOp hU hR hp, D.isGaugeOp_gaugeOp hU hR hp, D.gaugeJ_sq_secOf hU hR hp, map_neg]; rfl

/-- The sections which vanish on `Σ` are preserved. -/
theorem exists_gaugeOp_eq {p : D.ParSp 0} (hp : p ∈ D.fillDom) {w : D.Eu 0} (hw : D.VanishesOnStab (D.sec w)) :
    ∃ w' : D.Eu 0, D.incE w' = D.gaugeOp J p (D.incE w) ∧ D.VanishesOnStab (D.sec w') := by
  have h : ∀ y ∈ D.stabSet, (D.centre.sec (D.gaugeOp J p (D.incE w)) y : E) = 0 := fun y hy => by
    have h1 : (D.centre.sec (D.incE w) y : E) = 0 := hw y hy
    rw [D.isGaugeOp_gaugeOp hU hR hp, h1, map_zero]
  obtain ⟨w', hw'⟩ := D.exists_sec_eq (v := D.gaugeOp J p (D.incE w)) fun y hy => by
    rw [h y hy]; exact Submodule.zero_mem _
  exact ⟨w', hw', fun y hy => by rw [sec, hw']; exact h y hy⟩

end GaugeOp

/-- A continuous linear left inverse of `E_u → H^{3,δ₀}_c(S, u^*TQ)`. -/
theorem exists_leftInverse_incE : ∃ r : D.centre.sections 0 →L[ℝ] D.Eu 0, ∀ w, r (D.incE w) = w := by
  have hc : IsClosed (D.incE.range : Set (D.centre.sections 0)) := D.isClosed_range_incE
  have := D.finite_quotient_incE
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hc
  set e := D.incE.equivRange D.incE_injective D.isClosed_range_incE
  refine ⟨(e.symm : D.incE.range →L[ℝ] D.Eu 0).comp P, fun x => ?_⟩
  have h : P (D.incE x) = e x := hP ⟨D.incE x, ⟨x, rfl⟩⟩
  exact (congrArg e.symm h).trans (e.symm_apply_apply x)

/-- A right inverse of the finite-dimensional part with smooth values. -/
theorem exists_rightInverse_finitePart :
    ∃ σ : ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) →L[ℝ] D.ParSp 0,
      (∀ w, D.finitePart (σ w) = w) ∧ ∀ w, σ w ∈ D.ParSp.smooth := by
  obtain ⟨R, hR, hRs⟩ := exists_smooth_rightInverse D.finitePart
  have hr : ∀ w, w ∈ LinearMap.range (D.finitePart : D.ParSp 0 →ₗ[ℝ]
      (α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) := fun w => D.surjective_finitePart w
  exact ⟨LinearMap.toContinuousLinearMap (R ∘ₗ (LinearMap.id.codRestrict _ hr)), fun w => hR _, fun w => hRs _⟩

/-- The operator `(a, v, η) ↦ (0, 0, M⁻¹ J M η)`. -/
def kerOp (J : AlmostComplexStructure E Q) (p : D.ParSp 0) : D.ParSp 0 →L[ℝ] D.ParSp 0 :=
  D.etaInc ∘L D.exists_leftInverse_incE.choose ∘L D.gaugeOp J p ∘L D.incE ∘L
    (ContinuousLinearMap.snd ℝ (D.Vsp 0) (D.Eu 0)) ∘L (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _)

lemma kerOp_apply (p x : D.ParSp 0) : D.kerOp J p x =
    D.etaInc (D.exists_leftInverse_incE.choose (D.gaugeOp J p (D.incE x.2.2))) := rfl

/-- **The complex structure `J_p` of the tangent space at the point `p` of the family**: `η ↦ M⁻¹ J M η` on the sections
which vanish on `Σ`, extended by a complex structure `J_W` of the finite-dimensional space of the
`(v, (η(z))_{z ∈ Σ})`. -/
def tangentField (J : AlmostComplexStructure E Q)
    (JW : Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues)) (p : D.ParSp 0) :
    D.ParSp 0 →L[ℝ] D.ParSp 0 :=
  D.kerOp J p ∘L (ContinuousLinearMap.id ℝ _ - D.exists_rightInverse_finitePart.choose ∘L D.finitePart) +
    D.exists_rightInverse_finitePart.choose ∘L (LinearMap.toContinuousLinearMap JW) ∘L D.finitePart

section Field

variable (JW : Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues))

lemma tangentField_apply (p x : D.ParSp 0) : D.tangentField J JW p x =
    D.kerOp J p (x - D.exists_rightInverse_finitePart.choose (D.finitePart x)) +
      D.exists_rightInverse_finitePart.choose (JW (D.finitePart x)) := rfl

lemma tangentField_of_ker (p : D.ParSp 0) {x : D.ParSp 0} (hx : D.finitePart x = 0) :
    D.tangentField J JW p x = D.kerOp J p x := by
  rw [tangentField_apply, hx, map_zero, map_zero, map_zero, add_zero, sub_zero]

lemma finitePart_sub (x : D.ParSp 0) :
    D.finitePart (x - D.exists_rightInverse_finitePart.choose (D.finitePart x)) = 0 := by
  rw [map_sub, D.exists_rightInverse_finitePart.choose_spec.1, sub_self]

variable [IsEmpty α.dom.nodes] (hR : D.IsWithinExpRadius)

include hU hR

/-- The values of `kerOp` on the sections which vanish on `Σ`. -/
theorem kerOp_eq {p : D.ParSp 0} (hp : p ∈ D.fillDom) {x : D.ParSp 0} (hx : D.finitePart x = 0) :
    ∃ w' : D.Eu 0, D.kerOp J p x = D.etaInc w' ∧ D.incE w' = D.gaugeOp J p (D.incE x.2.2) ∧
      D.VanishesOnStab (D.sec w') := by
  obtain ⟨w', h1, h2⟩ := D.exists_gaugeOp_eq hU hR hp (D.finitePart_eq_zero.1 hx).2
  refine ⟨w', ?_, h1, h2⟩
  rw [kerOp_apply, ← h1, D.exists_leftInverse_incE.choose_spec]

theorem finitePart_kerOp {p : D.ParSp 0} (hp : p ∈ D.fillDom) {x : D.ParSp 0} (hx : D.finitePart x = 0) :
    D.finitePart (D.kerOp J p x) = 0 := by
  obtain ⟨w', h1, -, h3⟩ := D.kerOp_eq hU hR hp hx
  rw [h1]; exact D.finitePart_eq_zero.2 ⟨rfl, h3⟩

theorem kerOp_sq {p : D.ParSp 0} (hp : p ∈ D.fillDom) {x : D.ParSp 0} (hx : D.finitePart x = 0) :
    D.kerOp J p (D.kerOp J p x) = -x := by
  obtain ⟨w', h1, h2, h3⟩ := D.kerOp_eq hU hR hp hx
  have h4 : D.kerOp J p (D.etaInc w') = D.etaInc (-x.2.2) := by
    rw [kerOp_apply]
    change D.etaInc (D.exists_leftInverse_incE.choose (D.gaugeOp J p (D.incE w'))) = _
    rw [h2, D.gaugeOp_sq hU hR hp, ← map_neg, D.exists_leftInverse_incE.choose_spec]
  rw [h1, h4, map_neg, ← (D.finitePart_eq_zero.1 hx).1]

/-- The finite-dimensional part is complex linear. -/
theorem finitePart_tangentField {p : D.ParSp 0} (hp : p ∈ D.fillDom) (x : D.ParSp 0) :
    D.finitePart (D.tangentField J JW p x) = JW (D.finitePart x) := by
  rw [tangentField_apply, map_add, D.finitePart_kerOp hU hR hp (D.finitePart_sub x),
    D.exists_rightInverse_finitePart.choose_spec.1, zero_add]

theorem tangentField_sq (hW : JW * JW = -1) {p : D.ParSp 0} (hp : p ∈ D.fillDom) (x : D.ParSp 0) :
    D.tangentField J JW p (D.tangentField J JW p x) = -x := by
  have h0 := D.finitePart_sub x
  have h1 : D.tangentField J JW p x - D.exists_rightInverse_finitePart.choose (JW (D.finitePart x)) =
      D.kerOp J p (x - D.exists_rightInverse_finitePart.choose (D.finitePart x)) := by
    rw [tangentField_apply, add_sub_cancel_right]
  have h2 : ∀ w, JW (JW w) = -w := fun w => congrArg (fun T : Module.End ℝ _ => T w) hW
  rw [tangentField_apply _ _ _ (D.tangentField J JW p x), D.finitePart_tangentField hU JW hR hp, h1,
    D.kerOp_sq hU hR hp h0, h2, map_neg]
  abel

/-- **The complex structures `J_p` depend continuously on `p` in the operator norm.** -/
theorem continuousOn_tangentField : ContinuousOn (D.tangentField J JW) D.fillDom := by
  have h := D.continuousOn_gaugeOp hU hR
  exact ((continuousOn_const.clm_comp (continuousOn_const.clm_comp (h.clm_comp continuousOn_const))).clm_comp
    continuousOn_const).add continuousOn_const

omit hU hR [IsEmpty α.dom.nodes] in
lemma etaInc_mem_level {k : ℕ} {w : D.Eu 0} (hw : w ∈ range (D.Eu.toBase k)) :
    D.etaInc w ∈ range (D.ParSp.toBase k) := by
  obtain ⟨y, rfl⟩ := hw
  refine ⟨((0, (0, y)) : D.ParSp k), ?_⟩
  rw [D.etaInc_apply]
  refine (parDom_toBase k _).trans (Prod.ext rfl ?_)
  exact (ScBanach.prod_toBase _ _ k _).trans (Prod.ext (map_zero _) rfl)

/-- **At the smooth points `J_p` is an sc-operator.** -/
theorem isScOperator_tangentField {p : D.ParSp 0} (hp : p ∈ D.fillDom) (hs : p ∈ D.ParSp.smooth) :
    IsScOperator (D.tangentField J JW p) := by
  obtain ⟨hσ, hσs⟩ := D.exists_rightInverse_finitePart.choose_spec
  refine isScOperator_of_mapsTo fun k v => ?_
  set x := D.ParSp.toBase k v
  set σ := D.exists_rightInverse_finitePart.choose
  have h1 : ∀ w, σ w ∈ range (D.ParSp.toBase k) := fun w => D.ParSp.mem_smooth_iff.1 (hσs w) k
  have h2 : D.kerOp J p (x - σ (D.finitePart x)) ∈ range (D.ParSp.toBase k) := by
    obtain ⟨y, hy⟩ := h1 (D.finitePart x)
    obtain ⟨w', e1, e2, -⟩ := D.kerOp_eq hU hR hp (D.finitePart_sub x)
    rw [e1]
    refine D.etaInc_mem_level (D.mem_level_of_incE ?_)
    rw [e2, D.centre.mem_sections_level]
    have h3 : (x - σ (D.finitePart x)).2.2 ∈ range (D.Eu.toBase k) :=
      ⟨(v - y).2.2, by rw [← toBase_eta, map_sub, hy]⟩
    have h4 := secClass_conj D.centre (D.isCoreSection_secOf hU hR hp hs)
      (D.centre.mem_sections_level.1 (D.isScOperator_incE_mem h3))
    convert h4 using 1
    exact funext fun y => D.isGaugeOp_gaugeOp hU hR hp _ y
  obtain ⟨y₁, h3⟩ := h2
  obtain ⟨y₂, h4⟩ := h1 (JW (D.finitePart x))
  exact ⟨y₁ + y₂, by rw [map_add, h3, h4, tangentField_apply]⟩

/-- **The linearizations at the smooth points near a map on a surface without nodes are complex linear up to
sc⁺-operators**, for `J_p` and `J ∘ ·`. -/
theorem exists_scPlus_tangentField {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom)
    (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth) :
    ∃ S : ScPlus D.ParSp (D.Fu J), ∀ v, S.toScOperator 0 v = scDeriv D.fillDom (fill hβ hU) z v +
      D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom (fill hβ hU) z
        (D.tangentField J JW (D.ParSp.toBase 1 z) v)) := by
  set p := D.ParSp.toBase 1 z with hpdef
  have hL := isScOperator_scDeriv_of_smooth (isScSmooth_fill hβ hU).isSc1 hz hs
  obtain ⟨B, -, hB⟩ := D.exists_etaFamily hβ hU hz
  have hB' := hB.self_of_nhds
  have hcore := D.isCoreSection_secOf hU hR hz hs
  obtain ⟨S, hS⟩ := exists_scPlus_conj_of_read D.finitePart D.surjective_finitePart hL.toScOperator
    (D.isScOperator_tangentField hU JW hR hz hs) (D.centre.jForm (D.isMatched_JJ J)) fun k x hx hk => by
      obtain ⟨e, hv⟩ := D.finitePart_eq_zero.1 hx
      obtain ⟨w', e1, e2, -⟩ := D.kerOp_eq hU hR hz hx
      have e3 : scDeriv D.fillDom (fill hβ hU) z x = B z (D.incE x.2.2) :=
        (congrArg (scDeriv D.fillDom (fill hβ hU) z) e).trans (hB' _).1
      rw [hL.toScOperator_zero, D.tangentField_of_ker JW _ hx, e1, (hB' w').1, e2, e3]
      obtain ⟨y, hy⟩ := hk
      have h3 : x.2.2 ∈ range (D.Eu.toBase k) := ⟨y.2.2, by rw [← toBase_eta, hy]⟩
      have h4 := formClass_crDer_add_conj D.centre (J := J) (κ := D.strAt p)
        (fun x hx => (notMem_nodalPts_of_isEmpty x hx).elim)
        (D.isUnit_deltaMap (D.v_mem_of_fillDom hz)) hcore
        (D.centre.mem_sections_level.1 (D.isScOperator_incE_mem h3))
      refine D.centre.mem_forms_level.2 ?_
      rw [show 2 + (k + 1) = 3 + k by omega]
      convert h4 using 1
      funext y
      rw [map_add, Pi.add_apply, D.centre.form_jForm]
      refine congrArg₂ (· + ·) (congrFun ((hB' x.2.2).2 _) y) (congrArg (ContinuousLinearMap.comp (J.J (α.u y))) ?_)
      refine (congrFun ((hB' x.2.2).2 _) y).trans ?_
      refine congrArg (fun η => crDer α.u J D.L (D.strAt p) (D.secOf p) η y) (funext fun y => ?_)
      exact D.isGaugeOp_gaugeOp hU hR hz _ y
  refine ⟨S, fun v => (hS v).trans ?_⟩
  rw [hL.toScOperator_zero]

end Field

end GoodData

end GWMemoir.General
