import GWMemoir.General.CRSectionLifted

/-!
# The linearization of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2 and §4.4.

The filled section `f̂ : (a, v, η) ↦ f̂(a, v, η)` of `GWMemoir.General.FilledCRSection` is linearized at
`(0, 0, 0)`.  At `a = 0` there are no necks and `j(0) = j`, so that `f̂(0, 0, η)` is the section
`Γ[exp_u(η), u]⁻¹ ∘ ∂̄_J(exp_u(η))` of the surface `S`, whose derivative at `η = 0` is the linearized
Cauchy–Riemann operator `D_u η = ½ (∇η + J ∘ ∇η ∘ j) + B η`.

* `isFredholm_comp_of_finite_codim`: a Fredholm operator restricted to a subspace of finite codimension;
* `isScOperator_scDeriv_of_smooth`: the linearization of an sc-smooth map at a smooth point is an
  sc-operator;
* **`GoodData.scDeriv_fill_eta`**: `D₃ f̂(0, 0, 0) η = D_u η`, an operator of Cauchy–Riemann type;
* **`GoodData.etaOp_isScFredholm`**: `D₃ f̂(0, 0, 0) : E_u → F` is sc-Fredholm;
* **`GoodData.fillLin_isScFredholm`**: `D f̂(0, 0, 0) : ℂ^{#D} ⊕ E ⊕ E_u → F` is sc-Fredholm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Operators on subspaces of finite codimension -/

section Fredholm

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z]

open scoped LinearMap.FiniteRangeSetoid

variable {i : X →L[ℝ] Y} (hi : Injective i) (hc : IsClosed (range i))
  (hf : FiniteDimensional ℝ (Y ⧸ i.range))

include hi hc hf in
/-- An injection with closed range of finite codimension has a left inverse, which is an inverse modulo
operators of finite rank. -/
private lemma exists_leftInverse : ∃ r : Y →L[ℝ] X, (r : Y →ₗ[ℝ] X) ∘ₗ (i : X →ₗ[ℝ] Y) = .id ∧
    (i : X →ₗ[ℝ] Y) ∘ₗ (r : Y →ₗ[ℝ] X) ≈ .id := by
  have hc' : IsClosed (i.range : Set Y) := hc
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hc'
  set e := i.equivRange hi hc
  have h1 : ∀ x, e.symm (P (i x)) = x := fun x => by
    have : P (i x) = e x := hP ⟨i x, ⟨x, rfl⟩⟩
    rw [this, e.symm_apply_apply]
  refine ⟨(e.symm : i.range →L[ℝ] X).comp P, LinearMap.ext h1, ?_⟩
  refine LinearMap.FiniteRangeSetoid.equiv_of_eqOn_coFG (A := i.range) hf ?_
  rintro _ ⟨x, rfl⟩
  exact congrArg i (h1 x)

include hi hc hf in
/-- **A Fredholm operator composed with an injection of finite codimension** and closed range is
Fredholm. -/
theorem isFredholm_comp_of_finite_codim {T : Y →L[ℝ] Z} (hT : T.IsFredholm) :
    (T.comp i).IsFredholm := by
  obtain ⟨S, h1, h2⟩ := hT.exists_isQuasiInverse
  obtain ⟨r, h3, h4⟩ := exists_leftInverse hi hc hf
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := r.comp S) ⟨?_, ?_⟩
  · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (r : Y →ₗ[ℝ] X))
      (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (i : X →ₗ[ℝ] Y)) h1)
    rw [LinearMap.id_comp, h3] at k
    exact k
  · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (T : Y →ₗ[ℝ] Z))
      (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (S : Z →ₗ[ℝ] Y)) h4)
    rw [LinearMap.id_comp] at k
    exact Setoid.trans k h2

include hi hc hf in
/-- An operator whose restriction to a subspace of finite codimension is Fredholm is Fredholm. -/
theorem isFredholm_of_comp_finite_codim {T : Y →L[ℝ] Z} (hT : (T.comp i).IsFredholm) :
    T.IsFredholm := by
  obtain ⟨S, h1, h2⟩ := hT.exists_isQuasiInverse
  obtain ⟨r, h3, h4⟩ := exists_leftInverse hi hc hf
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := i.comp S) ⟨?_, h2⟩
  have k1 := LinearMap.FiniteRangeSetoid.equiv_comp_left
    (u' := (i : X →ₗ[ℝ] Y) ∘ₗ (S : Z →ₗ[ℝ] X) ∘ₗ (T : Y →ₗ[ℝ] Z)) (Setoid.symm h4)
  have k2 := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (i : X →ₗ[ℝ] Y))
    (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (r : Y →ₗ[ℝ] X)) h1)
  rw [LinearMap.comp_id] at k1
  rw [LinearMap.id_comp] at k2
  exact Setoid.trans k1 (Setoid.trans k2 h4)

end Fredholm

/-! ## 2. The linearization at a smooth point -/

/-- **The linearization of an sc-smooth map at a smooth point is an sc-operator.** -/
theorem isScOperator_scDeriv_of_smooth {V W : ScBanach} {U : Set (V 0)} {f : V 0 → W 0}
    (hf : IsSc1 U f) {x : V 1} (hxU : V.toBase 1 x ∈ U) (hxs : V.toBase 1 x ∈ V.smooth) :
    IsScOperator (scDeriv U f x) := by
  refine isScOperator_of_mapsTo fun m hm => ?_
  obtain ⟨xm, hxm⟩ := (V.mem_smooth_iff.1 hxs) (m + 1)
  have hxm' : V.shift.toBase m xm = x := by
    apply V.toBase_injective 1
    rw [← V.shift_toBase m xm, hxm]
  have hp : ((xm, hm) : V.tangent m) ∈ V.tangent.lvlSet (V.tangentSet U) m := by
    rw [ScBanach.mem_lvlSet_tangentSet, ScBanach.mem_lvlSet, hxm]; exact hxU
  obtain ⟨q, hq⟩ := hf.tangentMap_isSc0.mem_range m _ hp
  refine ⟨q.2, ?_⟩
  have h2 := congrArg Prod.snd hq
  rw [ScBanach.tangent_toBase, ScBanach.tangent_toBase] at h2
  refine h2.trans ?_
  change scDeriv U f (V.shift.toBase m xm) (V.toBase m hm) = _
  rw [hxm']

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α) {J : AlmostComplexStructure E Q}

private lemma finite_quotient_of_isCompl {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {K G : Submodule ℝ Y} (h : IsCompl K G) (hG : FiniteDimensional ℝ G) :
    FiniteDimensional ℝ (Y ⧸ K) :=
  Module.Finite.equiv (Submodule.quotientEquivOfIsCompl K G h).symm

/-! ## 3. The space `E_u` in `H^{3,δ₀}_c(S, u^*TQ)` -/

/-- The inclusion `E_u → H^{3,δ₀}_c(S, u^*TQ)` is an sc-operator. -/
lemma isScOperator_incE : IsScOperator D.incE := by
  refine isScOperator_of_mapsTo fun k v => ?_
  refine (ScBanach.ofSubspace_mem_range_toBase_iff (HolAtlas.sectionsDense D.centre.sep
    D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono)).2 ?_
  exact (ScBanach.ofSubspace_mem_range_toBase_iff D.constr_dense).1 ⟨v, rfl⟩

/-- An element of `E_u` which is on the level `k` of the section space is on the level `k` of `E_u`. -/
lemma mem_level_of_incE {k : ℕ} {w : D.Eu 0} (h : D.incE w ∈ range (D.centre.sections.toBase k)) :
    w ∈ range (D.Eu.toBase k) :=
  (ScBanach.ofSubspace_mem_range_toBase_iff D.constr_dense).2
    ((ScBanach.ofSubspace_mem_range_toBase_iff (HolAtlas.sectionsDense D.centre.sep
      D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono)).1 h)

lemma mem_range_incE {v : D.centre.sections 0} : v ∈ range D.incE ↔
    v.1 ∈ D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr :=
  ⟨by rintro ⟨w, rfl⟩; exact w.2, fun h => ⟨⟨v.1, h⟩, rfl⟩⟩

lemma isClosed_range_incE : IsClosed (range D.incE) := by
  have h : range D.incE = (fun v : D.centre.sections 0 => v.1) ⁻¹'
      (D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr : Set _) :=
    Set.ext fun v => D.mem_range_incE
  rw [h]
  exact (D.A.isClosed_constraintSpace δ D.centre.pos.le D.centre.mono D.constr).preimage
    continuous_subtype_val

/-- `E_u` has finite codimension in `H^{3,δ₀}_c(S, u^*TQ)`. -/
lemma finite_quotient_incE : FiniteDimensional ℝ (D.centre.sections 0 ⧸ D.incE.range) := by
  obtain ⟨K, G, h1, h2, -, h3⟩ := HolAtlas.constraints_splitting D.constr
    (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le
      D.centre.mono) α.continuous
  have h4 : D.incE.range = K := Submodule.ext fun v =>
    (D.mem_range_incE (v := v)).trans (h1 v).symm
  have h5 : IsCompl K G := by
    have := h3.2.2 0
    rwa [ScBanach.levelSub_zero, ScBanach.levelSub_zero] at this
  rw [h4]
  exact finite_quotient_of_isCompl h5 h2

/-! ## 4. The derivative in the direction of `η` -/

/-- The inclusion `η ↦ (0, 0, η)`. -/
def etaInc : D.Eu 0 →L[ℝ] D.ParSp 0 :=
  (ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ) ((D.Vsp.prod D.Eu) 0)).comp
    (ContinuousLinearMap.inr ℝ (D.Vsp 0) (D.Eu 0))

lemma etaInc_apply (w : D.Eu 0) : D.etaInc w = ((0, (0, w)) : D.ParSp 0) := rfl

lemma secOf_etaInc (w : D.Eu 0) : D.secOf (D.etaInc w) = D.sec w := rfl

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **`f̂(0, 0, εη) = Γ[exp_u(εη), u]⁻¹ ∘ ∂̄_J(exp_u(εη))`** off the nodal points. -/
theorem formOf_fill_etaInc {w : D.Eu 0} (ε : ℝ) (h : D.etaInc (ε • w) ∈ D.fillDom) {y : α.dom.S}
    (hy : y ∉ nodalPts α.dom) :
    D.formOf J (fill hβ hU (D.etaInc (ε • w))) y = crCurve α.u J D.L (D.sec w) y ε := by
  have h1 : D.strAt (D.etaInc (ε • w)) = α.dom.j := D.family.𝔡.j_zero
  have h2 : D.secOf (D.etaInc (ε • w)) = ε • D.sec w := by
    rw [secOf_etaInc, sec, sec, map_smul, map_smul]
  have h3 : (y : α.dom.S) ∈ D.A.glueCore (D.etaInc (ε • w)).1 := fun x hx => absurd rfl hx
  rw [formOf_fill hβ hU h, HolAtlas.filledCR_core h3, h1, h2]
  exact crSection_eq_crCurve hy rfl ε

/-- **`D₃ f̂(0, 0, 0) η = D_u η`**: the derivative of the filled section at `(0, 0, 0)` in the direction of
`η` is the linearized Cauchy–Riemann operator. -/
theorem scDeriv_fill_eta (w : D.Eu 0) :
    scDeriv D.fillDom (fill hβ hU) 0 (D.etaInc w) =
      (linearizedCR J D.L D.centre.smooth).op D.centre 0 (D.incE w) := by
  set T := (linearizedCR J D.L D.centre.smooth).op D.centre
  have hf : IsSc1 D.fillDom (fill hβ hU) := (isScSmooth_fill hβ hU).isSc1
  have hx : (0 : D.ParSp 1) ∈ D.ParSp.lvlSet D.fillDom 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_fillDom
  have hfd := p1ncd_hasFDerivAt D.isOpen_fillDom hf hx
  -- the points of level `1`
  have key : ∀ k : D.Eu 1, scDeriv D.fillDom (fill hβ hU) 0 (D.etaInc (D.Eu.toBase 1 k)) =
      T 0 (D.incE (D.Eu.toBase 1 k)) := fun k => by
    set w := D.Eu.toBase 1 k with hw
    have ek : ∀ t : ℝ, D.ParSp.toBase 1 (0 + t • ((0, (0, k)) : D.ParSp 1)) =
        D.etaInc (t • w) := fun t => by
      rw [zero_add, map_smul, map_smul]; congr 1
    have h3 := hasDerivAt_line hfd ((0, (0, k)) : D.ParSp 1)
    have e3 : ((scDeriv D.fillDom (fill hβ hU) 0).comp (D.ParSp.toBase 1))
        ((0, (0, k)) : D.ParSp 1) = scDeriv D.fillDom (fill hβ hU) 0 (D.etaInc w) := by
      have := ek 1
      rw [zero_add, one_smul, one_smul] at this
      rw [ContinuousLinearMap.comp_apply, this]
    rw [e3] at h3
    have hev : ∀ᶠ t : ℝ in 𝓝 0, D.etaInc (t • w) ∈ D.fillDom := by
      have hc : Continuous fun t : ℝ => D.etaInc (t • w) :=
        D.etaInc.continuous.comp (continuous_id.smul continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by
        rw [zero_smul, map_zero]; exact D.isOpen_fillDom.mem_nhds D.zero_mem_fillDom)
    refine D.centre.form_injective (JJ := D.JJ J) (funext fun y => ?_)
    refine Eq.trans ?_ (congrFun ((linearizedCR J D.L D.centre.smooth).op_spec D.centre
      (D.incE w)) y).symm
    by_cases hy : y ∈ nodalPts α.dom
    · exact ((D.isForm_formOf J _).node y hy).trans
        ((linearizedCR J D.L D.centre.smooth).node _ y hy).symm
    -- the value at `y`
    let ev : D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E) :=
      ⟨(LinearMap.proj y : Form E α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
    have h4 : HasDerivAt (fun t : ℝ => ev ((fill hβ hU ∘ D.ParSp.toBase 1)
        (0 + t • ((0, (0, k)) : D.ParSp 1)))) (ev (scDeriv D.fillDom (fill hβ hU) 0 (D.etaInc w))) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have h5 : HasDerivAt (crCurve α.u J D.L (D.sec w) y)
        (ev (scDeriv D.fillDom (fill hβ hU) 0 (D.etaInc w))) 0 := by
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [Function.comp_apply, ek t]
      exact (D.formOf_fill_etaInc hβ hU t ht hy).symm
    change ev _ = crLin J D.L α.u (D.sec w) y
    rw [crLin, if_neg hy, h5.deriv]
  have hd : DenseRange (D.Eu.toBase 1) := D.Eu.denseRange_inclK 0 1
  exact congrFun (hd.equalizer
    ((scDeriv D.fillDom (fill hβ hU) 0).continuous.comp D.etaInc.continuous)
    ((T 0).continuous.comp D.incE.continuous) (funext key)) w

/-! ## 5. The Fredholm property -/

variable (J) in
/-- **The operator `D_u : E_u → F`**. -/
def etaOp : ScOperator D.Eu (D.Fu J) :=
  ((linearizedCR J D.L D.centre.smooth).op D.centre).comp D.isScOperator_incE.toScOperator

lemma etaOp_apply (w : D.Eu 0) : D.etaOp J 0 w =
    (linearizedCR J D.L D.centre.smooth).op D.centre 0 (D.incE w) := by
  change (linearizedCR J D.L D.centre.smooth).op D.centre 0 (D.isScOperator_incE.toScOperator 0 w) = _
  rw [IsScOperator.toScOperator_zero]

/-- The form of `D_u η`. -/
theorem formOf_etaOp (w : D.Eu 0) :
    D.formOf J (D.etaOp J 0 w) = (linearizedCR J D.L D.centre.smooth).toFun (D.sec w) := by
  rw [etaOp_apply]; exact CROperator.op_spec _ _ _

lemma etaOp_isRegularizing : (D.etaOp J).IsRegularizing := fun k w hw => by
  rw [etaOp_apply] at hw
  exact D.mem_level_of_incE (((linearizedCR J D.L D.centre.smooth).isScFredholm_and_index
    D.centre).2.2 k _ hw)

/-- **The linearization of the filled section in the direction of `η` is sc-Fredholm.** -/
theorem etaOp_isScFredholm : IsScFredholm (D.etaOp J) := by
  refine isScFredholm_of_isRegularizing ?_ D.etaOp_isRegularizing
  have h : D.etaOp J 0 = ((linearizedCR J D.L D.centre.smooth).op D.centre 0).comp D.incE :=
    ContinuousLinearMap.ext D.etaOp_apply
  rw [h]
  exact isFredholm_comp_of_finite_codim D.incE_injective D.isClosed_range_incE D.finite_quotient_incE
    ((linearizedCR J D.L D.centre.smooth).isFredholm D.centre 0)

/-- The linearization `D f̂(0, 0, 0)` is an sc-operator. -/
theorem isScOperator_fillLin : IsScOperator (scDeriv D.fillDom (fill hβ hU) 0) :=
  isScOperator_scDeriv_of_smooth ((isScSmooth_fill hβ hU).isSc1)
    (by rw [map_zero]; exact D.zero_mem_fillDom) (by rw [map_zero]; exact Submodule.zero_mem _)

/-- **The linearization `D f̂(0, 0, 0) : ℂ^{#D} ⊕ E ⊕ E_u → F` of the filled section.** -/
def fillLin : ScOperator D.ParSp (D.Fu J) := (D.isScOperator_fillLin hβ hU).toScOperator

lemma fillLin_zero : D.fillLin hβ hU 0 = scDeriv D.fillDom (fill hβ hU) 0 :=
  IsScOperator.toScOperator_zero _

/-- `D f̂(0, 0, 0)(0, 0, η) = D_u η`. -/
theorem fillLin_etaInc (w : D.Eu 0) : D.fillLin hβ hU 0 (D.etaInc w) = D.etaOp J 0 w := by
  rw [fillLin_zero, scDeriv_fill_eta, etaOp_apply]

/-- **The linearization of the filled section at `(0, 0, 0)` is sc-Fredholm.** -/
theorem fillLin_isScFredholm : IsScFredholm (D.fillLin hβ hU) := by
  refine isScFredholm_of_isRegularizing ?_ fun k p hp => ?_
  · refine isFredholm_of_comp_finite_codim (i := D.etaInc) (fun a b h => ?_) ?_ ?_ ?_
    · exact congrArg (fun p : D.ParSp 0 => p.2.2) h
    · have h : range D.etaInc = {p : D.ParSp 0 | p.1 = 0 ∧ p.2.1 = 0} := by
        ext p
        exact ⟨by rintro ⟨w, rfl⟩; exact ⟨rfl, rfl⟩, fun h => ⟨p.2.2, Prod.ext h.1.symm
          (Prod.ext h.2.symm rfl)⟩⟩
      rw [h]
      exact (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
    · let q : D.ParSp 0 →ₗ[ℝ] (α.dom.nodes → ℂ) × D.Vsp 0 :=
        (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
      have h : D.etaInc.range = LinearMap.ker q := by
        ext p
        rw [LinearMap.mem_ker]
        exact ⟨by rintro ⟨w, rfl⟩; rfl, fun h => ⟨p.2.2, Prod.ext (congrArg Prod.fst h).symm
          (Prod.ext (congrArg Prod.snd h).symm rfl)⟩⟩
      rw [h]
      haveI : FiniteDimensional ℝ (D.Vsp 0) := inferInstanceAs (FiniteDimensional ℝ D.family.𝔡.E)
      exact Module.Finite.equiv (LinearMap.quotKerEquivRange q).symm
    · have h : (D.fillLin hβ hU 0).comp D.etaInc = D.etaOp J 0 :=
        ContinuousLinearMap.ext (D.fillLin_etaInc hβ hU)
      rw [h]
      obtain ⟨s⟩ := D.etaOp_isScFredholm (J := J)
      exact s.isFredholm 0
  · -- the finite-dimensional parameters are smooth points
    have h1 : ((p.1, (p.2.1, 0)) : D.ParSp 0) = D.ParSp.toBase k (p.1, (p.2.1, 0)) := by
      rw [parDom_toBase]
      refine Prod.ext rfl ?_
      rw [ScBanach.prod_toBase]
      exact Prod.ext (ScBanach.const_toBase _ k _).symm (map_zero _).symm
    have h2 : p = ((p.1, (p.2.1, 0)) : D.ParSp 0) + D.etaInc p.2.2 :=
      Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
    have h3 : D.etaOp J 0 p.2.2 ∈ range ((D.Fu J).toBase k) := by
      obtain ⟨y, hy⟩ := hp
      refine ⟨y - D.fillLin hβ hU k (p.1, (p.2.1, 0)), ?_⟩
      rw [map_sub, hy, ScOperator.toBase_comm, ← h1, ← D.fillLin_etaInc hβ hU, ← map_sub]
      congr 1
      exact sub_eq_of_eq_add' h2
    obtain ⟨z, hz⟩ := D.etaOp_isRegularizing k _ h3
    refine ⟨(p.1, (p.2.1, z)), ?_⟩
    rw [parDom_toBase]
    refine Prod.ext rfl ?_
    rw [ScBanach.prod_toBase]
    exact Prod.ext (ScBanach.const_toBase _ k _) hz

end GoodData

end GWMemoir.General
