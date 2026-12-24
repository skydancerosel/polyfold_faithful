import GWMemoir.General.JFamilyComplexFields

/-!
# The linearizations of the Cauchy–Riemann section for `J'`, carried to the bundle for `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, the paragraph after Remark 1.13
(pp. 9–10), and Appendix 5.11.

Let `A` be a field of complex isomorphisms from `(TQ, J')` to `(TQ, J)`.  Over the maps on surfaces without nodes the section
`A ∘ ∂̄_{J'}` of the bundle for `J` has the principal part `G(p)(y) = C(u(y), η(y)) ∘ f̂'(p)(y)`, where `f̂'` is the principal part of the
Cauchy–Riemann section for `J'` and `C = Γ_J⁻¹ ∘ A ∘ Γ_{J'}`.  Its linearizations are complex linear up to sc⁺-operators for the complex
structures of the tangent spaces given by `J'` and for `J ∘ ·`.

## Main results

* `GoodData.IsTransported`: the principal part `G` of the section `A ∘ ∂̄_{J'}`;
* **`GoodData.IsTransported.formOf_scDeriv_eta`**: the derivative of `G` in the direction of a section `η`:
  `C ∘ D_η f̂' + (D_w C η) ∘ f̂'`;
* **`GoodData.IsTransported.exists_scPlus`**: `DG(p) + J DG(p) J'_p` is an sc⁺-operator at the smooth points `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J' J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU' : D.IsShort J') (A : ComplexIso J' J)

/-- **The principal part of the section `A ∘ ∂̄_{J'}`** of the bundle for `J`, over the maps on surfaces without nodes. -/
structure IsTransported (G : D.ParSp 0 → D.Fu J 0) : Prop where
  sc1 : IsSc1 D.fillDom G
  form : ∀ p ∈ D.fillDom, ∀ y, D.formOf J (G p) y =
    (transField A D.L (vecAt α.u (D.secOf p) y)).comp (D.formOf J' (fill hβ hU' p) y)

namespace IsTransported

variable {D hβ hU' A} {G : D.ParSp 0 → D.Fu J 0} (hG : D.IsTransported hβ hU' A G) [IsEmpty α.dom.nodes] (hU : D.IsShort J)
  (hR : D.IsWithinExpRadius)

omit [IsEmpty α.dom.nodes] in
include hU hR in
private lemma mem_units {p : D.ParSp 0} (hp : p ∈ D.fillDom) (y : α.dom.S) :
    vecAt α.u (D.secOf p) y ∈ transportUnits D.L J := by
  have h := D.units_secOf hU hR hp y ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at h
  exact h.1

include hG hU hR in
private lemma formOf_scDeriv_eta_one {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (w : D.Eu 1) (y : α.dom.S) :
    D.formOf J (scDeriv D.fillDom G z (D.etaInc (D.Eu.toBase 1 w))) y =
      (transField A D.L (vecAt α.u (D.secOf (D.ParSp.toBase 1 z)) y)).comp
        (D.formOf J' (scDeriv D.fillDom (fill hβ hU') z (D.etaInc (D.Eu.toBase 1 w))) y) +
      (fibreDeriv (transField A D.L) (α.u y) (D.secOf (D.ParSp.toBase 1 z) y) (D.sec (D.Eu.toBase 1 w) y)).comp
        (D.formOf J' (fill hβ hU' (D.ParSp.toBase 1 z)) y) := by
  set p := D.ParSp.toBase 1 z with hp
  have ek : ∀ t : ℝ, D.ParSp.toBase 1 (z + t • ((0, (0, w)) : D.ParSp 1)) = p + t • D.etaInc (D.Eu.toBase 1 w) := fun t => by
    rw [map_add, map_smul]; congr 1
  have h3 := hasDerivAt_line (p1ncd_hasFDerivAt D.isOpen_fillDom hG.sc1 hz) ((0, (0, w)) : D.ParSp 1)
  have h3' := hasDerivAt_line (p1ncd_hasFDerivAt D.isOpen_fillDom (isScSmooth_fill hβ hU').isSc1 hz) ((0, (0, w)) : D.ParSp 1)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, p + t • D.etaInc (D.Eu.toBase 1 w) ∈ D.fillDom := by
    have hc : Continuous fun t : ℝ => p + t • D.etaInc (D.Eu.toBase 1 w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact D.isOpen_fillDom.mem_nhds hz)
  let ev : ∀ J : AlmostComplexStructure E Q, D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E) := fun J =>
    ⟨(LinearMap.proj y : Form E α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
  have h4 := (ev J).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have h4' := (ev J').hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3'
  have e2 : ∀ t : ℝ, D.secOf (p + t • D.etaInc (D.Eu.toBase 1 w)) = D.secOf p + t • D.sec (D.Eu.toBase 1 w) := fun t => by
    change D.sec (p.2.2 + t • (D.Eu.toBase 1 w)) = _
    rw [sec, sec, map_add, map_add, map_smul, map_smul]; rfl
  -- the derivative of `C`
  have h5 := (isSmoothField_transField A D.L).hasFDerivAt (mem_units hU hR hz y)
  have h6 : HasDerivAt (fun t : ℝ => (D.secOf p y : E) + t • (D.sec (D.Eu.toBase 1 w) y : E)) (D.sec (D.Eu.toBase 1 w) y : E) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (D.sec (D.Eu.toBase 1 w) y : E)).const_add (D.secOf p y : E)
    rwa [one_smul] at this
  have e0 : (D.secOf p y : E) + (0 : ℝ) • (D.sec (D.Eu.toBase 1 w) y : E) = D.secOf p y := by
    rw [zero_smul, add_zero]
  have h7 : HasDerivAt (fun t : ℝ => transField A D.L ⟨α.u y, (D.secOf p y : E) + t • (D.sec (D.Eu.toBase 1 w) y : E)⟩)
      (fibreDeriv (transField A D.L) (α.u y) (D.secOf p y) (D.sec (D.Eu.toBase 1 w) y)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := fun w : E => transField A D.L (⟨α.u y, w⟩ : TangentBundle 𝓘(ℝ, E) Q)) ?_ h6
    rw [e0]; exact h5
  have h8 := h7.clm_comp h4'
  refine (h4.unique (h8.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [hev] with t ht
    change D.formOf J (G (D.ParSp.toBase 1 (z + t • ((0, (0, w)) : D.ParSp 1)))) y =
      (transField A D.L ⟨α.u y, (D.secOf p y : E) + t • (D.sec (D.Eu.toBase 1 w) y : E)⟩).comp
        (D.formOf J' (fill hβ hU' (D.ParSp.toBase 1 (z + t • ((0, (0, w)) : D.ParSp 1)))) y)
    rw [ek t, hG.form _ ht, e2 t]
    rfl
  · rw [add_comm]
    have a1 : D.ParSp.toBase 1 (z + (0 : ℝ) • ((0, (0, w)) : D.ParSp 1)) = p := by rw [zero_smul, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun v : E => (transField A D.L (⟨α.u y, v⟩ : TangentBundle 𝓘(ℝ, E) Q)).comp
        (D.formOf J' (scDeriv D.fillDom (fill hβ hU') z (D.etaInc (D.Eu.toBase 1 w))) y)) e0
    · exact congrArg (fun q => (fibreDeriv (transField A D.L) (α.u y) (D.secOf p y) (D.sec (D.Eu.toBase 1 w) y)).comp
        (D.formOf J' (fill hβ hU' q) y)) a1

include hG hU hR in
/-- **The derivative of `G` in the direction of a section.** -/
theorem formOf_scDeriv_eta {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (w : D.Eu 0) (y : α.dom.S) :
    D.formOf J (scDeriv D.fillDom G z (D.etaInc w)) y =
      (transField A D.L (vecAt α.u (D.secOf (D.ParSp.toBase 1 z)) y)).comp
        (D.formOf J' (scDeriv D.fillDom (fill hβ hU') z (D.etaInc w)) y) +
      (fibreDeriv (transField A D.L) (α.u y) (D.secOf (D.ParSp.toBase 1 z) y) (D.sec w y)).comp
        (D.formOf J' (fill hβ hU' (D.ParSp.toBase 1 z)) y) := by
  have hd : DenseRange (D.Eu.toBase 1) := D.Eu.denseRange_inclK 0 1
  have c1 : ∀ J : AlmostComplexStructure E Q, Continuous fun v : D.Fu J 0 => D.formOf J v y := fun J => D.centre.continuous_form y
  have c2 : Continuous fun w : D.Eu 0 => (D.sec w y : E) := (D.centre.continuous_sec y).comp D.incE.continuous
  refine congrFun (hd.equalizer
    ((c1 J).comp ((scDeriv D.fillDom G z).continuous.comp D.etaInc.continuous))
    ((continuous_const.clm_comp ((c1 J').comp ((scDeriv D.fillDom (fill hβ hU') z).continuous.comp D.etaInc.continuous))).add
      (((fibreDeriv (transField A D.L) (α.u y) (D.secOf (D.ParSp.toBase 1 z) y)).continuous.comp c2).clm_comp continuous_const))
    (funext fun k => ?_)) w
  exact hG.formOf_scDeriv_eta_one hU hR hz k y

/-! ## The complex linear part -/

variable (JW : Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues))

include hG hU hR in
/-- **The linearizations of `A ∘ ∂̄_{J'}` at the smooth points are complex linear up to sc⁺-operators.** -/
theorem exists_scPlus {z : D.ParSp 1} (hz : D.ParSp.toBase 1 z ∈ D.fillDom) (hs : D.ParSp.toBase 1 z ∈ D.ParSp.smooth) :
    ∃ S : ScPlus D.ParSp (D.Fu J), ∀ v, S.toScOperator 0 v = scDeriv D.fillDom G z v +
      D.centre.jForm (D.isMatched_JJ J) 0 (scDeriv D.fillDom G z (D.tangentField J' JW (D.ParSp.toBase 1 z) v)) := by
  set p := D.ParSp.toBase 1 z with hpdef
  have hnn : ∀ y, y ∉ nodalPts α.dom := fun y => notMem_nodalPts_of_isEmpty y
  have hL := isScOperator_scDeriv_of_smooth hG.sc1 hz hs
  have hO := mem_units hU hR hz
  obtain ⟨S', hS'⟩ := D.exists_scPlus_tangentField hβ hU' JW hR hz hs
  obtain ⟨S, hS⟩ := exists_scPlus_conj_of_read D.finitePart D.surjective_finitePart hL.toScOperator
    (D.isScOperator_tangentField hU' JW hR hz hs) (D.centre.jForm (D.isMatched_JJ J)) fun k x hx hk => by
      obtain ⟨e, -⟩ := D.finitePart_eq_zero.1 hx
      obtain ⟨w', e1, -, -⟩ := D.kerOp_eq hU' hR hz hx
      have e2 : D.tangentField J' JW p x = D.etaInc w' := (D.tangentField_of_ker JW _ hx).trans e1
      -- the classes
      have hm : 3 ≤ 3 + k := Nat.le_add_right 3 k
      have hu : MapClass (E := E) (3 + k) 0 α.u := (D.centre.mapClass (n := k)).mono le_rfl le_rfl (D.centre.nonneg k)
      have hsec : ∀ q : D.ParSp 0, q ∈ range (D.ParSp.toBase k) → SecClass (3 + k) 0 α.u (D.secOf q) := by
        rintro _ ⟨q, rfl⟩
        exact (secClass_secOf_toBase q).mono le_rfl le_rfl (D.centre.nonneg k)
      have hp1 := hsec p (D.ParSp.mem_smooth_iff.1 hs k)
      obtain ⟨xk, hxk⟩ := hk
      have hx1 := hsec x ⟨xk, hxk⟩
      have hx2 : SecClass (3 + k) 0 α.u (D.sec w') := by
        have h := hsec (D.tangentField J' JW p x) (by
          obtain ⟨T, hT⟩ := D.isScOperator_tangentField hU' JW hR hz hs k
          exact ⟨T xk, by rw [hT, hxk]⟩)
        rw [e2] at h; exact h
      have hξ : FormClass α.u (3 + k) (δ (k + 1)) (D.formOf J' (fill hβ hU' p)) := by
        have h1 : fill hβ hU' p ∈ range ((D.Fu J').toBase (k + 1)) := by
          obtain ⟨q, hq⟩ := D.ParSp.mem_smooth_iff.1 hs (k + 1)
          have h2 := (isScSmooth_fill hβ hU').isSc1.isSc0.toBase_levelMap (m := k + 1) (x := q) (by change D.ParSp.toBase (k + 1) q ∈ D.fillDom; rw [hq]; exact hz)
          rw [hq] at h2
          exact ⟨_, h2⟩
        have h2 := D.centre.mem_forms_level.1 h1
        rwa [show 2 + (k + 1) = 3 + k by omega] at h2
      -- the three terms
      have t1 : FormClass α.u (3 + k) (δ (k + 1)) (compForm (fun y => transField A D.L (vecAt α.u (D.secOf p) y))
          (D.formOf J' (S'.toScOperator 0 x))) := by
        have h1 : S'.toScOperator 0 x ∈ range ((D.Fu J').toBase (k + 1)) := by
          exact S'.toScOperator_mem_range_toBase_succ ⟨xk, hxk⟩
        have h2 := D.centre.mem_forms_level.1 h1
        rw [show 2 + (k + 1) = 3 + k by omega] at h2
        exact formClass_bundleMap (IsComplexAlong.of J' hm hu) (by omega) le_rfl
          ((isSmoothField_transField A D.L).isBundleMap hm hu hp1 hO)
          (fun y hy => (D.isForm_formOf J' (S'.toScOperator 0 x)).anti y hy) h2
      have t2 := (isSmoothField_transField A D.L).formClass_deriv (isSmoothField_J_transField A D.L) (δ' := δ (k + 1)) hm hu
        hp1 hO hx1 hx2 hξ
      -- the form of `DG x + J DG J'_p x`
      have key : D.formOf J (hL.toScOperator 0 x + D.centre.jForm (D.isMatched_JJ J) 0
          (hL.toScOperator 0 (D.tangentField J' JW p x))) =
          compForm (fun y => transField A D.L (vecAt α.u (D.secOf p) y)) (D.formOf J' (S'.toScOperator 0 x)) +
          ((fun y => (fibreDeriv (transField A D.L) (α.u y) (D.secOf p y) (D.secOf x y)).comp (D.formOf J' (fill hβ hU' p) y)) +
            fun y => (fibreDeriv (fun x => (J.J x.proj).comp (transField A D.L x)) (α.u y) (D.secOf p y) (D.sec w' y)).comp
              (D.formOf J' (fill hβ hU' p) y)) := by
        rw [hL.toScOperator_zero, e2, hS' x, e2]
        have g1 := hG.formOf_scDeriv_eta hU hR hz x.2.2
        rw [← e] at g1
        have g2 := hG.formOf_scDeriv_eta hU hR hz w'
        have g3 := D.centre.form_jForm (D.isMatched_JJ J) (scDeriv D.fillDom G z (D.etaInc w'))
        have g4 := D.centre.form_jForm (D.isMatched_JJ J') (scDeriv D.fillDom (fill hβ hU') z (D.etaInc w'))
        rw [map_add, map_add]
        funext y; ext v
        have h1 := congrArg (fun T : E2 →L[ℝ] E => T v) (g1 y)
        have h2 := congrArg (fun T : E2 →L[ℝ] E => J.J (α.u y) (T v)) (g2 y)
        have h3 := congrArg (fun T : E2 →L[ℝ] E => T v) (g3 y)
        have h4 := congrArg (fun T : E2 →L[ℝ] E => T v) (g4 y)
        have h5 := transField_comm (A := A) (hO y) (D.formOf J' (scDeriv D.fillDom (fill hβ hU') z (D.etaInc w')) y v)
        have h6 := fibreDeriv_J_transField A D.L (hO y) (D.sec w' y) (D.formOf J' (fill hβ hU' p) y v)
        change D.formOf J (scDeriv D.fillDom G z x) y v + D.centre.form (D.JJ J) _ y v = transField A D.L _
          (D.formOf J' (scDeriv D.fillDom (fill hβ hU') z x) y v + D.centre.form (D.JJ J') _ y v) +
          (fibreDeriv (transField A D.L) (α.u y) (D.secOf p y) (D.secOf x y) (D.formOf J' (fill hβ hU' p) y v) +
            fibreDeriv (fun x => (J.J x.proj).comp (transField A D.L x)) (α.u y) (D.secOf p y) (D.sec w' y)
              (D.formOf J' (fill hβ hU' p) y v))
        refine (congrArg₂ (· + ·) h1 (h3.trans h2)).trans ?_
        refine Eq.trans ?_ (congrArg₂ (· + ·) (((map_add _ _ _).trans (congrArg₂ (· + ·) rfl
          ((congrArg _ h4).trans h5))).symm) (congrArg₂ (· + ·) rfl h6.symm))
        refine (congrArg₂ (· + ·) rfl (map_add (J.J (α.u y)) _ _)).trans ?_
        exact add_add_add_comm _ _ _ _
      refine D.centre.mem_forms_level.2 ?_
      rw [show 2 + (k + 1) = 3 + k by omega]
      have hK := IsComplexAlong.of (X := α.dom) J hm hu
      have ht := (D.isForm_formOf J (hL.toScOperator 0 x + D.centre.jForm (D.isMatched_JJ J) 0
          (hL.toScOperator 0 (D.tangentField J' JW p x)))).anti
      refine (congrArg (FormClass α.u (3 + k) (δ (k + 1))) key).mpr ?_
      rw [key] at ht
      have a1 : ∀ y ∉ nodalPts α.dom, IsAntiAlong (fun z => J.J (α.u z)) (compForm (fun y => transField A D.L
          (vecAt α.u (D.secOf p) y)) (D.formOf J' (S'.toScOperator 0 x))) y := fun y hy v => by
        rw [compForm_apply, compForm_apply]
        refine (congrArg _ ((D.isForm_formOf J' (S'.toScOperator 0 x)).anti y hy v)).trans ?_
        rw [map_neg]
        exact congrArg Neg.neg (transField_comm (A := A) (hO y) _)
      have hδ : 0 ≤ δ (k + 1) := D.centre.nonneg (k + 1)
      have b1 := (mem_formsAlong (hK := hK) (hk := by omega) (hkm := le_rfl) (hδ := hδ)).2
        ⟨a1, fun y hy => (hnn y hy).elim, t1⟩
      have b2 := (mem_formsAlong (hK := hK) (hk := by omega) (hkm := le_rfl) (hδ := hδ)).2
        ⟨fun y hy v => by
          have h1 := ht y hy v
          have h2 := a1 y hy v
          simp only [Pi.add_apply, add_apply, map_add, neg_add] at h1 ⊢
          rw [h2] at h1
          exact add_left_cancel h1, fun y hy => (hnn y hy).elim, t2⟩
      exact ((mem_formsAlong hK (by omega) le_rfl).1 (Submodule.add_mem _ b1 b2)).2.2
  refine ⟨S, fun v => (hS v).trans ?_⟩
  rw [hL.toScOperator_zero]

end IsTransported

end GoodData

end GWMemoir.General
