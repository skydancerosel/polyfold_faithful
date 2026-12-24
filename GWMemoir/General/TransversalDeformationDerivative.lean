import GWMemoir.General.FilledCRSectionLinearization

/-!
# The derivative of the filled section in the direction of the deformation

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §4.2, §4.4 and Appendix 5.11.

Let `D` be good data at a `J`-holomorphic stable map `α = (S, j, M, D, u)`, on a surface of any genus which may
have nodes, and let `v ↦ j(v)` be the good deformation of `j`.  At `a = 0` nothing is glued, so that

  `f̂(0, v, 0) = ½ [Tu + J(u) ∘ Tu ∘ j(v)] ∘ δ(v)⁻¹`,  `δ(v) = ½ (id - j ∘ j(v))`,

the Cauchy–Riemann section of `u` on `(S, j(v))`.  The bracket vanishes at `v = 0`, and `δ(0) = id`.  Hence the
derivative at `v = 0` in the direction `e` is `½ J(u) ∘ Tu ∘ ∂_e j`; the derivative of `δ(v)⁻¹` does not contribute.
Together with `GoodData.scDeriv_fill_eta` this describes `D f̂(0, 0, 0)` on the space `0 ⊕ E ⊕ E_u`.

## Main results

* `hasDerivAt_crSection_str`: the derivative of the Cauchy–Riemann section at `η = 0` along a path of complex
  structures of `S`;
* `GoodData.formOf_fill_deformation`: the values `f̂(0, v, 0)`;
* **`GoodData.formOf_scDeriv_fill_deformation`**: `D₂ f̂(0, 0, 0) e = ½ J(u) ∘ Tu ∘ ∂_e j` off the nodal points;
* **`GoodData.formOf_scDeriv_fill_deformation_all`**: the same on all of `S`. The family is constant near the nodal
  points, so that both sides vanish there.

Here `∂_e j` is the field `KSfield 𝔡.j _ e ∈ Ω^{0,1}(S, j)` of the good deformation, whose class in `H¹(S, j, M ∪ Σ ∪ |D|)`
is the Kodaira differential; `Σ` is the stabilization.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The Cauchy–Riemann section along a path of complex structures -/

section Path

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {J : AlmostComplexStructure E Q}
  {L : LocalAddition E Q}

/-- The section at `η = 0`: `½ [Tu + J(u) ∘ Tu ∘ j'] ∘ δ⁻¹`. -/
lemma crSection_zero_off {j' : AlmostComplexStructure E2 X.S} {y : X.S} (hy : y ∉ nodalPts X) :
    crSection u J L j' 0 y = (dbarStr J j' u y).comp (Ring.inverse (deltaMap X j' y)) := by
  have h1 : L.transport J (u y) ((0 : Section E X) y) = 1 := L.transport_zero J (u y)
  rw [crSection_off hy, h1, Ring.inverse_one, expMap_zero]
  rfl

/-- **The derivative of the Cauchy–Riemann section at `η = 0` along a path `κ(t)` of complex structures** with
`κ(0) = j` and the velocity `A` at the point `y`, if `∂̄_J u = 0` at `y`: it is `½ J(u) ∘ Tu ∘ A`. -/
theorem hasDerivAt_crSection_str {κ : ℝ → AlmostComplexStructure E2 X.S} {y : X.S} {A : E2 →L[ℝ] E2}
    (hy : y ∉ nodalPts X) (h0 : (κ 0).J y = X.j.J y) (hκ : HasDerivAt (fun t => (κ t).J y) A 0)
    (hu : X.dbar J u y = 0) :
    HasDerivAt (fun t => crSection u J L (κ t) 0 y)
      ((1 / 2 : ℝ) • (J.J (u y)).comp ((dAt u y : E2 →L[ℝ] E).comp A)) 0 := by
  -- the bracket
  have h1 : HasDerivAt (fun t => dbarStr J (κ t) u y)
      ((1 / 2 : ℝ) • (J.J (u y)).comp ((dAt u y : E2 →L[ℝ] E).comp A)) 0 := by
    have h2 := (ContinuousLinearMap.compL ℝ E2 E E (J.J (u y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((ContinuousLinearMap.compL ℝ E2 E2 E (dAt u y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hκ)
    exact (h2.const_add (dAt u y : E2 →L[ℝ] E)).const_smul (1 / 2 : ℝ)
  have h3 : dbarStr J (κ 0) u y = 0 := by
    rw [dbarStr, h0]; exact hu
  -- the factor `δ⁻¹`
  have h4 : HasDerivAt (fun t => deltaMap X (κ t) y) (-((1 / 2 : ℝ) • (X.j.J y).comp A)) 0 := by
    have h5 := (ContinuousLinearMap.compL ℝ E2 E2 E2 (X.j.J y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hκ
    have h6 := (h5.const_sub (1 : E2 →L[ℝ] E2)).const_smul (1 / 2 : ℝ)
    rw [smul_neg] at h6
    exact h6
  have h7 : deltaMap X (κ 0) y = 1 := deltaMap_eq_one h0
  have h8 : DifferentiableAt ℝ (fun t => Ring.inverse (deltaMap X (κ t) y)) 0 := by
    have h9 : DifferentiableAt ℝ (Ring.inverse : (E2 →L[ℝ] E2) → E2 →L[ℝ] E2) (deltaMap X (κ 0) y) := by
      rw [h7]
      exact (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E2 →L[ℝ] E2)ˣ)).differentiableAt
    exact DifferentiableAt.comp (0 : ℝ) h9 h4.differentiableAt
  have h10 := h1.clm_comp h8.hasDerivAt
  rw [h3, h7, Ring.inverse_one, ContinuousLinearMap.zero_comp, add_zero] at h10
  exact h10.congr_of_eventuallyEq (Eventually.of_forall fun t => crSection_zero_off hy)

end Path

/-! ## 2. The filled section -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **`f̂(0, v, 0) = ½ [Tu + J(u) ∘ Tu ∘ j(v)] ∘ δ(v)⁻¹`**, the Cauchy–Riemann section of `u` for the
structure `j(v)`. -/
theorem formOf_fill_deformation {v : D.family.𝔡.E} (h : ((0, (v, 0)) : D.ParSp 0) ∈ D.fillDom)
    (y : α.dom.S) :
    D.formOf J (fill hβ hU ((0, (v, 0)) : D.ParSp 0)) y = crSection α.u J D.L (D.family.𝔡.j v) 0 y := by
  have h1 : D.secOf ((0, (v, 0)) : D.ParSp 0) = 0 := by
    change D.sec 0 = 0
    rw [sec, map_zero, map_zero]
  have h3 : (y : α.dom.S) ∈ D.A.glueCore ((0, (v, 0)) : D.ParSp 0).1 := fun x hx => absurd rfl hx
  rw [formOf_fill hβ hU h, HolAtlas.filledCR_core h3, h1]
  rfl

/-- **The derivative of the filled section at `(0, 0, 0)` in the direction `e` of the deformation** is
`½ J(u) ∘ Tu ∘ ∂_e j` off the nodal points, for a `J`-holomorphic map `u`. -/
theorem formOf_scDeriv_fill_deformation (hu : α.IsHolomorphic J) (e : D.family.𝔡.E) (y : α.dom.S)
    (hy : y ∉ nodalPts α.dom) :
    D.formOf J (scDeriv D.fillDom (fill hβ hU) 0 ((0, (e, 0)) : D.ParSp 0)) y =
      (1 / 2 : ℝ) • (J.J (α.u y)).comp ((dAt α.u y : E2 →L[ℝ] E).comp
        ((KSfield D.family.𝔡.j (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) e).val y)) := by
  have hf : IsSc1 D.fillDom (fill hβ hU) := (isScSmooth_fill hβ hU).isSc1
  have hx : (0 : D.ParSp 1) ∈ D.ParSp.lvlSet D.fillDom 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_fillDom
  have hfd := p1ncd_hasFDerivAt D.isOpen_fillDom hf hx
  -- the direction is a point of level `1`
  have e1 : ∀ v : D.family.𝔡.E, D.ParSp.toBase 1 ((0, (v, 0)) : D.ParSp 1) = ((0, (v, 0)) : D.ParSp 0) :=
    fun v => by
      rw [parDom_toBase]
      refine Prod.ext rfl ?_
      rw [ScBanach.prod_toBase]
      exact Prod.ext (ScBanach.const_toBase _ 1 _) (map_zero _)
  have e2 : ∀ t : ℝ, (0 : D.ParSp 1) + t • ((0, (e, 0)) : D.ParSp 1) = ((0, (t • e, 0)) : D.ParSp 1) :=
    fun t => by
      rw [zero_add]
      exact Prod.ext (smul_zero t) (Prod.ext rfl (smul_zero t))
  have h3 := hasDerivAt_line hfd ((0, (e, 0)) : D.ParSp 1)
  rw [ContinuousLinearMap.comp_apply, e1] at h3
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ((0, (t • e, 0)) : D.ParSp 0) ∈ D.fillDom := by
    have hc : Continuous fun t : ℝ => ((0, (t • e, 0)) : D.ParSp 0) :=
      continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const)
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul]; exact D.isOpen_fillDom.mem_nhds D.zero_mem_fillDom
  -- the value at `y`
  let ev : D.Fu J 0 →L[ℝ] (E2 →L[ℝ] E) :=
    ⟨(LinearMap.proj y : Form E α.dom →ₗ[ℝ] _).comp (D.formOf J), D.centre.continuous_form y⟩
  have h4 := ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  -- the path `j(te)`
  have h5 : HasDerivAt (fun t : ℝ => (D.family.𝔡.j (t • e)).J y)
      ((KSfield D.family.𝔡.j (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) e).val y) 0 := by
    have h6 : HasFDerivAt (fun v => (D.family.𝔡.j v).J y)
        (fderiv ℝ (fun v => (D.family.𝔡.j v).J y) 0) 0 :=
      ((SmoothFamilyAt.contDiffAt (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) y).differentiableAt
        (by simp)).hasFDerivAt
    have h7 := hasDerivAt_line h6 e
    simp only [zero_add] at h7
    exact h7
  have h8 : (D.family.𝔡.j ((0 : ℝ) • e)).J y = α.dom.j.J y := by
    rw [zero_smul]; exact congrArg (fun k => k.J y) D.family.𝔡.j_zero
  have h9 := hasDerivAt_crSection_str (J := J) (L := D.L) (u := α.u) hy h8 h5 (hu y)
  refine (h4.congr_of_eventuallyEq ?_).unique h9
  filter_upwards [hev] with t ht
  rw [Function.comp_apply, Function.comp_apply, e2, e1]
  exact (D.formOf_fill_deformation hβ hU ht y).symm

/-- The field `∂_e j` vanishes at the nodal points, as the family `j(v)` is constant near them. -/
lemma KSfield_family_node (e : D.family.𝔡.E) {y : α.dom.S} (hy : y ∈ nodalPts α.dom) :
    (KSfield D.family.𝔡.j (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) e).val y = 0 := by
  obtain ⟨U, -, hZ, hc⟩ := D.family.𝔡.constant
  have h1 : (fun v => (D.family.𝔡.j v).J y) =ᶠ[𝓝 0] fun _ => α.dom.j.J y := by
    filter_upwards [D.family.𝔡.isOpen_V.mem_nhds D.family.𝔡.zero_mem] with v hv
    exact hc v hv y (hZ (Or.inr hy))
  have h2 : fderiv ℝ (fun v => (D.family.𝔡.j v).J y) 0 = 0 := h1.fderiv_eq.trans (fderiv_const_apply _)
  exact congrArg (fun T : D.family.𝔡.E →L[ℝ] E2 →L[ℝ] E2 => T e) h2

/-- **`D₂ f̂(0, 0, 0) e = ½ J(u) ∘ Tu ∘ ∂_e j` on all of `S`**: both sides vanish at the nodal points. -/
theorem formOf_scDeriv_fill_deformation_all (hu : α.IsHolomorphic J) (e : D.family.𝔡.E) (y : α.dom.S) :
    D.formOf J (scDeriv D.fillDom (fill hβ hU) 0 ((0, (e, 0)) : D.ParSp 0)) y =
      (1 / 2 : ℝ) • (J.J (α.u y)).comp ((dAt α.u y : E2 →L[ℝ] E).comp
        ((KSfield D.family.𝔡.j (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem) e).val y)) := by
  by_cases hy : y ∈ nodalPts α.dom
  · rw [D.KSfield_family_node e hy, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, smul_zero]
    exact (D.isForm_formOf J _).node y hy
  · exact D.formOf_scDeriv_fill_deformation hβ hU hu e y hy

end GoodData

end GWMemoir.General
