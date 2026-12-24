import GWMemoir.General.FredholmCRSectionAntiGluing

/-!
# The linearization of the filler at the points of `O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and its proof
(pp. 104-107); Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 3.1.4 (3).

Let `f̂` be the filled section of a good uniformizing family and `k(a, v, η) = [1 - ρ_a] f̂(a, v, η)`.
At every point `q = (a, v, η)` of level one in the domain the linearization `D k(q)`, restricted to the kernel
of the linearization of `r(a, v, η) = (a, v, π_a η)`, is a topological isomorphism onto `ker ρ_a`.  This
kernel consists of the `(0, 0, h)` with `π_a h = 0`, and `D k(q)(0, 0, h)` is the form with vanishing hat
gluing and the hat anti-gluing `(∂_s + J(u(x)) ∂_t) ⊖_a h` at all the nodal points with `a_x ≠ 0`.
The isomorphism is that of `∂_s + J(u(x)) ∂_t` on the infinite cylinders, `0 < δ₀ < 2π`.

## Main results

* `scDeriv_eq_of_affine`: the linearization in the directions in which a map is affine.
* `HolAtlas.antiCR_add_smul`: `(∂_s + J(u(x)) ∂_t) ⊖_a η` is linear in `η`.
* `GoodData.formOf_hatRho`, `GoodData.eq_of_hatAntiGlue`: the elements of `ker ρ_a`.
* `GoodData.fillComplement`: the map `k = [1 - ρ_a] f̂`; `GoodData.hatAntiGlue_fillComplement`.
* `GoodData.scDeriv_fillBase_snd`, `GoodData.scDeriv_fillComplement_snd`: the two linearizations.
* **`GoodData.exists_fillComplement_equiv`**: the isomorphism `ker Dr(q) ≅ ker ρ_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)

/-! ## 1. The linearization of a map which is affine in some directions -/

section Affine

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W Z : ScBanach}

/-- If `k(q + (0, w)) = k(q) + T w` near `w = 0` with a linear map `T`, then `T` is continuous and
`D k(q)(0, w) = T w`. -/
theorem scDeriv_eq_of_affine {U : Set ((parDom V W) 0)} (hU : IsOpen U)
    {k : (parDom V W) 0 → Z 0} (hk : IsSc1 U k) {q : (parDom V W) 1}
    (hq : (parDom V W).toBase 1 q ∈ U) (T : W 0 →ₗ[ℝ] Z 0)
    (hT : ∀ w : W 0, (parDom V W).toBase 1 q + ((0, w) : (parDom V W) 0) ∈ U →
      k ((parDom V W).toBase 1 q + ((0, w) : (parDom V W) 0)) =
        k ((parDom V W).toBase 1 q) + T w) (w : W 0) :
    scDeriv U k q ((0, w) : (parDom V W) 0) = T w := by
  set q₀ := (parDom V W).toBase 1 q with hq₀
  set inc : W 0 →L[ℝ] (parDom V W) 0 := ContinuousLinearMap.inr ℝ V (W 0) with hinc
  have hS : ∀ᶠ w : W 0 in 𝓝 0, q₀ + inc w ∈ U := by
    have hc : Continuous fun w : W 0 => q₀ + inc w := continuous_const.add inc.continuous
    exact hc.continuousAt.preimage_mem_nhds (by rw [map_zero, add_zero]; exact hU.mem_nhds hq)
  have hkc : ContinuousAt k q₀ := hk.isSc0.continuousOn_base.continuousAt (hU.mem_nhds hq)
  have hTc : Continuous T := by
    refine continuous_of_continuousAt_zero T.toAddMonoidHom ?_
    have h1 : ContinuousAt (fun w : W 0 => k (q₀ + inc w) - k q₀) 0 := by
      refine ContinuousAt.sub (ContinuousAt.comp_of_eq hkc
        (continuous_const.add inc.continuous).continuousAt (by rw [map_zero, add_zero]))
        continuousAt_const
    refine h1.congr ?_
    filter_upwards [hS] with w hw
    exact (sub_eq_of_eq_add' (hT w hw))
  have hfd := p1ncd_hasFDerivAt hU hk (x := q) (by rw [ScBanach.mem_lvlSet]; exact hq)
  have hd : DenseRange (W.toBase 1) := W.denseRange_inclK 0 1
  have hc1 : Continuous fun w => scDeriv U k q (inc w) :=
    (scDeriv U k q).continuous.comp inc.continuous
  refine congrFun (hd.equalizer hc1 hTc (funext fun y => ?_)) w
  have h3 := hasDerivAt_line hfd ((0, y) : (parDom V W) 1)
  have e : ∀ t : ℝ, (parDom V W).toBase 1 (q + t • ((0, y) : (parDom V W) 1)) =
      q₀ + inc (t • W.toBase 1 y) := fun t => by
    rw [map_add, map_smul, parDom_toBase]
    refine congrArg (q₀ + ·) ?_
    rw [hinc]
    exact Prod.ext (smul_zero t) rfl
  have hev : (fun t : ℝ => k q₀ + t • T (W.toBase 1 y)) =ᶠ[𝓝 0]
      fun t => (k ∘ (parDom V W).toBase 1) (q + t • ((0, y) : (parDom V W) 1)) := by
    have hc : Continuous fun t : ℝ => t • W.toBase 1 y := continuous_id.smul continuous_const
    filter_upwards [(hc.tendsto' 0 0 (zero_smul _ _)).eventually hS] with t ht
    rw [Function.comp_apply, e, ← map_smul]
    exact (hT _ ht).symm
  have h4 : HasDerivAt (fun t : ℝ => k q₀ + t • T (W.toBase 1 y)) (T (W.toBase 1 y)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T (W.toBase 1 y))).const_add (k q₀)
  have h5 := (h3.congr_of_eventuallyEq hev).unique h4
  refine Eq.trans ?_ h5
  rw [ContinuousLinearMap.comp_apply, parDom_toBase]; rfl

/-- If `r(a, w)` has the first component `a`, so has its linearization. -/
theorem scDeriv_fst {U : Set ((parDom V W) 0)} (hU : IsOpen U)
    {r : (parDom V W) 0 → (parDom V W) 0} (hr : IsSc1 U r) (h1 : ∀ p ∈ U, (r p).1 = p.1)
    {q : (parDom V W) 1} (hq : (parDom V W).toBase 1 q ∈ U) (v : (parDom V W) 0) :
    (scDeriv U r q v).1 = v.1 := by
  have hfd := p1ncd_hasFDerivAt hU hr (x := q) (by rw [ScBanach.mem_lvlSet]; exact hq)
  have hd : DenseRange ((parDom V W).toBase 1) := (parDom V W).denseRange_inclK 0 1
  have hc1 : Continuous fun v : (parDom V W) 0 => (scDeriv U r q v).1 :=
    continuous_fst.comp (scDeriv U r q).continuous
  have hc2 : Continuous fun v : (parDom V W) 0 => v.1 := continuous_fst
  refine congrFun (hd.equalizer hc1 hc2 (funext fun y => ?_)) v
  have h3 := (ContinuousLinearMap.fst ℝ V (W 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_line hfd y)
  have hev : (fun t : ℝ => q.1 + t • y.1) =ᶠ[𝓝 0]
      fun t => (ContinuousLinearMap.fst ℝ V (W 0)) ((r ∘ (parDom V W).toBase 1) (q + t • y)) := by
    have hc : Continuous fun t : ℝ => (parDom V W).toBase 1 (q + t • y) :=
      ((parDom V W).toBase 1).continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (by rw [zero_smul, add_zero]; exact hU.mem_nhds hq)] with t ht
    refine ((h1 _ ht).trans ?_).symm
    change ((parDom V W).toBase 1 (q + t • y)).1 = _
    rw [parDom_toBase]; rfl
  have h4 : HasDerivAt (fun t : ℝ => q.1 + t • y.1) y.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y.1).const_add q.1
  exact (h3.congr_of_eventuallyEq hev).unique h4

end Affine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 2. Linearity in the section and in the form -/

namespace HolAtlas

section Linear

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} {a : X.nodes → ℂ} {η ζ : Section E X}

lemma meanAt_add_smul (hu : Continuous u) (hη : IsContSection u η) (hζ : IsContSection u ζ) (c : ℝ)
    {x : nodalPts X} (hR : 0 < lenAt a x) :
    A.meanAt a (η + c • ζ) x = A.meanAt a η x + c • A.meanAt a ζ x := by
  have h2 : 0 < lenAt a x / 2 := by linarith
  have key : ∀ y, ∫ t in Ioc (0 : ℝ) 1, A.nv (η + c • ζ) y (lenAt a x / 2, t) =
      (∫ t in Ioc (0 : ℝ) 1, A.nv η y (lenAt a x / 2, t)) +
        c • ∫ t in Ioc (0 : ℝ) 1, A.nv ζ y (lenAt a x / 2, t) := fun y => by
    simp only [nv_add, nv_smul]
    rw [← integral_smul]
    exact integral_add ((isNeckFun_nv (A := A) hu hη y).integrableOn h2)
      (((isNeckFun_nv (A := A) hu hζ y).integrableOn h2).smul c)
  rw [meanAt, meanAt, meanAt, vecMean, vecMean, vecMean, key, key]
  module

lemma antiGlue_add_smul (hu : Continuous u) (hη : IsContSection u η) (hζ : IsContSection u ζ)
    (c : ℝ) {x : nodalPts X} (hR : 0 < lenAt a x) (p : ℝ × ℝ) :
    A.antiGlue β a (η + c • ζ) x p = A.antiGlue β a η x p + c • A.antiGlue β a ζ x p := by
  simp only [antiGlue, antiVal, meanAt_add_smul hu hη hζ c hR, nv_add, nv_smul]
  module

/-- **`(∂_s + J(u(x)) ∂_t) ⊖_a η` is linear in `η`.** -/
theorem antiCR_add_smul (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d)
    (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hζ : SecClass 3 d u ζ) (hS : A.IsSeparated)
    (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2) (c : ℝ) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) :
    A.antiCR J β a (η + c • ζ) x p = A.antiCR J β a η x p + c • A.antiCR J β a ζ x p := by
  have hR := four_lt_lenAt ha hx
  have e : A.antiGlue β a (η + c • ζ) x = A.antiGlue β a η x + c • A.antiGlue β a ζ x :=
    funext fun p => antiGlue_add_smul hu.continuous (hη.isContSection le_rfl hu.continuous)
      (hζ.isContSection le_rfl hu.continuous) c (by linarith) p
  have d1 := (contDiffAt_antiGlue_all hu hd hd' hη hS hβ ha hx p).differentiableAt (by simp)
  have d2 := (contDiffAt_antiGlue_all hu hd hd' hζ hS hβ ha hx p).differentiableAt (by simp)
  rw [antiCR, antiCR, antiCR, e, fderiv_add d1 (d2.const_smul c), fderiv_const_smul d2]
  simp only [add_apply, smul_apply, map_add, map_smul]
  module

lemma hatAntiGlue_smul (c : ℝ) (ξ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (c • ξ) x p = c • A.hatAntiGlue β a ξ x p := by
  simp only [hatAntiGlue, antiVal, formVal_smul]; module

lemma hatAntiGlue_sub (ξ ζ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (ξ - ζ) x p = A.hatAntiGlue β a ξ x p - A.hatAntiGlue β a ζ x p := by
  have h : ξ - ζ = ξ + (-1 : ℝ) • ζ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, hatAntiGlue_add, hatAntiGlue_smul, neg_one_smul, sub_eq_add_neg]

end Linear

end HolAtlas

/-! ## 3. The elements of `ker ρ_a` -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {D : GoodData α} {J : AlmostComplexStructure E Q} (o : NodeOrder α.dom) {β : ℝ → ℝ}
  (hβ : IsCutoff β) {a : α.dom.nodes → ℂ}

/-- **The form of `ρ_a ξ`.** -/
theorem formOf_hatRho (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : D.Fu J 0) :
    D.formOf J (D.hatRho J o hβ a w) = D.A.projForm (D.JJ J) β a (D.formOf J w) := by
  have e1 := p1btFam_apply (X := D.Fu J) (HolAtlas.formSplicing (D.JJ J) o hβ D.centre.smooth
      (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl)
    (HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep) (HolAtlas.neckRadius_pos D.σ)
    (HolAtlas.formSplicing_proj_zero D.deep D.centre.smooth _ D.centre.sep)
    ((HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep a).2 ha) w
  have e2 := HolAtlas.formSplicing_proj_val (JJ := D.JJ J) (o := o) (hβ := hβ) D.centre.smooth
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl ha w
  have h1 := HolAtlas.isFormRep_projForm (JJ := D.JJ J) (o := o) (hβ := hβ) D.deep
    (HolAtlas.smallFor_of_lt ha) (D.centre.isFormRep_form w)
  have h2 : (D.hatRho J o hβ a w).1 = hatProj δ D.centre.pos.le D.centre.mono o hβ a w.1 :=
    (congrArg Subtype.val e1).trans e2
  refine HolAtlas.toForm_eq (JJ := D.JJ J) (δ := δ) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) D.centre.smooth D.centre.sep (HolAtlas.isForm_projForm (hβ := hβ)
      D.deep (HolAtlas.smallFor_of_lt ha) D.centre.smooth D.centre.sep (D.isForm_formOf J w)) ?_
  rw [h2]
  exact h1

lemma hatRho_hatRho (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : D.Fu J 0) :
    D.hatRho J o hβ a (D.hatRho J o hβ a w) = D.hatRho J o hβ a w :=
  (D.hatFam J o hβ).idem a ha w

include hβ in
/-- **The elements of `ker ρ_a` are determined by the hat anti-gluing.** -/
theorem eq_of_hatAntiGlue (ha : ‖a‖ < HolAtlas.neckRadius D.σ) {w w' : D.Fu J 0}
    (hw : D.hatRho J o hβ a w = 0) (hw' : D.hatRho J o hβ a w' = 0)
    (h : ∀ x, a (nodeOf x) ≠ 0 → ∀ p, D.A.hatAntiGlue β a (D.formOf J w) x p =
      D.A.hatAntiGlue β a (D.formOf J w') x p) : w = w' := by
  have hs := HolAtlas.smallFor_of_lt ha
  have key : ∀ w : D.Fu J 0, D.hatRho J o hβ a w = 0 → D.formOf J w =
      D.A.hatCap β a (D.JJ J) (D.A.hatAntiGlue β a (D.formOf J w)) := fun w hw =>
    HolAtlas.eq_hatCap_of_projForm D.centre.sep D.isGluingData.disjointNecks hβ D.deep hs
      D.centre.smooth (D.isForm_formOf J w) (by rw [← formOf_hatRho o hβ ha, hw, map_zero])
  refine D.centre.form_injective (JJ := D.JJ J) ?_
  change D.formOf J w = D.formOf J w'
  rw [key w hw, key w' hw', HolAtlas.hatCap_congr fun x hx => funext (h x hx)]

/-- The projection `π_a` of `E ⊕ E_u` in components. -/
lemma parSplicing_apply (w : (D.Vsp.prod D.Eu) 0) :
    ((D.parSplicing o hβ).proj a w).1 = w.1 := rfl

/-- `π_a (v, η) = (v, η)` for the elements of `E_u` and for the sections. -/
theorem parSplicing_eq_iff (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : (D.Vsp.prod D.Eu) 0) :
    (D.parSplicing o hβ).proj a w = w ↔ HolAtlas.projSec D.A β a (D.sec w.2) = D.sec w.2 := by
  have hs := HolAtlas.smallFor_of_lt ha
  have h := HolAtlas.mem_coreSet_iff (o := o) (hβ := hβ) (hδ := D.centre.pos) α.continuous
    α.matching D.constr_dense D.deep D.constr_pt_mem (V := D.Vsp) (U := univ)
    (p := ((a, w) : D.ParSp 0))
  have h1 := HolAtlas.isRep_projSec D.deep hs hβ (o := o) (hδ := D.centre.pos) α.continuous
    α.matching (D.isContSection_sec w.2) (D.isMatching_sec w.2) (D.isRep_sec w.2)
  constructor
  · intro h2
    have h3 := (h.1 ⟨⟨(HolAtlas.mem_coreSplicing_V α.continuous α.matching D.constr_dense D.deep
      D.constr_pt_mem a).2 ha, h2⟩, mem_univ _⟩).1.2
    change D.A.splicingProj δ D.centre.pos.le D.centre.mono o hβ D.centre.pos a w.2.1 = w.2.1 at h3
    rw [h3] at h1
    exact HolAtlas.IsRep.section_unique α.continuous (HolAtlas.isContSection_projSec D.deep hs hβ
      α.continuous (D.isContSection_sec w.2)) (D.isContSection_sec w.2) h1 (D.isRep_sec w.2)
  · intro h2
    rw [h2] at h1
    exact (h.2 ⟨⟨ha, h1.unique (D.isRep_sec w.2)⟩, mem_univ _⟩).1.2

/-! ## 4. The map `k = [1 - ρ_a] f̂` -/

variable (hU : D.IsShort J)

/-- **The map `k(a, v, η) = [1 - ρ_a] f̂(a, v, η)`.** -/
def fillComplement (p : D.ParSp 0) : D.Fu J 0 :=
  fill hβ hU p - D.hatRho J o hβ p.1 (fill hβ hU p)

/-- `k` is sc-smooth. -/
theorem isScSmooth_fillComplement : IsScSmooth (D.fillOpen J o hβ) (fillComplement o hβ hU) :=
  isScSmooth_fill_sub o hβ hU

/-- `ρ_a k = 0`. -/
lemma hatRho_fillComplement {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    D.hatRho J o hβ p.1 (fillComplement o hβ hU p) = 0 := by
  rw [fillComplement, map_sub, hatRho_hatRho o hβ hp.2, sub_self]

/-- **`⊖̂_a k(a, v, η) = (∂_s + J(u(x)) ∂_t) ⊖_a η`.** -/
theorem hatAntiGlue_fillComplement {p : D.ParSp 0} (hp : p ∈ D.fillDom) {x : nodalPts α.dom}
    (hx : p.1 (nodeOf x) ≠ 0) (z : ℝ × ℝ) :
    D.A.hatAntiGlue β p.1 (D.formOf J (fillComplement o hβ hU p)) x z =
      D.A.antiCR J β p.1 (D.secOf p) x z := by
  have hs := HolAtlas.smallFor_of_lt hp.2
  have h1 : D.A.hatAntiGlue β p.1 (D.formOf J (D.hatRho J o hβ p.1 (fill hβ hU p))) x z = 0 :=
    (HolAtlas.projForm_eq_self_iff_antiGlue D.isGluingData.disjointNecks hβ D.deep hs
      (D.isForm_formOf J _)).1 ((hatFam_eq_iff o hβ hp.2 _).1 (hatRho_hatRho o hβ hp.2 _)) x hx z
  rw [fillComplement, map_sub, HolAtlas.hatAntiGlue_sub, h1, sub_zero, formOf_fill hβ hU hp]
  exact HolAtlas.hatAntiGlue_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0)
    (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ hβ.smooth
    D.deep hs (crAdmissible hβ hU hp).2 hx z

/-! ## 5. The linearizations -/

/-- **`D r(q)(0, w) = (0, π_a w)`** for the retraction `r(a, w) = (a, π_a w)`, `w = (v, η)`. -/
theorem scDeriv_fillBase_snd {q : D.ParSp 1} (hq : D.ParSp.toBase 1 q ∈ D.fillOpen J o hβ)
    (w : (D.Vsp.prod D.Eu) 0) :
    scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q ((0, w) : D.ParSp 0) =
      ((0, (D.parSplicing o hβ).proj (D.ParSp.toBase 1 q).1 w) : D.ParSp 0) := by
  refine scDeriv_eq_of_affine (Z := D.ParSp) (D.fillBase J o hβ).isOpen
    (D.fillBase J o hβ).r.isScSmooth.isSc1 hq
    ((LinearMap.inr ℝ (α.dom.nodes → ℂ) ((D.Vsp.prod D.Eu) 0)).comp
      (((D.parSplicing o hβ).proj (D.ParSp.toBase 1 q).1 : (D.Vsp.prod D.Eu) 0 →L[ℝ] _) :
        (D.Vsp.prod D.Eu) 0 →ₗ[ℝ] _)) (fun w _ => ?_) w
  set q₀ := D.ParSp.toBase 1 q
  rw [fillBase_apply, fillBase_apply]
  have e : (q₀ + ((0, w) : D.ParSp 0)).1 = q₀.1 := add_zero _
  rw [e]
  exact Prod.ext (add_zero _).symm (map_add _ _ _)

/-- **`D r(q)(b, w) = 0` if and only if `b = 0` and `π_a w = 0`.** -/
theorem scDeriv_fillBase_eq_zero_iff {q : D.ParSp 1}
    (hq : D.ParSp.toBase 1 q ∈ D.fillOpen J o hβ) (p : D.ParSp 0) :
    scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q p = 0 ↔
      p.1 = 0 ∧ (D.parSplicing o hβ).proj (D.ParSp.toBase 1 q).1 p.2 = 0 := by
  have h1 := scDeriv_fst (D.fillBase J o hβ).isOpen (D.fillBase J o hβ).r.isScSmooth.isSc1
    (fun p hp => (D.fillBase J o hβ).fst p hp) hq p
  have e : p.1 = 0 → p = ((0, p.2) : D.ParSp 0) := fun h => Prod.ext h rfl
  constructor
  · intro h
    have h2 : p.1 = 0 := h1.symm.trans (congrArg Prod.fst h)
    refine ⟨h2, ?_⟩
    rw [e h2, scDeriv_fillBase_snd o hβ hq] at h
    exact congrArg Prod.snd h
  · rintro ⟨h2, h3⟩
    rw [e h2, scDeriv_fillBase_snd o hβ hq, h3]; rfl

/-- The section of a sum. -/
lemma secOf_add_snd (p : D.ParSp 0) (c : ℝ) (w : (D.Vsp.prod D.Eu) 0) :
    D.secOf (p + ((0, c • w) : D.ParSp 0)) = D.secOf p + c • D.sec w.2 := by
  change D.centre.sec (D.incE (p.2.2 + c • w.2)) = _
  rw [map_add, map_smul, map_add, map_smul]; rfl

include hβ in
/-- Linearity for the elements of `E_u`. -/
lemma antiCR_sec_add_smul (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w w' : D.Eu 0) (c : ℝ)
    {x : nodalPts α.dom} (hx : a (nodeOf x) ≠ 0) (z : ℝ × ℝ) :
    D.A.antiCR J β a (D.sec w + c • D.sec w') x z =
      D.A.antiCR J β a (D.sec w) x z + c • D.A.antiCR J β a (D.sec w') x z :=
  HolAtlas.antiCR_add_smul D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0)
    (D.centre.secClass_sec _) (D.centre.secClass_sec _) D.centre.sep hβ
    (fun n => (HolAtlas.smallFor_of_lt ha n).1) c hx z

include hβ in
lemma antiCR_secOf_add {p : D.ParSp 0} (hp : p ∈ D.fillDom) (c : ℝ) (w : (D.Vsp.prod D.Eu) 0)
    {x : nodalPts α.dom} (hx : p.1 (nodeOf x) ≠ 0) (z : ℝ × ℝ) :
    D.A.antiCR J β p.1 (D.secOf (p + ((0, c • w) : D.ParSp 0))) x z =
      D.A.antiCR J β p.1 (D.secOf p) x z + c • D.A.antiCR J β p.1 (D.sec w.2) x z := by
  rw [secOf_add_snd]
  exact HolAtlas.antiCR_add_smul D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0)
    (D.centre.secClass_sec _) (D.centre.secClass_sec _) D.centre.sep hβ
    (fun n => (HolAtlas.smallFor_of_lt hp.2 n).1) c hx z

include hU in
/-- **The operator `η ↦ (∂_s + J(u(x)) ∂_t) ⊖_a η`** with values in `ker ρ_a ⊆ F`. -/
theorem exists_antiOp {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    ∃ T : (D.Vsp.prod D.Eu) 0 →ₗ[ℝ] D.Fu J 0, ∀ w, D.hatRho J o hβ p.1 (T w) = 0 ∧
      ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ z, D.A.hatAntiGlue β p.1 (D.formOf J (T w)) x z =
        D.A.antiCR J β p.1 (D.sec w.2) x z := by
  have hs := HolAtlas.smallFor_of_lt hp.2
  have key : ∀ w : (D.Vsp.prod D.Eu) 0, ∃ ξ : D.Fu J 0, D.hatRho J o hβ p.1 ξ = 0 ∧
      ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ z, D.A.hatAntiGlue β p.1 (D.formOf J ξ) x z =
        D.A.antiCR J β p.1 (D.sec w.2) x z := fun w => by
    have hc : Continuous fun t : ℝ => p + ((0, t • w) : D.ParSp 0) :=
      continuous_const.add (continuous_const.prodMk (continuous_id.smul continuous_const))
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, p + ((0, t • w) : D.ParSp 0) ∈ D.fillDom :=
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (by
        rw [zero_smul]
        exact D.isOpen_fillDom.mem_nhds (by
          rw [show ((0, 0) : D.ParSp 0) = 0 from rfl, add_zero]; exact hp)))
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : t ≠ 0 := ht0
    set p' := p + ((0, t • w) : D.ParSp 0) with hp'
    have e : p'.1 = p.1 := add_zero _
    refine ⟨t⁻¹ • (fillComplement o hβ hU p' - fillComplement o hβ hU p), ?_, fun x hx z => ?_⟩
    · have h1 := hatRho_fillComplement o hβ hU ht
      rw [e] at h1
      rw [map_smul, map_sub, h1, hatRho_fillComplement o hβ hU hp, sub_zero, smul_zero]
    · have h1 := hatAntiGlue_fillComplement o hβ hU ht (x := x) (by rw [e]; exact hx) z
      rw [e] at h1
      rw [map_smul, map_sub, HolAtlas.hatAntiGlue_smul, HolAtlas.hatAntiGlue_sub, h1,
        hatAntiGlue_fillComplement o hβ hU hp hx, antiCR_secOf_add hβ hp t w hx, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ ht0, one_smul]
  choose f h1 h2 using key
  have hlin : ∀ (c : ℝ) w w', f (w + c • w') = f w + c • f w' := fun c w w' => by
    refine eq_of_hatAntiGlue o hβ hp.2 (h1 _) (by rw [map_add, map_smul, h1, h1]; simp)
      fun x hx z => ?_
    rw [h2 _ x hx z, map_add, map_smul, HolAtlas.hatAntiGlue_add, HolAtlas.hatAntiGlue_smul,
      h2 _ x hx z, h2 _ x hx z]
    have e : D.sec (w + c • w').2 = D.sec w.2 + c • D.sec w'.2 := by
      change D.centre.sec (D.incE (w.2 + c • w'.2)) = _
      rw [map_add, map_smul, map_add, map_smul]; rfl
    rw [e]
    exact HolAtlas.antiCR_add_smul D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0)
      (D.centre.secClass_sec _) (D.centre.secClass_sec _) D.centre.sep hβ (fun n => (hs n).1) c hx z
  have h0 : f 0 = 0 := by
    have := hlin 1 0 0
    rw [smul_zero, add_zero, one_smul] at this
    exact left_eq_add.1 this
  exact ⟨{ toFun := f
           map_add' := fun w w' => by simpa using hlin 1 w w'
           map_smul' := fun c w => by simpa [h0] using hlin c 0 w }, fun w => ⟨h1 w, h2 w⟩⟩

/-- **`D k(q)(0, (v, η))` is the form in `ker ρ_a` with the hat anti-gluing
`(∂_s + J(u(x)) ∂_t) ⊖_a η`.** -/
theorem scDeriv_fillComplement_snd {q : D.ParSp 1} (hq : D.ParSp.toBase 1 q ∈ D.fillOpen J o hβ)
    (w : (D.Vsp.prod D.Eu) 0) :
    D.hatRho J o hβ (D.ParSp.toBase 1 q).1 (scDeriv (D.fillOpen J o hβ) (fillComplement o hβ hU) q
      ((0, w) : D.ParSp 0)) = 0 ∧
    ∀ x, (D.ParSp.toBase 1 q).1 (nodeOf x) ≠ 0 → ∀ z,
      D.A.hatAntiGlue β (D.ParSp.toBase 1 q).1 (D.formOf J (scDeriv (D.fillOpen J o hβ)
        (fillComplement o hβ hU) q ((0, w) : D.ParSp 0))) x z =
        D.A.antiCR J β (D.ParSp.toBase 1 q).1 (D.sec w.2) x z := by
  have hq' := fillOpen_subset o hβ hq
  set q₀ := D.ParSp.toBase 1 q
  obtain ⟨T, hT⟩ := exists_antiOp o hβ hU hq'
  have h : scDeriv (D.fillOpen J o hβ) (fillComplement o hβ hU) q ((0, w) : D.ParSp 0) = T w := by
    refine scDeriv_eq_of_affine (D.fillBase J o hβ).isOpen (isScSmooth_fillComplement o hβ hU).isSc1 hq T
      (fun w hw => ?_) w
    change q₀ + ((0, w) : D.ParSp 0) ∈ D.fillOpen J o hβ at hw
    have hw' := fillOpen_subset o hβ hw
    have e : (q₀ + ((0, w) : D.ParSp 0)).1 = q₀.1 := add_zero _
    have h1 := hatRho_fillComplement o hβ hU hw'
    rw [e] at h1
    refine eq_of_hatAntiGlue o hβ hq'.2 h1
      (by rw [map_add, (hT w).1, hatRho_fillComplement o hβ hU hq', add_zero]) fun x hx z => ?_
    have h2 := hatAntiGlue_fillComplement o hβ hU hw' (x := x) (by rw [e]; exact hx) z
    rw [e] at h2
    have h3 := antiCR_secOf_add (J := J) hβ hq' 1 w hx z
    rw [one_smul, one_smul] at h3
    rw [map_add, HolAtlas.hatAntiGlue_add, (hT w).2 x hx z, hatAntiGlue_fillComplement o hβ hU hq' hx]
    exact h2.trans h3
  rw [h]; exact hT w

/-- **Proposition 4.12, the linearization of the filler** at every point `q = (a, v, η)` of level one of
the domain, in particular at the smooth points of `O`: `D k(q)`, `k = [1 - ρ_a] f̂`, restricts to a
topological isomorphism of `ker Dr(q) = {(0, 0, h) | π_a h = 0}` onto `ker ρ_a`. -/
theorem exists_fillComplement_equiv {q : D.ParSp 1}
    (hq : D.ParSp.toBase 1 q ∈ D.fillOpen J o hβ) :
    ∃ Φ : LinearMap.ker (scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q :
          D.ParSp 0 →ₗ[ℝ] D.ParSp 0) ≃L[ℝ]
        LinearMap.ker (D.hatRho J o hβ (D.ParSp.toBase 1 q).1 : D.Fu J 0 →ₗ[ℝ] D.Fu J 0),
      ∀ v, (Φ v : D.Fu J 0) =
        scDeriv (D.fillOpen J o hβ) (fillComplement o hβ hU) q (v : D.ParSp 0) := by
  have hq' := fillOpen_subset o hβ hq
  set q₀ := D.ParSp.toBase 1 q with hq₀
  have hs := HolAtlas.smallFor_of_lt hq'.2
  set K := LinearMap.ker (scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q :
    D.ParSp 0 →ₗ[ℝ] D.ParSp 0) with hK
  set K' := LinearMap.ker (D.hatRho J o hβ q₀.1 : D.Fu J 0 →ₗ[ℝ] D.Fu J 0) with hK'
  have hmem : ∀ p : D.ParSp 0, p ∈ K ↔ p.1 = 0 ∧ (D.parSplicing o hβ).proj q₀.1 p.2 = 0 :=
    fun p => LinearMap.mem_ker.trans (scDeriv_fillBase_eq_zero_iff o hβ hq p)
  have hfst : ∀ p ∈ K, p = ((0, p.2) : D.ParSp 0) := fun p hp => Prod.ext ((hmem p).1 hp).1 rfl
  set L := scDeriv (D.fillOpen J o hβ) (fillComplement o hβ hU) q with hL
  have hmaps : ∀ v : K, L (v : D.ParSp 0) ∈ K' := fun v => by
    rw [hfst v v.2]
    exact LinearMap.mem_ker.2 (scDeriv_fillComplement_snd o hβ hU hq v.1.2).1
  let Ψ : K →L[ℝ] K' := (L.comp K.subtypeL).codRestrict K' hmaps
  haveI : CompleteSpace K := (ContinuousLinearMap.isClosed_ker
    (scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r q)).completeSpace_coe
  haveI : CompleteSpace K' := (ContinuousLinearMap.isClosed_ker
    (D.hatRho J o hβ q₀.1)).completeSpace_coe
  have hinj : LinearMap.ker (Ψ : K →ₗ[ℝ] K') = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hv0 : L (v : D.ParSp 0) = 0 := congrArg Subtype.val hv
    rw [hfst v v.2] at hv0
    have h1 := (scDeriv_fillComplement_snd o hβ hU hq v.1.2).2
    have h2 : ∀ x, q₀.1 (nodeOf x) ≠ 0 → ∀ z, D.A.antiCR J β q₀.1 (D.sec v.1.2.2) x z = 0 :=
      fun x hx z => by
        rw [← h1 x hx z, ← hL, hv0, map_zero]
        simp [HolAtlas.hatAntiGlue, antiVal, HolAtlas.formVal_apply]
    have h3 : (D.parSplicing o hβ).proj q₀.1 v.1.2 = v.1.2 := by
      refine (parSplicing_eq_iff o hβ hq'.2 _).2 ((HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep hs
        α.continuous (D.isContSection_sec _)).2 fun x hx z => ?_)
      exact HolAtlas.antiGlue_eq_zero (J := J) D.centre.smooth D.centre.matching (D.centre.nonneg 0)
        (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep hβ (D.isContSection_sec _)
        (D.isMatching_sec _) (fun n => (hs n).1) hx (h2 x hx) z
    refine Subtype.ext ?_
    rw [hfst v v.2, ← h3, ((hmem v).1 v.2).2]; rfl
  have hsurj : LinearMap.range (Ψ : K →ₗ[ℝ] K') = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ξ => ?_
    have hξ : D.hatRho J o hβ q₀.1 (ξ : D.Fu J 0) = 0 := LinearMap.mem_ker.1 ξ.2
    obtain ⟨η, h1, h2, h3, -, h5⟩ := HolAtlas.exists_hatCap_antiCR_eq (J := J) (k := 2)
      (δ := δ 0) D.centre.sep D.isGluingData.disjointNecks hβ D.deep hs D.centre.smooth
      D.centre.matching D.centre.pos (D.centre.lt 0) le_rfl (D.isForm_formOf J (ξ : D.Fu J 0))
      (D.centre.formClass_form (JJ := D.JJ J) (ξ : D.Fu J 0))
      (by rw [← formOf_hatRho o hβ hq'.2, hξ, map_zero])
    -- the section vanishes on `Σ`
    have h6 : ∀ z ∈ D.stabSet, η z = 0 := fun z hz => by
      rw [← HolAtlas.projSec_of_not (A := D.A) (β := β) (a := q₀.1) (η := η) fun x hx h' =>
        (D.deep.pts x).le_bot ⟨hz, HolAtlas.deep_mono (hs.le_len hx) h'⟩, h3]; rfl
    obtain ⟨v, hv⟩ := D.centre.exists_sec_eq h2 h1
    obtain ⟨w, hw⟩ := D.exists_sec_eq (v := v) fun z hz => by
      rw [hv, h6 z hz]; exact Submodule.zero_mem _
    have hws : D.sec w = η := by rw [sec, hw, hv]
    -- the component in the kernel of `π_a`
    set y : (D.Vsp.prod D.Eu) 0 := (0, w)
    set y' := y - (D.parSplicing o hβ).proj q₀.1 y with hy'
    have hV := (HolAtlas.mem_coreSplicing_V α.continuous α.matching D.constr_dense D.deep
      D.constr_pt_mem (o := o) (hβ := hβ) (hδ := D.centre.pos) (V := D.Vsp) q₀.1).2 hq'.2
    have hpp : (D.parSplicing o hβ).proj q₀.1 ((D.parSplicing o hβ).proj q₀.1 y) =
        (D.parSplicing o hβ).proj q₀.1 y := (D.parSplicing o hβ).proj_proj hV y
    have hyk : ((0, y') : D.ParSp 0) ∈ K :=
      (hmem _).2 ⟨rfl, by rw [hy', map_sub, hpp, sub_self]⟩
    refine ⟨⟨_, hyk⟩, Subtype.ext ?_⟩
    change L ((0, y') : D.ParSp 0) = ξ
    obtain ⟨k1, k2⟩ := scDeriv_fillComplement_snd o hβ hU hq y'
    refine eq_of_hatAntiGlue o hβ hq'.2 k1 hξ fun x hx z => ?_
    refine (k2 x hx z).trans ?_
    change D.A.antiCR J β q₀.1 (D.sec y'.2) x z = _
    have e1 : D.sec y'.2 = D.sec w + (-1 : ℝ) • D.sec ((D.parSplicing o hβ).proj q₀.1 y).2 := by
      have : y'.2 = w + (-1 : ℝ) • ((D.parSplicing o hβ).proj q₀.1 y).2 := by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      rw [this, sec, map_add, map_smul, map_add, map_smul]; rfl
    have e2 : D.A.antiCR J β q₀.1 (D.sec ((D.parSplicing o hβ).proj q₀.1 y).2) x z = 0 := by
      have h7 := (HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep hs α.continuous
        (D.isContSection_sec _)).1 ((parSplicing_eq_iff o hβ hq'.2 _).1 hpp) x hx
      have h8 : D.A.antiGlue β q₀.1 (D.sec ((D.parSplicing o hβ).proj q₀.1 y).2) x =
          fun _ => 0 := funext h7
      rw [HolAtlas.antiCR, h8]; simp
    rw [e1, antiCR_sec_add_smul hβ hq'.2 _ _ _ hx, e2, smul_zero, add_zero, hws]
    have h9 := HolAtlas.hatAntiGlue_hatCap (A := D.A) (JJ := D.JJ J)
      (K := D.A.antiCR J β q₀.1 η) D.isGluingData.disjointNecks (fun n => (hs n).1) hβ
      (HolAtlas.antiCR_periodic η) (HolAtlas.antiCR_partner hβ D.centre.matching η) hx z
    rw [h5] at h9
    exact h9.symm
  refine ⟨ContinuousLinearEquiv.ofBijective Ψ hinj hsurj, fun v => ?_⟩
  exact congrArg Subtype.val (congrFun (ContinuousLinearEquiv.coeFn_ofBijective Ψ hinj hsurj) v)

end GoodData

end GWMemoir.General
