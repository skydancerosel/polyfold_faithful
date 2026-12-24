import GWMemoir.General.CRSectionLocal

/-!
# The reading of the Cauchy–Riemann section near `u` in coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.5: the section
`η ↦ Γ(exp_u η, u)⁻¹ ∘ ½ [T(exp_u η) + J(exp_u η) ∘ T(exp_u η) ∘ j'] ∘ δ⁻¹` in a holomorphic
coordinate of `S` and a chart `ψ` of `Q` near `u`.  The point `exp_u η` need not lie in the domain
of `ψ`.

* `crFst J L ψ`, `crSnd J L ψ`: for coordinates `(a, w)` of a vector of `TQ`, the linear maps
  `½ Tψ Γ⁻¹ T(exp)` and `½ Tψ Γ⁻¹ J T(exp)` on `E ⊕ E`; `crTot`: the sum
  `crFst (a, w) (p, p₁) + crSnd (a, w) (q, q₁)`.
* **`contDiffAt_crFst`**, **`contDiffAt_crSnd`**: they are smooth where `Γ` is invertible.
* `crTot_eq_crModel`: the formula with `exp` and `Γ` read in the chart `ψ`.
* `strRead κ j' y`: the map `δ⁻¹` in the coordinate `κ`; `strRead_of_eq`.
* **`crSection_read`**: the reading of the section on every coordinate vector.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The model -/

section Model

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ ψ' : OpenPartialHomeomorph Q E)

/-- `Γ` at the vector with the coordinates `(a, w)`. -/
def trAt (p : E × E) : E →L[ℝ] E := L.transport J (ψ.symm p.1) (dchartSymm ψ p.1 p.2)

/-- `T(exp)` at the vector with the coordinates `(a, w)`. -/
def dexAt (p : E × E) : E × E →L[ℝ] E := dAt (fun p => L.ex (tvec ψ p)) p

/-- The coefficient of the first derivatives in the direction `∂_x`: `½ Tψ Γ⁻¹ T(exp)`. -/
def crFst (p : E × E) : E × E →L[ℝ] E := (1 / 2 : ℝ) •
  (rd ψ (ψ.symm p.1)).comp ((Ring.inverse (trAt J L ψ p)).comp (dexAt L ψ p))

/-- The coefficient of the first derivatives in the direction `∂_y`: `½ Tψ Γ⁻¹ J T(exp)`. -/
def crSnd (p : E × E) : E × E →L[ℝ] E := (1 / 2 : ℝ) •
  (rd ψ (ψ.symm p.1)).comp ((Ring.inverse (trAt J L ψ p)).comp
    ((J.J (L.ex (tvec ψ p))).comp (dexAt L ψ p)))

/-- The reading of the section: `½ Tψ Γ⁻¹ (T(exp)(p, p₁) + J T(exp)(q, q₁))`, at
`z = ((a, w), (p, p₁), (q, q₁))`. -/
def crTot (z : (E × E) × (E × E) × (E × E)) : E := crFst J L ψ z.1 z.2.1 + crSnd J L ψ z.1 z.2.2

/-- The coordinates of the vectors at which `Γ` is invertible. -/
def crDom : Set (E × E) := {p | p.1 ∈ ψ.target ∧ tvec ψ p ∈ transportUnits L J}

/-- `exp` read in two charts. -/
private def ex2 (p : E × E) : E := ψ' (L.ex (tvec ψ p))

/-- `Γ` read in two charts. -/
private def tr2 (p : E × E) : E →L[ℝ] E :=
  (rd ψ' (L.ex (tvec ψ p))).comp ((trAt J L ψ p).comp (dchartSymm ψ p.1))

variable {J L ψ ψ'} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
  (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : E × E}

include hψ

private lemma contMDiffAt_exv (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) p :=
  ContMDiffAt.comp (g := L.ex) p (contMDiffAt_ex_of_mem L hO) (contMDiffAt_tvec hψ h1)

/-- The set `crDom` is open. -/
theorem crDom_mem_nhds (hp : p ∈ crDom J L ψ) : crDom J L ψ ∈ 𝓝 p := by
  have h1 : ∀ᶠ q : E × E in 𝓝 p, q.1 ∈ ψ.target :=
    continuous_fst.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hp.1)
  have h2 : ∀ᶠ q in 𝓝 p, tvec ψ q ∈ transportUnits L J :=
    (contMDiffAt_tvec hψ hp.1).continuousAt.preimage_mem_nhds
      ((isOpen_transportUnits L J).mem_nhds hp.2)
  filter_upwards [h1, h2] with q a b using ⟨a, b⟩

theorem isOpen_crDom : IsOpen (crDom J L ψ) :=
  isOpen_iff_mem_nhds.2 fun _ hp => crDom_mem_nhds hψ hp

include hψ'

private lemma contDiffAt_ex2 (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) : ContDiffAt ℝ ∞ (ex2 L ψ ψ') p :=
  (((isSmoothChart_of_mem_maximalAtlas hψ').contMDiffAt h2).comp p
    (contMDiffAt_exv hψ h1 hO)).contDiffAt

private lemma fderiv_ex2 (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) (v : E × E) :
    fderiv ℝ (ex2 L ψ ψ') p v = rd ψ' (L.ex (tvec ψ p)) (dexAt L ψ p v) := by
  have h3 := dAt_comp (g := ψ') (f := fun p => L.ex (tvec ψ p)) (x := p)
    ((isSmoothChart_of_mem_maximalAtlas hψ').mdiff h2)
    ((contMDiffAt_exv hψ h1 hO).mdifferentiableAt (by simp))
  rw [dAt_eq_fderiv] at h3
  exact congrArg (fun T : E × E →L[ℝ] E => T v) h3

omit hψ' in
/-- The derivative of `exp` along the fibre. -/
private lemma dexAt_snd (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (v : E) :
    dexAt L ψ p (0, v) =
      L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v) := by
  obtain ⟨a, w⟩ := p
  have hq : ψ.symm a ∈ ψ.source := ψ.map_target h1
  let A : E →L[ℝ] E := dchartSymm ψ a
  let A' : E →L[ℝ] E := rd ψ (ψ.symm a)
  let F : E → Q := fun v => L.ex ⟨ψ.symm a, v⟩
  have e1 : F = fun v => L.ex (tvec ψ (a, A' v)) := funext fun v => by
    have := tvec_read hψ hq v
    rw [ψ.right_inv h1] at this
    exact congrArg L.ex this.symm
  have e2 : A' (A w) = w := by
    have := rd_rdInv hψ hq w
    rwa [rdInv, ψ.right_inv h1] at this
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F (A w) := by
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun v : E => (a, A' v)) (A w) :=
      (contDiffAt_const.prodMk A'.contDiff.contDiffAt).contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) (a, A' (A w)) := by
      rw [e2]; exact contMDiffAt_exv hψ h1 hO
    rw [e1]
    exact (ContMDiffAt.comp (A w) h4 h3).mdifferentiableAt (by simp)
  have h6 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => A w) w :=
    A.differentiableAt.mdifferentiableAt
  have h7 := dAt_comp (g := F) (f := fun w : E => A w) h2 h6
  have h9 : (dAt (fun w : E => A w) w : E →L[ℝ] E) = A := by
    rw [dAt_eq_fderiv]; exact A.fderiv
  have h10 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) (fun w : E => (a, w)) w :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a w).differentiableAt.mdifferentiableAt
  have h11 := dAt_comp (g := fun p => L.ex (tvec ψ p)) (f := fun w : E => (a, w))
    ((contMDiffAt_exv hψ h1 hO).mdifferentiableAt (by simp)) h10
  have h12 : (dAt (fun w : E => (a, w)) w : E →L[ℝ] E × E) = ContinuousLinearMap.inr ℝ E E := by
    rw [dAt_eq_fderiv]; exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) a w).fderiv
  rw [h9] at h7
  rw [h12] at h11
  have h13 := h11.symm.trans h7
  exact congrArg (fun T : E →L[ℝ] E => T v) h13

private lemma tr2_eq (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    tr2 J L ψ ψ' p = complexPart (readJ J ψ p.1) (readJ J ψ' (ex2 L ψ ψ' p))
      ((fderiv ℝ (ex2 L ψ ψ') p).comp (ContinuousLinearMap.inr ℝ E E)) := by
  ext v
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  have e1 : ∀ v, readJ J ψ p.1 v = rd ψ (ψ.symm p.1) (J.J (ψ.symm p.1) (dchartSymm ψ p.1 v)) :=
    fun v => rfl
  have e2 : ∀ v, dchartSymm ψ p.1 (rd ψ (ψ.symm p.1) v) = v := fun v => by
    have := rdInv_rd hψ hq v
    rwa [rdInv, ψ.right_inv h1] at this
  have e3 : ∀ w, trAt J L ψ p w = (1 / 2 : ℝ) •
      (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) w - J.J (L.ex (tvec ψ p))
        (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (J.J (ψ.symm p.1) w))) := fun w => rfl
  have e4 : ∀ T : E →L[ℝ] E, ∀ v, complexPart (readJ J ψ p.1) (readJ J ψ' (ex2 L ψ ψ' p)) T v =
      (1 / 2 : ℝ) • (T v - readJ J ψ' (ex2 L ψ ψ' p) (T (readJ J ψ p.1 v))) := fun T v => rfl
  have e5 : ∀ v, ((fderiv ℝ (ex2 L ψ ψ') p).comp (ContinuousLinearMap.inr ℝ E E)) v =
      rd ψ' (L.ex (tvec ψ p))
        (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v)) := fun v => by
    rw [← dexAt_snd hψ h1 hO, ← fderiv_ex2 hψ hψ' h1 hO h2]; rfl
  change rd ψ' (L.ex (tvec ψ p)) (trAt J L ψ p (dchartSymm ψ p.1 v)) = _
  rw [e4, e5, e5, e3, e1, e2, ex2, readJ_apply h2, rdInv_rd hψ' h2, map_smul, map_sub]

private lemma contDiffAt_tr2 (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) : ContDiffAt ℝ ∞ (tr2 J L ψ ψ') p := by
  have a1 : ContDiffAt ℝ ∞ (fun p : E × E => readJ J ψ p.1) p :=
    (contDiffAt_readJ (J := J) hψ h1).comp p contDiffAt_fst
  have a2 : ContDiffAt ℝ ∞ (fun p : E × E => readJ J ψ' (ex2 L ψ ψ' p)) p :=
    ContDiffAt.comp (g := readJ J ψ') (f := ex2 L ψ ψ') p
      (contDiffAt_readJ (J := J) hψ' (ψ'.map_source h2)) (contDiffAt_ex2 hψ hψ' h1 hO h2)
  have a3 : ContDiffAt ℝ ∞ (fun p : E × E =>
      (fderiv ℝ (ex2 L ψ ψ') p).comp (ContinuousLinearMap.inr ℝ E E)) p :=
    ((contDiffAt_ex2 hψ hψ' h1 hO h2).fderiv_right (by simp)).clm_comp contDiffAt_const
  have a4 := contDiff_complexPart.contDiffAt.comp p (a1.prodMk (a2.prodMk a3))
  refine a4.congr_of_eventuallyEq ?_
  have b1 : ∀ᶠ q : E × E in 𝓝 p, q.1 ∈ ψ.target :=
    continuous_fst.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds h1)
  have b2 : ∀ᶠ q in 𝓝 p, tvec ψ q ∈ L.O :=
    (contMDiffAt_tvec hψ h1).continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds hO)
  have b3 : ∀ᶠ q in 𝓝 p, L.ex (tvec ψ q) ∈ ψ'.source :=
    (contMDiffAt_exv hψ h1 hO).continuousAt.preimage_mem_nhds (ψ'.open_source.mem_nhds h2)
  filter_upwards [b1, b2, b3] with q c1 c2 c3 using tr2_eq hψ hψ' c1 c2 c3

private lemma isUnit_tr2_iff (h1 : p.1 ∈ ψ.target) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    IsUnit (tr2 J L ψ ψ' p) ↔ IsUnit (trAt J L ψ p) := by
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  let U : (E →L[ℝ] E)ˣ := ⟨rd ψ' (L.ex (tvec ψ p)), rdInv ψ' (L.ex (tvec ψ p)),
    by ext v; exact rd_rdInv hψ' h2 v, by ext v; exact rdInv_rd hψ' h2 v⟩
  let V : (E →L[ℝ] E)ˣ := ⟨dchartSymm ψ p.1, rd ψ (ψ.symm p.1),
    by
      ext v
      have := rdInv_rd hψ hq v
      rwa [rdInv, ψ.right_inv h1] at this,
    by
      ext v
      have := rd_rdInv hψ hq v
      rwa [rdInv, ψ.right_inv h1] at this⟩
  have e : tr2 J L ψ ψ' p = U * (trAt J L ψ p * V) := rfl
  rw [e, Units.isUnit_units_mul, Units.isUnit_mul_units]

/-- `Γ⁻¹` in the two charts. -/
private lemma inverse_tr2 (h1 : p.1 ∈ ψ.target) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) (v : E) :
    rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p) v) =
      Ring.inverse (tr2 J L ψ ψ' p) (rd ψ' (L.ex (tvec ψ p)) v) := by
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  by_cases hu : IsUnit (trAt J L ψ p)
  · have hu' := (isUnit_tr2_iff (J := J) (L := L) hψ hψ' h1 h2).2 hu
    have k1 : trAt J L ψ p (Ring.inverse (trAt J L ψ p) v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ hu)
    have k2 : ∀ c, Ring.inverse (tr2 J L ψ ψ' p) (tr2 J L ψ ψ' p c) = c := fun c =>
      congrArg (fun T : E →L[ℝ] E => T c) (Ring.inverse_mul_cancel _ hu')
    have k3 : tr2 J L ψ ψ' p (rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p) v)) =
        rd ψ' (L.ex (tvec ψ p)) v := by
      change rd ψ' (L.ex (tvec ψ p)) (trAt J L ψ p (dchartSymm ψ p.1 _)) = _
      have := rdInv_rd hψ hq (Ring.inverse (trAt J L ψ p) v)
      rw [rdInv, ψ.right_inv h1] at this
      exact congrArg (rd ψ' (L.ex (tvec ψ p))) ((congrArg (trAt J L ψ p) this).trans k1)
    rw [← k3, k2]
  · have hu' := fun h => hu ((isUnit_tr2_iff (J := J) (L := L) hψ hψ' h1 h2).1 h)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu']; simp

private lemma crFst_eq (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) : crFst J L ψ p =
      (1 / 2 : ℝ) • (Ring.inverse (tr2 J L ψ ψ' p)).comp (fderiv ℝ (ex2 L ψ ψ') p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (1 / 2 : ℝ) • rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p) (dexAt L ψ p v)) =
    (1 / 2 : ℝ) • Ring.inverse (tr2 J L ψ ψ' p) (fderiv ℝ (ex2 L ψ ψ') p v)
  rw [inverse_tr2 hψ hψ' h1 h2, fderiv_ex2 hψ hψ' h1 hO h2]

private lemma crSnd_eq (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) : crSnd J L ψ p =
      (1 / 2 : ℝ) • (Ring.inverse (tr2 J L ψ ψ' p)).comp
        ((readJ J ψ' (ex2 L ψ ψ' p)).comp (fderiv ℝ (ex2 L ψ ψ') p)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (1 / 2 : ℝ) • rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p)
      (J.J (L.ex (tvec ψ p)) (dexAt L ψ p v))) =
    (1 / 2 : ℝ) • Ring.inverse (tr2 J L ψ ψ' p)
      (readJ J ψ' (ex2 L ψ ψ' p) (fderiv ℝ (ex2 L ψ ψ') p v))
  rw [inverse_tr2 hψ hψ' h1 h2, fderiv_ex2 hψ hψ' h1 hO h2, ex2, readJ_apply h2, rdInv_rd hψ' h2]

omit hψ' in
private lemma contDiffAt_inverse_tr2 (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hp : p ∈ crDom J L ψ) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    ContDiffAt ℝ ∞ (fun p => Ring.inverse (tr2 J L ψ ψ' p)) p := by
  obtain ⟨w, hw⟩ := (isUnit_tr2_iff (J := J) hψ hψ' hp.1 h2).2 hp.2.2
  have h3 : ContDiffAt ℝ ∞ Ring.inverse (tr2 J L ψ ψ' p) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) w
    rwa [hw] at this
  exact h3.comp p (contDiffAt_tr2 hψ hψ' hp.1 hp.2.1 h2)

omit hψ' in
private lemma eventually_dom (hp : p ∈ crDom J L ψ) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ ψ.target ∧ tvec ψ q ∈ L.O ∧ L.ex (tvec ψ q) ∈ ψ'.source := by
  have h3 : ∀ᶠ q in 𝓝 p, L.ex (tvec ψ q) ∈ ψ'.source :=
    (contMDiffAt_exv hψ hp.1 hp.2.1).continuousAt.preimage_mem_nhds (ψ'.open_source.mem_nhds h2)
  filter_upwards [crDom_mem_nhds hψ hp, h3] with q a c using ⟨a.1, a.2.1, c⟩

omit hψ' in
/-- **`½ Tψ Γ⁻¹ T(exp)` is smooth** where `Γ` is invertible. -/
theorem contDiffAt_crFst (hp : p ∈ crDom J L ψ) : ContDiffAt ℝ ∞ (crFst J L ψ) p := by
  set q := L.ex (tvec ψ p)
  have hq := mem_chart_source E q
  have hc : chartAt E q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q
  have h1 := (contDiffAt_inverse_tr2 hψ hc hp hq).clm_comp
    ((contDiffAt_ex2 (L := L) hψ hc hp.1 hp.2.1 hq).fderiv_right (m := ∞) (by simp))
  refine (h1.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_dom hψ hp hc hq] with r hr using crFst_eq hψ hc hr.1 hr.2.1 hr.2.2

omit hψ' in
/-- **`½ Tψ Γ⁻¹ J T(exp)` is smooth** where `Γ` is invertible. -/
theorem contDiffAt_crSnd (hp : p ∈ crDom J L ψ) : ContDiffAt ℝ ∞ (crSnd J L ψ) p := by
  set q := L.ex (tvec ψ p)
  have hq := mem_chart_source E q
  have hc : chartAt E q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q
  have h2 := contDiffAt_ex2 (L := L) hψ hc hp.1 hp.2.1 hq
  have h3 : ContDiffAt ℝ ∞ (fun p : E × E => readJ J (chartAt E q) (ex2 L ψ (chartAt E q) p)) p :=
    ContDiffAt.comp (g := readJ J (chartAt E q)) (f := ex2 L ψ (chartAt E q)) p
      (contDiffAt_readJ (J := J) hc ((chartAt E q).map_source hq)) h2
  have h1 := (contDiffAt_inverse_tr2 hψ hc hp hq).clm_comp
    (h3.clm_comp (h2.fderiv_right (m := ∞) (by simp)))
  refine (h1.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_dom hψ hp hc hq] with r hr using crSnd_eq hψ hc hr.1 hr.2.1 hr.2.2

omit hψ' in
theorem contDiffOn_crFst : ContDiffOn ℝ ∞ (crFst J L ψ) (crDom J L ψ) :=
  fun _ hp => (contDiffAt_crFst hψ hp).contDiffWithinAt

omit hψ' in
theorem contDiffOn_crSnd : ContDiffOn ℝ ∞ (crSnd J L ψ) (crDom J L ψ) :=
  fun _ hp => (contDiffAt_crSnd hψ hp).contDiffWithinAt

omit hψ' in
/-- **The model with `exp` and `Γ` read in the chart `ψ`**, where `exp(a, w)` lies in its domain. -/
theorem crTot_eq_crModel {z : (E × E) × (E × E) × (E × E)} (hz : z.1 ∈ exDom L ψ) :
    crTot J L ψ z = crModel J L ψ z := by
  have h1 : transportRead J L ψ z.1 = tr2 J L ψ ψ z.1 :=
    (tr2_eq hψ hψ hz.1 hz.2.1 hz.2.2).symm
  rw [crTot, crFst_eq hψ hψ hz.1 hz.2.1 hz.2.2, crSnd_eq hψ hψ hz.1 hz.2.1 hz.2.2, crModel, h1,
    map_smul, map_add, smul_add]
  rfl

omit hψ' in
/-- `Γ` is invertible at the vector with the coordinates `(a, w)` if its reading is. -/
lemma mem_crDom_iff (hz : p ∈ exDom L ψ) : p ∈ crDom J L ψ ↔ IsUnit (transportRead J L ψ p) := by
  have h1 : transportRead J L ψ p = tr2 J L ψ ψ p := (tr2_eq hψ hψ hz.1 hz.2.1 hz.2.2).symm
  rw [h1, isUnit_tr2_iff hψ hψ hz.1 hz.2.2]
  exact ⟨fun h => h.2.2, fun h => ⟨hz.1, hz.2.1, h⟩⟩

omit hψ hψ' in
lemma mem_crDom_zero {a : E} (ha : a ∈ ψ.target) : ((a, 0) : E × E) ∈ crDom J L ψ := by
  refine ⟨ha, ?_⟩
  rw [tvec_zero]
  exact zeroAt_mem_transportUnits L J _

omit hψ' in
/-- The coordinates of a vector at which `Γ` is invertible. -/
lemma mem_crDom_of {q : Q} (hq : q ∈ ψ.source) {v : E}
    (h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J) :
    ((ψ q, rd ψ q v) : E × E) ∈ crDom J L ψ :=
  ⟨ψ.map_source hq, by rw [tvec_read hψ hq]; exact h⟩

end Model

/-! ## 2. The reading of the section -/

section Read

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- `δ⁻¹` in the holomorphic coordinate `κ`, at the point `y`. -/
def strRead (κ : OpenPartialHomeomorph X.S ℂ) (j' : AlmostComplexStructure E2 X.S) (y : X.S) :
    ℂ →L[ℝ] ℂ :=
  (X.areaMD κ y).comp ((Ring.inverse (deltaMap X j' y)).comp (Dsymm κ (κ y)))

lemma strRead_of_eq {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {j' : AlmostComplexStructure E2 X.S} {y : X.S} (hy : y ∈ κ.source) (h : j'.J y = X.j.J y)
    (c : ℂ) : strRead κ j' y c = c := by
  have h1 := hκ.D_Dsymm (κ.map_source hy) c
  rw [κ.left_inv hy] at h1
  rw [strRead, deltaMap_eq_one h, Ring.inverse_one]
  exact h1

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}

/-- **The reading of the Cauchy–Riemann section** on the coordinate vector `c`, in a holomorphic
coordinate `κ` of `S` and a chart `ψ` of `Q` at `u(y)`:
`½ Tψ Γ⁻¹ (T(exp)(∂_{Pc} u, ∂_{Pc} η) + J T(exp)(∂_{P(ic)} u, ∂_{P(ic)} η))`, with `P` the reading
of `δ⁻¹`. -/
theorem crSection_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {j' : AlmostComplexStructure E2 X.S} {y : X.S}
    (hy : y ∈ κ.source) (hyn : y ∉ nodalPts X) (huy : u y ∈ ψ.source) {η : Section E X}
    (hη : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y))
    (hO : vecAt u η y ∈ L.O) (c : ℂ) :
    rd ψ (u y) (crSection u J L j' η y (Dsymm κ (κ y) c)) =
      crTot J L ψ ((ψ (u y), secRead u ψ η y),
        (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) (strRead κ j' y c),
          fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) (strRead κ j' y c)),
        (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) (strRead κ j' y (Complex.I * c)),
          fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) (strRead κ j' y (Complex.I * c)))) := by
  set F := fun z => secRead u ψ η (κ.symm z)
  set U := fun z => ψ (u (κ.symm z))
  set p : E × E := (ψ (u y), secRead u ψ η y) with hp
  set w : X.S → Q := expMap L u η with hw
  have hκy : κ.symm (κ y) = y := κ.left_inv hy
  have hsm : SmoothNear (fun z => ψ (u z)) y := by
    filter_upwards [eventually_source hu.continuous huy] with z hz
    exact ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z)
  have hU : DifferentiableAt ℝ U (κ y) :=
    (hsm.read hκ hy).self_of_nhds.differentiableAt (by simp)
  have htv : ∀ z, u z ∈ ψ.source → tvec ψ (ψ (u z), secRead u ψ η z) = vecAt u η z :=
    fun z hz => tvec_read hψ hz _
  have hOp : tvec ψ p ∈ L.O := by rw [hp, htv y huy]; exact hO
  have hUF : (U (κ y), F (κ y)) = p := by
    change (ψ (u (κ.symm (κ y))), secRead u ψ η (κ.symm (κ y))) = _; rw [hκy]
  -- the derivative of `exp_u η`
  have hev : w =ᶠ[𝓝 y] fun z => (fun p => L.ex (tvec ψ p)) (U (κ z), F (κ z)) := by
    filter_upwards [κ.open_source.mem_nhds hy, eventually_source hu.continuous huy] with z hz huz
    change _ = L.ex (tvec ψ (ψ (u (κ.symm (κ z))), secRead u ψ η (κ.symm (κ z))))
    rw [κ.left_inv hz, htv z huz]; rfl
  have hdw : ∀ c, (dAt w y : E2 →L[ℝ] E) (Dsymm κ (κ y) c) =
      dexAt L ψ p (fderiv ℝ U (κ y) c, fderiv ℝ F (κ y) c) := fun c => by
    have k1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ y := hκ.mdiff hy
    have k0 : HasFDerivAt (fun z => (U z, F z)) ((fderiv ℝ U (κ y)).prod (fderiv ℝ F (κ y))) (κ y) :=
      hU.hasFDerivAt.prodMk hη.hasFDerivAt
    have k2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E × E) (fun z => (U z, F z)) (κ y) :=
      k0.differentiableAt.mdifferentiableAt
    have k3 : MDifferentiableAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) (fun p => L.ex (tvec ψ p))
        (U (κ y), F (κ y)) := by
      rw [hUF]
      exact (contMDiffAt_exv hψ (ψ.map_source huy) hOp).mdifferentiableAt (by simp)
    have k4 := dAt_comp (g := fun z => (U z, F z)) (f := κ) k2 k1
    have k5 := dAt_comp (g := fun p => L.ex (tvec ψ p)) (f := fun z => (U (κ z), F (κ z))) k3
      (k2.comp y k1)
    have k6 : (dAt w y : E2 →L[ℝ] E) =
        (dAt (fun p => L.ex (tvec ψ p)) (U (κ y), F (κ y)) : E × E →L[ℝ] E).comp
          ((dAt (fun z => (U z, F z)) (κ y) : ℂ →L[ℝ] E × E).comp (dAt κ y : E2 →L[ℝ] ℂ)) := by
      rw [← k4, ← k5]; exact dAt_congr hev
    have k7 : (dAt κ y : E2 →L[ℝ] ℂ) (Dsymm κ (κ y) c) = c := by
      have := hκ.D_Dsymm (κ.map_source hy) c
      rw [hκy] at this; exact this
    rw [k6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, k7, hUF,
      dAt_eq_fderiv (fun z => (U z, F z)), k0.fderiv]
    rfl
  -- the vectors `δ⁻¹`
  set D := Ring.inverse (deltaMap X j' y)
  have hD : ∀ c, D (Dsymm κ (κ y) c) = Dsymm κ (κ y) (strRead κ j' y c) := fun c => by
    have := hκ.Dsymm_D (κ.map_source hy) (D (Dsymm κ (κ y) c))
    rw [hκy] at this; exact this.symm
  have hj : j'.J y (D (Dsymm κ (κ y) c)) = Dsymm κ (κ y) (strRead κ j' y (Complex.I * c)) := by
    have h1 := hκ.Dsymm_I (κ.map_source hy) c
    rw [hκy] at h1
    rw [← hD, h1, deltaMap_inverse_comp]
  have hvp : tvec ψ p = vecAt u η y := htv y huy
  have hΓ : ∀ (t : TangentBundle 𝓘(ℝ, E) Q), t = vecAt u η y →
      ∀ b : E, Ring.inverse (L.transport J t.proj t.2) b =
        Ring.inverse (L.transport J (u y) (η y)) b := by rintro _ rfl b; rfl
  have hJ : ∀ b : E, J.J (L.ex (tvec ψ p)) b = J.J (w y) b := by rw [hvp]; exact fun _ => rfl
  have hq : ψ.symm (ψ (u y)) = u y := ψ.left_inv huy
  have hcr : crSection u J L j' η y (Dsymm κ (κ y) c) =
      Ring.inverse (L.transport J (u y) (η y)) ((1 / 2 : ℝ) •
        ((dAt w y : E2 →L[ℝ] E) (D (Dsymm κ (κ y) c)) +
          J.J (w y) ((dAt w y : E2 →L[ℝ] E) (j'.J y (D (Dsymm κ (κ y) c)))))) := by
    rw [crSection_off hyn]; rfl
  have hA : ∀ v, crFst J L ψ p v = (1 / 2 : ℝ) • rd ψ (ψ.symm (ψ (u y)))
      (Ring.inverse (L.transport J (tvec ψ p).proj (tvec ψ p).2) (dexAt L ψ p v)) := fun v => rfl
  have hB : ∀ v, crSnd J L ψ p v = (1 / 2 : ℝ) • rd ψ (ψ.symm (ψ (u y)))
      (Ring.inverse (L.transport J (tvec ψ p).proj (tvec ψ p).2)
        (J.J (L.ex (tvec ψ p)) (dexAt L ψ p v))) := fun v => rfl
  rw [hcr, hj, hD, hdw, hdw, crTot, hA, hB, hΓ _ hvp, hΓ _ hvp, hJ, hq]
  simp only [map_smul, map_add, smul_add]

end Read

end GWMemoir.General
