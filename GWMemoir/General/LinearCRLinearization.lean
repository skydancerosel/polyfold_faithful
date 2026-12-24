import GWMemoir.General.LinearCRFredholm
import GWMemoir.General.ComplexTransport

/-!
# The linearization of `∂̄_J` along a smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1 and §4.3 (pp. 93–94 and
105 ff.): near a smooth map `u : S → Q` the Cauchy–Riemann section is
`η ↦ Γ(exp_u η, u)⁻¹ ∘ ½ [T(exp_u η) + J(exp_u η) ∘ T(exp_u η) ∘ j]`, with a local addition `exp` of
`Q` and the complex transport `Γ`.  Its derivative `D_u` at `η = 0` is computed in a holomorphic
coordinate `x + iy` of `S` and a chart of `Q`:
`D_u η = ½ (∂_x η + J(u) ∂_y η) + B η`, with `B` smooth, also at the nodal points.

* `chartEx`: `exp` in a chart of `Q`, `Θ(a, 0) = a`, `D₂Θ(a, 0) = id`.
* `transportRead`: `Γ` in a chart of `Q`; `transportRead_eq`.
* `dbarAt J w`: `½ (Tw + J(w) Tw j)`; `crCurve`: the section along the line `ε ↦ ε η`.
* **`crCurve_read`**: its reading; **`hasDerivAt_crCurve`**: the derivative at `ε = 0`.
* **`linearizedCR`**: `D_u` is an operator of Cauchy–Riemann type;
  **`linearizedCR_isScFredholm`**: it is sc-Fredholm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The local addition in a chart -/

section Chart

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)

/-- The tangent vector with the coordinates `(a, w)`. -/
def tvec (p : E × E) : TangentBundle 𝓘(ℝ, E) Q := ⟨ψ.symm p.1, dchartSymm ψ p.1 p.2⟩

/-- `Θ(a, w)`: the local addition in the chart `ψ`. -/
def chartEx (p : E × E) : E := ψ (L.ex (tvec ψ p))

/-- The domain of `Θ`. -/
def exDom : Set (E × E) := {p | p.1 ∈ ψ.target ∧ tvec ψ p ∈ L.O ∧ L.ex (tvec ψ p) ∈ ψ.source}

variable {J L ψ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : E × E}

include hψ

lemma contMDiffAt_tvec (hp : p.1 ∈ ψ.target) :
    ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ (tvec ψ) p :=
  (contMDiffOn_tangentChart_symm hψ).contMDiffAt
    ((tangentChart ψ hψ).open_target.mem_nhds ⟨hp, mem_univ _⟩)

lemma tvec_read {q : Q} (hq : q ∈ ψ.source) (v : E) :
    tvec ψ (ψ q, rd ψ q v) = (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
  (tangentChart ψ hψ).left_inv (x := ⟨q, v⟩) hq

lemma contMDiffAt_exvec (hp : p ∈ exDom L ψ) :
    ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) p :=
  ContMDiffAt.comp (g := L.ex) p (contMDiffAt_ex_of_mem L hp.2.1) (contMDiffAt_tvec hψ hp.1)

lemma exDom_mem_nhds (hp : p ∈ exDom L ψ) : exDom L ψ ∈ 𝓝 p := by
  have h1 : ∀ᶠ q : E × E in 𝓝 p, q.1 ∈ ψ.target :=
    continuous_fst.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hp.1)
  have h2 : ∀ᶠ q in 𝓝 p, tvec ψ q ∈ L.O :=
    (contMDiffAt_tvec hψ hp.1).continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds hp.2.1)
  have h3 : ∀ᶠ q in 𝓝 p, L.ex (tvec ψ q) ∈ ψ.source :=
    (contMDiffAt_exvec hψ hp).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hp.2.2)
  filter_upwards [h1, h2, h3] with q a b c using ⟨a, b, c⟩

/-- `Θ` is smooth. -/
lemma contDiffAt_chartEx (hp : p ∈ exDom L ψ) : ContDiffAt ℝ ∞ (chartEx L ψ) p :=
  (((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hp.2.2).comp p
    (contMDiffAt_exvec hψ hp)).contDiffAt

omit hψ in
lemma tvec_zero (a : E) : tvec ψ (a, 0) = (⟨ψ.symm a, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  rw [tvec]; congr 1; exact map_zero _

omit hψ in
lemma mem_exDom_zero {a : E} (ha : a ∈ ψ.target) : ((a, 0) : E × E) ∈ exDom L ψ := by
  refine ⟨ha, ?_, ?_⟩
  · rw [tvec_zero]; exact L.zero_mem _
  · rw [tvec_zero, L.ex_zero]; exact ψ.map_target ha

omit hψ in
lemma chartEx_zero {a : E} (ha : a ∈ ψ.target) : chartEx L ψ (a, 0) = a := by
  rw [chartEx, tvec_zero, L.ex_zero, ψ.right_inv ha]

/-- The derivative of `Θ` in the second variable is the derivative of `exp`. -/
lemma fderiv_chartEx_snd (hp : p ∈ exDom L ψ) (v : E) :
    fderiv ℝ (chartEx L ψ) p (0, v) =
      rd ψ (L.ex (tvec ψ p)) (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v)) := by
  obtain ⟨a, w⟩ := p
  -- `w ↦ exp(a, w)` in the chart
  have h1 : HasFDerivAt (fun w : E => chartEx L ψ (a, w))
      ((fderiv ℝ (chartEx L ψ) (a, w)).comp (ContinuousLinearMap.inr ℝ E E)) w :=
    ((contDiffAt_chartEx hψ hp).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right a w)
  let A : E →L[ℝ] E := dchartSymm ψ a
  let F : E → Q := fun v => L.ex ⟨ψ.symm a, v⟩
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F (A w) := by
    -- `F = exp ∘ tvec(a, ·) ∘ Tψ`
    have hq : ψ.symm a ∈ ψ.source := ψ.map_target hp.1
    let A' : E →L[ℝ] E := rd ψ (ψ.symm a)
    have e1 : F = fun v => L.ex (tvec ψ (a, A' v)) := funext fun v => by
      have := tvec_read hψ hq v
      rw [ψ.right_inv hp.1] at this
      exact congrArg L.ex this.symm
    have e2 : A' (A w) = w := by
      have := rd_rdInv hψ hq w
      rwa [rdInv, ψ.right_inv hp.1] at this
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun v : E => (a, A' v)) (A w) :=
      (contDiffAt_const.prodMk A'.contDiff.contDiffAt).contMDiffAt
    have h4 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) (a, A' (A w)) := by
      rw [e2]; exact contMDiffAt_exvec hψ hp
    rw [e1]
    exact (ContMDiffAt.comp (A w) h4 h3).mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (F (A w)) :=
    (isSmoothChart_of_mem_maximalAtlas hψ).mdiff hp.2.2
  have h6 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => A w) w :=
    A.differentiableAt.mdifferentiableAt
  have h7 := dAt_comp (g := F) (f := fun w : E => A w) h2 h6
  have h8 := dAt_comp (g := ψ) (f := fun w : E => F (A w)) h5 (h2.comp w h6)
  have h9 : (dAt (fun w : E => A w) w : E →L[ℝ] E) = A := by
    rw [dAt_eq_fderiv]; exact A.fderiv
  rw [h7, h9, dAt_eq_fderiv] at h8
  have h10 := congrArg (fun T : E →L[ℝ] E => T v) (h1.fderiv.symm.trans h8)
  exact h10

lemma fderiv_chartEx_snd_zero {a : E} (ha : a ∈ ψ.target) (v : E) :
    fderiv ℝ (chartEx L ψ) (a, 0) (0, v) = v := by
  have hq : ψ.symm a ∈ ψ.source := ψ.map_target ha
  have h1 := fderiv_chartEx_snd (L := L) hψ (mem_exDom_zero ha) v
  have h2 : ∀ w : E, w = 0 → L.dex (ψ.symm a) w = ContinuousLinearMap.id ℝ E := by
    rintro _ rfl; exact L.deriv_zero _
  have h3 := h2 _ (map_zero (dchartSymm ψ a))
  have h4 : L.ex (tvec ψ (a, 0)) = ψ.symm a := by rw [tvec_zero, L.ex_zero]
  rw [h1]
  change rd ψ (L.ex (tvec ψ (a, 0))) (L.dex (ψ.symm a) (dchartSymm ψ a 0) (dchartSymm ψ a v)) = v
  rw [h3, h4]
  have := rd_rdInv hψ hq v
  rwa [rdInv, ψ.right_inv ha] at this

lemma fderiv_chartEx_zero {a : E} (ha : a ∈ ψ.target) (v w : E) :
    fderiv ℝ (chartEx L ψ) (a, 0) (v, w) = v + w := by
  have hd := ((contDiffAt_chartEx (L := L) hψ (mem_exDom_zero ha)).differentiableAt
    (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun b : E => chartEx L ψ (b, 0))
      ((fderiv ℝ (chartEx L ψ) (a, 0)).comp (ContinuousLinearMap.inl ℝ E E)) a :=
    HasFDerivAt.comp (g := chartEx L ψ) a hd (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (0 : E))
  have h2 : HasFDerivAt (fun b : E => chartEx L ψ (b, 0)) (ContinuousLinearMap.id ℝ E) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq (by
      filter_upwards [ψ.open_target.mem_nhds ha] with b hb using chartEx_zero hb)
  have h3 := congrArg (fun T : E →L[ℝ] E => T v) (h1.unique h2)
  have h4 : fderiv ℝ (chartEx L ψ) (a, 0) (v, 0) = v := h3
  have e : ((v, w) : E × E) = (v, 0) + (0, w) := by simp
  rw [e, map_add, h4, fderiv_chartEx_snd_zero hψ ha]

omit hψ in
variable (J L ψ) in
/-- The transport `Γ` in the chart `ψ`. -/
def transportRead (p : E × E) : E →L[ℝ] E :=
  complexPart (readJ J ψ p.1) (readJ J ψ (chartEx L ψ p))
    ((fderiv ℝ (chartEx L ψ) p).comp (ContinuousLinearMap.inr ℝ E E))

omit hψ in
lemma readJ_apply {q : Q} (hq : q ∈ ψ.source) (v : E) :
    readJ J ψ (ψ q) v = rd ψ q (J.J q (rdInv ψ q v)) := by
  rw [readJ, ψ.left_inv hq]; rfl

/-- **The transport in the chart.** -/
lemma transportRead_eq (hp : p ∈ exDom L ψ) (v : E) :
    transportRead J L ψ p v = rd ψ (L.ex (tvec ψ p))
      (L.transport J (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v)) := by
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target hp.1
  have h1 : ∀ v, readJ J ψ p.1 v = rd ψ (ψ.symm p.1) (J.J (ψ.symm p.1) (dchartSymm ψ p.1 v)) :=
    fun v => rfl
  have h2 : ∀ v, dchartSymm ψ p.1 (rd ψ (ψ.symm p.1) v) = v := fun v => by
    have := rdInv_rd hψ hq v
    rwa [rdInv, ψ.right_inv hp.1] at this
  have h3 : ∀ w, L.transport J (ψ.symm p.1) (dchartSymm ψ p.1 p.2) w = (1 / 2 : ℝ) •
      (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) w - J.J (L.ex (tvec ψ p))
        (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (J.J (ψ.symm p.1) w))) := fun w => rfl
  have h4 : ∀ v, transportRead J L ψ p v = (1 / 2 : ℝ) • (fderiv ℝ (chartEx L ψ) p (0, v) -
      readJ J ψ (chartEx L ψ p) (fderiv ℝ (chartEx L ψ) p (0, readJ J ψ p.1 v))) := fun v => rfl
  rw [h4, h3, fderiv_chartEx_snd hψ hp, fderiv_chartEx_snd hψ hp, h1, h2, chartEx,
    readJ_apply hp.2.2, rdInv_rd hψ hp.2.2, map_smul, map_sub]

omit hψ in
lemma transportRead_zero (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a : E}
    (ha : a ∈ ψ.target) : transportRead J L ψ (a, 0) = 1 := by
  ext v
  rw [transportRead_eq hψ (mem_exDom_zero ha)]
  have h2 : ∀ w : E, w = 0 → L.transport J (ψ.symm a) w = ContinuousLinearMap.id ℝ E := by
    rintro _ rfl; exact L.transport_zero J _
  have h3 := h2 _ (map_zero (dchartSymm ψ a))
  have h4 : L.ex (tvec ψ (a, 0)) = ψ.symm a := by rw [tvec_zero, L.ex_zero]
  change rd ψ (L.ex (tvec ψ (a, 0))) (L.transport J (ψ.symm a) (dchartSymm ψ a 0)
    (dchartSymm ψ a v)) = v
  rw [h3, h4]
  have := rd_rdInv hψ (ψ.map_target ha) v
  rwa [rdInv, ψ.right_inv ha] at this

lemma contDiffAt_transportRead (hp : p ∈ exDom L ψ) :
    ContDiffAt ℝ ∞ (transportRead J L ψ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × E => readJ J ψ p.1) p :=
    (contDiffAt_readJ (J := J) hψ hp.1).comp p contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : E × E => readJ J ψ (chartEx L ψ p)) p :=
    ContDiffAt.comp (g := readJ J ψ) (f := chartEx L ψ) p
      (contDiffAt_readJ (J := J) hψ (ψ.map_source hp.2.2)) (contDiffAt_chartEx hψ hp)
  have h3 : ContDiffAt ℝ ∞ (fun p : E × E =>
      (fderiv ℝ (chartEx L ψ) p).comp (ContinuousLinearMap.inr ℝ E E)) p :=
    ((contDiffAt_chartEx hψ hp).fderiv_right (by simp)).clm_comp contDiffAt_const
  exact contDiff_complexPart.contDiffAt.comp p (h1.prodMk (h2.prodMk h3))

/-! ## 2. The model of the section in the chart -/

omit hψ in
variable (J L ψ) in
/-- `Γ⁻¹ ½ (Θ'(a, w)(p, p₁) + J(Θ(a, w)) Θ'(a, w)(q, q₁))`, at `z = (a, w, (p, p₁), (q, q₁))`. -/
def crModel (z : (E × E) × (E × E) × (E × E)) : E :=
  Ring.inverse (transportRead J L ψ z.1) ((1 / 2 : ℝ) • (fderiv ℝ (chartEx L ψ) z.1 z.2.1 +
    readJ J ψ (chartEx L ψ z.1) (fderiv ℝ (chartEx L ψ) z.1 z.2.2)))

lemma contDiffAt_crModel {z : (E × E) × (E × E) × (E × E)} (hz : z.1 ∈ exDom L ψ)
    (hu : IsUnit (transportRead J L ψ z.1)) : ContDiffAt ℝ ∞ (crModel J L ψ) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : (E × E) × (E × E) × (E × E) =>
      Ring.inverse (transportRead J L ψ z.1)) z := by
    obtain ⟨w, hw⟩ := hu
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (transportRead J L ψ z.1) := by
      have := contDiffAt_ringInverse ℝ (n := ∞) w
      rwa [hw] at this
    exact h2.comp z ((contDiffAt_transportRead hψ hz).comp z contDiffAt_fst)
  have h3 : ContDiffAt ℝ ∞ (fun z : (E × E) × (E × E) × (E × E) => fderiv ℝ (chartEx L ψ) z.1) z :=
    ((contDiffAt_chartEx hψ hz).fderiv_right (by simp)).comp z contDiffAt_fst
  have h4 : ContDiffAt ℝ ∞ (fun z : (E × E) × (E × E) × (E × E) =>
      readJ J ψ (chartEx L ψ z.1)) z :=
    ContDiffAt.comp (g := readJ J ψ) (f := fun z : (E × E) × (E × E) × (E × E) =>
      chartEx L ψ z.1) z (contDiffAt_readJ (J := J) hψ (ψ.map_source hz.2.2))
      ((contDiffAt_chartEx hψ hz).comp z contDiffAt_fst)
  exact h1.clm_apply (((h3.clm_apply contDiffAt_snd.fst).add
    (h4.clm_apply (h3.clm_apply contDiffAt_snd.snd))).const_smul (1 / 2 : ℝ))

lemma crModel_zero {a : E} (ha : a ∈ ψ.target) (p p₁ q q₁ : E) :
    crModel J L ψ ((a, 0), (p, p₁), (q, q₁)) =
      (1 / 2 : ℝ) • ((p + p₁) + readJ J ψ a (q + q₁)) := by
  simp only [crModel]
  rw [transportRead_zero hψ ha, Ring.inverse_one, fderiv_chartEx_zero hψ ha,
    fderiv_chartEx_zero hψ ha, chartEx_zero ha]
  rfl

omit hψ in
variable (J L ψ) in
/-- The term of order zero of the linearization. -/
def crZeroth (a p q : E) : E →L[ℝ] E :=
  (fderiv ℝ (crModel J L ψ) ((a, 0), (p, 0), (q, 0))).comp
    ((ContinuousLinearMap.inl ℝ (E × E) ((E × E) × (E × E))).comp (ContinuousLinearMap.inr ℝ E E))

/-- **The derivative of the model along `ε ↦ (a, ε w, (p, ε p'), (q, ε q'))`.** -/
theorem hasDerivAt_crModel {a : E} (ha : a ∈ ψ.target) (w p p' q q' : E) :
    HasDerivAt (fun ε : ℝ => crModel J L ψ ((a, ε • w), (p, ε • p'), (q, ε • q')))
      ((1 / 2 : ℝ) • (p' + readJ J ψ a q') + crZeroth J L ψ a p q w) 0 := by
  set z₀ : (E × E) × (E × E) × (E × E) := ((a, 0), (p, 0), (q, 0))
  have hd := ((contDiffAt_crModel (J := J) (L := L) (z := z₀) hψ (mem_exDom_zero ha)
    (by rw [transportRead_zero hψ ha]; exact isUnit_one)).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ w p' q' : E, HasDerivAt
      (fun ε : ℝ => (((a, ε • w), (p, ε • p'), (q, ε • q')) : (E × E) × (E × E) × (E × E)))
      ((0, w), (0, p'), (0, q')) 0 := fun w p' q' => by
    have h1 : ∀ v : E, HasDerivAt (fun ε : ℝ => ε • v) v 0 := fun v => by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact ((hasDerivAt_const _ a).prodMk (h1 w)).prodMk
      (((hasDerivAt_const _ p).prodMk (h1 p')).prodMk ((hasDerivAt_const _ q).prodMk (h1 q')))
  have h0 : ∀ w p' q' : E, (((a, (0 : ℝ) • w), (p, (0 : ℝ) • p'), (q, (0 : ℝ) • q')) :
      (E × E) × (E × E) × (E × E)) = z₀ := fun w p' q' => by simp only [zero_smul]; rfl
  have key : ∀ w p' q' : E, HasDerivAt
      (fun ε : ℝ => crModel J L ψ ((a, ε • w), (p, ε • p'), (q, ε • q')))
      (fderiv ℝ (crModel J L ψ) z₀ ((0, w), (0, p'), (0, q'))) 0 := fun w p' q' => by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := crModel J L ψ) ?_ (hline w p' q')
    rw [h0]; exact hd
  have h2 : fderiv ℝ (crModel J L ψ) z₀ ((0, 0), (0, p'), (0, q')) =
      (1 / 2 : ℝ) • (p' + readJ J ψ a q') := by
    refine (key 0 p' q').unique ?_
    have e : (fun ε : ℝ => crModel J L ψ ((a, ε • (0 : E)), (p, ε • p'), (q, ε • q'))) =
        fun ε : ℝ => (1 / 2 : ℝ) • (p + readJ J ψ a q) + ε • ((1 / 2 : ℝ) •
          (p' + readJ J ψ a q')) := funext fun ε => by
      rw [smul_zero, crModel_zero hψ ha, map_add, map_smul]; module
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((1 / 2 : ℝ) • (p' + readJ J ψ a q'))).const_add ((1 / 2 : ℝ) • (p + readJ J ψ a q))
  have e : (((0, w), (0, p'), (0, q')) : (E × E) × (E × E) × (E × E)) =
      ((0, 0), (0, p'), (0, q')) + ((0, w), 0) := by simp
  have h3 := key w p' q'
  rw [e, map_add, h2] at h3
  exact h3

lemma contDiffAt_crZeroth {a : E} (ha : a ∈ ψ.target) (p q : E) :
    ContDiffAt ℝ ∞ (fun z : E × E × E => crZeroth J L ψ z.1 z.2.1 z.2.2) (a, p, q) := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (crModel J L ψ)) ((a, 0), (p, 0), (q, 0)) :=
    (contDiffAt_crModel (J := J) (L := L) (z := ((a, 0), (p, 0), (q, 0))) hψ (mem_exDom_zero ha)
      (by rw [transportRead_zero hψ ha]; exact isUnit_one)).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun z : E × E × E =>
      (((z.1, 0), (z.2.1, 0), (z.2.2, 0)) : (E × E) × (E × E) × (E × E))) (a, p, q) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk
      ((contDiffAt_snd.fst.prodMk contDiffAt_const).prodMk
        (contDiffAt_snd.snd.prodMk contDiffAt_const))
  exact (ContDiffAt.comp (a, p, q) h1 h2).clm_comp contDiffAt_const

end Chart

/-! ## 3. The Cauchy–Riemann section along a line -/

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- `∂̄_J(w) = ½ (Tw + J(w) ∘ Tw ∘ j)` at the point `y`. -/
def dbarAt (J : AlmostComplexStructure E Q) (w : X.S → Q) (y : X.S) : E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • ((dAt w y : E2 →L[ℝ] E) + (J.J (w y)).comp ((dAt w y : E2 →L[ℝ] E).comp (X.j.J y)))

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

variable (u) in
/-- `Γ(exp_u(εη), u)⁻¹ ∘ ∂̄_J(exp_u(ε η))` at the point `y`. -/
def crCurve (η : Section E X) (y : X.S) (ε : ℝ) : E2 →L[ℝ] E :=
  (Ring.inverse (L.transport J (u y) (ε • (η y : E)))).comp
    (dbarAt J (fun z => L.ex ⟨u z, ε • (η z : E)⟩) y)

/-- `ξ ↦ ξ ∘ j + J ξ`. -/
def antiPartMap (J : AlmostComplexStructure E Q) (u : X.S → Q) (y : X.S) :
    (E2 →L[ℝ] E) →L[ℝ] (E2 →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E2 E2 E).flip (X.j.J y) + ContinuousLinearMap.compL ℝ E2 E E (J.J (u y))

lemma antiPartMap_apply (y : X.S) (ξ : E2 →L[ℝ] E) (v : E2) :
    antiPartMap J u y ξ v = ξ (X.j.J y v) + J.J (u y) (ξ v) := rfl

lemma target_sq (q : Q) (v : E) : J.J q (J.J q v) = -v := by
  have := congrArg (fun L : E →L[ℝ] E => L v) (J.sq q)
  simpa using this

lemma antiPartMap_crCurve (η : Section E X) (y : X.S) (ε : ℝ) :
    antiPartMap J u y (crCurve u J L η y ε) = 0 := by
  ext v
  rw [antiPartMap_apply, zero_apply]
  set w : X.S → Q := fun z => L.ex ⟨u z, ε • (η z : E)⟩
  set Γ : E →L[ℝ] E := L.transport J (u y) (ε • (η y : E))
  have hΓ : ∀ a, Γ (J.J (u y) a) = J.J (w y) (Γ a) := fun a =>
    congrArg (fun T : E →L[ℝ] E => T a) (L.transport_comp_J J (u y) (ε • (η y : E)))
  have hinv : ∀ a, J.J (u y) (Ring.inverse Γ a) = Ring.inverse Γ (J.J (w y) a) := fun a => by
    by_cases hu : IsUnit Γ
    · have h1 : ∀ b, Γ (Ring.inverse Γ b) = b := fun b =>
        congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hu)
      have h2 : ∀ b, Ring.inverse Γ (Γ b) = b := fun b =>
        congrArg (fun T : E →L[ℝ] E => T b) (Ring.inverse_mul_cancel _ hu)
      have h3 := hΓ (Ring.inverse Γ a)
      rw [h1] at h3
      rw [← h3, h2]
    · rw [Ring.inverse_non_unit _ hu, zero_apply, zero_apply, map_zero]
  have h0 : ∀ v, crCurve u J L η y ε v = Ring.inverse Γ ((1 / 2 : ℝ) •
      ((dAt w y : E2 →L[ℝ] E) v + J.J (w y) ((dAt w y : E2 →L[ℝ] E) (X.j.J y v)))) := fun v => rfl
  have hj : X.j.J y (X.j.J y v) = -v := by
    have := congrArg (fun L : E2 →L[ℝ] E2 => L v) (X.j.sq y)
    simpa using this
  rw [h0, h0, hinv, hj]
  simp only [map_smul, map_add, target_sq, map_neg]
  module

variable {J L}

/-- **The reading of the section along the line `ε ↦ ε η`**: the model of the chart. -/
theorem crCurve_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) {η : Section E X}
    (hη : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y)) :
    ∀ᶠ ε : ℝ in 𝓝 0, rd ψ (u y) (crCurve u J L η y ε (Dsymm κ (κ y) 1)) =
      crModel J L ψ ((ψ (u y), ε • secRead u ψ η y),
        (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) 1,
          ε • fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) 1),
        (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) Complex.I,
          ε • fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) Complex.I)) := by
  set a := ψ (u y)
  set F := fun z => secRead u ψ η (κ.symm z)
  set U := fun z => ψ (u (κ.symm z))
  have ha : a ∈ ψ.target := ψ.map_source huy
  have h0 := mem_exDom_zero (L := L) ha
  have hκy : κ.symm (κ y) = y := κ.left_inv hy
  have hsm : SmoothNear (fun z => ψ (u z)) y := by
    filter_upwards [eventually_source hu.continuous huy] with z hz
    exact ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z)
  have hU : DifferentiableAt ℝ U (κ y) :=
    (hsm.read hκ hy).self_of_nhds.differentiableAt (by simp)
  -- small `ε`
  have hlim : Tendsto (fun ε : ℝ => (a, ε • secRead u ψ η y)) (𝓝 0) (𝓝 (a, 0)) := by
    have : Continuous fun ε : ℝ => (a, ε • secRead u ψ η y) := by fun_prop
    simpa using this.tendsto 0
  have hunit : ∀ᶠ p in 𝓝 ((a, 0) : E × E), IsUnit (transportRead J L ψ p) :=
    (contDiffAt_transportRead hψ h0).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by
      change IsUnit (transportRead J L ψ (a, 0))
      rw [transportRead_zero hψ ha]; exact isUnit_one))
  filter_upwards [hlim.eventually (exDom_mem_nhds hψ h0), hlim.eventually hunit] with ε h1 h2
  set p : E × E := (a, ε • secRead u ψ η y) with hp
  set w : X.S → Q := fun z => L.ex ⟨u z, ε • (η z : E)⟩ with hw
  have htv : ∀ z, u z ∈ ψ.source →
      tvec ψ (ψ (u z), ε • secRead u ψ η z) = (⟨u z, ε • (η z : E)⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    fun z hz => by
      rw [secRead, ← map_smul]; exact tvec_read hψ hz _
  have hwy : L.ex (tvec ψ p) = w y := by rw [hp, htv y huy]
  have hwy' : w y ∈ ψ.source := hwy ▸ h1.2.2
  -- the curve in coordinates
  set V : ℂ → E := fun z => chartEx L ψ (U z, ε • F z) with hV
  have hFy : F (κ y) = secRead u ψ η y := by change secRead u ψ η (κ.symm (κ y)) = _; rw [hκy]
  have hUy : U (κ y) = a := by change ψ (u (κ.symm (κ y))) = _; rw [hκy]
  have hVd : HasFDerivAt V ((fderiv ℝ (chartEx L ψ) p).comp
      ((fderiv ℝ U (κ y)).prod (ε • fderiv ℝ F (κ y)))) (κ y) := by
    have h3 : HasFDerivAt (chartEx L ψ) (fderiv ℝ (chartEx L ψ) p) (U (κ y), ε • F (κ y)) := by
      rw [hFy, hUy]
      exact ((contDiffAt_chartEx hψ h1).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp (κ y) (g := chartEx L ψ) h3
      (hU.hasFDerivAt.prodMk (hη.hasFDerivAt.const_smul ε))
  have hVy : V (κ y) = ψ (w y) := by
    change chartEx L ψ (U (κ y), ε • F (κ y)) = _
    rw [hFy, hUy, chartEx, hwy]
  have hev : w =ᶠ[𝓝 y] fun z => ψ.symm (V (κ z)) := by
    have hc : ContinuousAt (fun z => (ψ (u z), ε • secRead u ψ η z)) y := by
      have h3 : ContinuousAt (fun z => secRead u ψ η z) y := by
        have h4 : ContinuousAt (fun z => F (κ z)) y :=
          ContinuousAt.comp (g := F) hη.continuousAt (κ.continuousAt hy)
        refine h4.congr ?_
        filter_upwards [κ.open_source.mem_nhds hy] with z hz
        change secRead u ψ η (κ.symm (κ z)) = _
        rw [κ.left_inv hz]
      exact (hsm.self_of_nhds.continuousAt).prodMk (h3.const_smul ε)
    filter_upwards [κ.open_source.mem_nhds hy, eventually_source hu.continuous huy,
      hc.preimage_mem_nhds (exDom_mem_nhds hψ h1)] with z hz huz hzd
    change _ = ψ.symm (chartEx L ψ (ψ (u (κ.symm (κ z))), ε • secRead u ψ η (κ.symm (κ z))))
    rw [κ.left_inv hz, chartEx, ψ.left_inv hzd.2.2, htv z huz]
  have hdw : ∀ c, (dAt w y : E2 →L[ℝ] E) (Dsymm κ (κ y) c) =
      rdInv ψ (w y) (fderiv ℝ (chartEx L ψ) p (fderiv ℝ U (κ y) c, ε • fderiv ℝ F (κ y) c)) :=
    fun c => by
      have k1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ y := hκ.mdiff hy
      have k2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V (κ y) :=
        hVd.differentiableAt.mdifferentiableAt
      have k3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (V (κ y)) :=
        (isSmoothChart_of_mem_maximalAtlas hψ).mdiff_symm (by
          rw [hVy]; exact ψ.map_source hwy')
      have k4 := dAt_comp (g := V) (f := κ) k2 k1
      have k5 := dAt_comp (g := ψ.symm) (f := fun z => V (κ z)) k3 (k2.comp y k1)
      have k6 : (dAt w y : E2 →L[ℝ] E) = (dAt ψ.symm (V (κ y)) : E →L[ℝ] E).comp
          ((dAt V (κ y) : ℂ →L[ℝ] E).comp (dAt κ y : E2 →L[ℝ] ℂ)) := by
        rw [← k4, ← k5]; exact dAt_congr hev
      have k7 : (dAt κ y : E2 →L[ℝ] ℂ) (Dsymm κ (κ y) c) = c := by
        have := hκ.D_Dsymm (κ.map_source hy) c
        rw [hκy] at this; exact this
      rw [k6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, k7, hVy,
        dAt_eq_fderiv V, hVd.fderiv]
      rfl
  have hj : X.j.J y (Dsymm κ (κ y) 1) = Dsymm κ (κ y) Complex.I := by
    have := hκ.Dsymm_I (κ.map_source hy) 1
    rw [mul_one, hκy] at this; exact this.symm
  -- the transport
  set Γ : E →L[ℝ] E := L.transport J (u y) (ε • (η y : E))
  have hΓ : ∀ v, transportRead J L ψ p (rd ψ (u y) v) = rd ψ (w y) (Γ v) := fun v => by
    have k1 := transportRead_eq (J := J) (L := L) (p := p) hψ h1 (rd ψ (u y) v)
    have k2 : ∀ (t : TangentBundle 𝓘(ℝ, E) Q), t = ⟨u y, ε • (η y : E)⟩ → ∀ b : E,
        L.transport J t.proj t.2 b = Γ b := by rintro _ rfl b; rfl
    have k3 := k2 (tvec ψ p) (htv y huy) (dchartSymm ψ a (rd ψ (u y) v))
    have k4 : dchartSymm ψ a (rd ψ (u y) v) = v := rdInv_rd hψ huy v
    rw [k1, hwy]
    refine congrArg _ (k3.trans ?_)
    rw [k4]
  have hΓu : IsUnit Γ := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hb := ContinuousLinearMap.isUnit_iff_bijective.1 h2
    refine ⟨fun v v' h => rd_injective hψ huy (hb.1 ?_), fun v => ?_⟩
    · rw [hΓ, hΓ, h]
    · obtain ⟨b, hb'⟩ := hb.2 (rd ψ (w y) v)
      refine ⟨rdInv ψ (u y) b, rd_injective hψ hwy' ?_⟩
      rw [← hΓ, rd_rdInv hψ huy, hb']
  have hinv : ∀ b, rd ψ (u y) (Ring.inverse Γ b) =
      Ring.inverse (transportRead J L ψ p) (rd ψ (w y) b) := fun b => by
    have k1 : Γ (Ring.inverse Γ b) = b :=
      congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hΓu)
    have k2 : ∀ c, Ring.inverse (transportRead J L ψ p) (transportRead J L ψ p c) = c := fun c =>
      congrArg (fun T : E →L[ℝ] E => T c) (Ring.inverse_mul_cancel _ h2)
    conv_rhs => rw [← k1, ← hΓ, k2]
  have hcr : crCurve u J L η y ε (Dsymm κ (κ y) 1) = Ring.inverse Γ ((1 / 2 : ℝ) •
      ((dAt w y : E2 →L[ℝ] E) (Dsymm κ (κ y) 1) +
        J.J (w y) ((dAt w y : E2 →L[ℝ] E) (X.j.J y (Dsymm κ (κ y) 1))))) := rfl
  rw [hcr, hinv, hj, hdw, hdw, map_smul, map_add, rd_rdInv hψ hwy', ← readJ_apply hwy']
  have hΘ : chartEx L ψ p = ψ (w y) := by rw [chartEx, hwy]
  rw [← hΘ]
  rfl

/-! ## 4. The linearization -/

variable (J L) in
/-- `D_u η` at `y`, the derivative at `ε = 0`. -/
def crLin (u : X.S → Q) (η : Section E X) (y : X.S) : E2 →L[ℝ] E := open Classical in
  if y ∈ nodalPts X then 0 else deriv (crCurve u J L η y) 0

lemma antiPartMap_deriv (η : Section E X) (y : X.S) :
    antiPartMap J u y (deriv (crCurve u J L η y) 0) = 0 := by
  by_cases hd : DifferentiableAt ℝ (crCurve u J L η y) 0
  · have h1 := (antiPartMap J u y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt
    have h2 : (antiPartMap J u y) ∘ (crCurve u J L η y) = fun _ => 0 :=
      funext fun ε => antiPartMap_crCurve J L η y ε
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · rw [deriv_zero_of_not_differentiableAt hd, map_zero]

/-- **The derivative of the Cauchy–Riemann section** along `ε ↦ ε η`, for `η` differentiable at `y`:
it exists, and in a holomorphic coordinate and a chart of `Q` it is
`½ (∂_x η + J(u) ∂_y η) + B η`. -/
theorem hasDerivAt_crCurve (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) {η : Section E X}
    (hη : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y)) :
    HasDerivAt (crCurve u J L η y) (deriv (crCurve u J L η y) 0) 0 ∧
      rd ψ (u y) (deriv (crCurve u J L η y) 0 (Dsymm κ (κ y) 1)) =
        (1 / 2 : ℝ) • (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) 1 +
          readJ J ψ (ψ (u y)) (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) Complex.I)) +
        crZeroth J L ψ (ψ (u y)) (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) 1)
          (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) Complex.I) (secRead u ψ η y) := by
  set JJ := ComplexAlong.of J hu
  have h1 := hasDerivAt_crModel (J := J) (L := L) hψ (ψ.map_source huy) (secRead u ψ η y)
    (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) 1)
    (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) 1)
    (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) Complex.I)
    (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) Complex.I)
  have h2 := h1.congr_of_eventuallyEq (crCurve_read (J := J) (L := L) hu hκ hψ hy huy hη)
  have hanti : ∀ ε, JJ.IsAnti (fun _ => crCurve u J L η y ε) y := fun ε v => by
    have := congrArg (fun T : E2 →L[ℝ] E => T v) (antiPartMap_crCurve (u := u) J L η y ε)
    exact eq_neg_of_add_eq_zero_left this
  have h3 : crCurve u J L η y = fun ε => (reconL κ y 1 (JJ.J y)).comp (rdInv ψ (u y))
      (rd ψ (u y) (crCurve u J L η y ε (Dsymm κ (κ y) 1))) := funext fun ε => by
    rw [ContinuousLinearMap.comp_apply, rdInv_rd hψ huy]
    exact (recon_eq (JJ := JJ) hκ hy one_ne_zero (hanti ε)).symm
  have h4 := ((reconL κ y 1 (JJ.J y)).comp (rdInv ψ (u y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h5 : HasDerivAt (crCurve u J L η y) _ 0 := h4.congr_of_eventuallyEq
    (Eventually.of_forall fun ε => congrFun h3 ε)
  refine ⟨h5.differentiableAt.hasDerivAt, ?_⟩
  rw [h5.deriv, ContinuousLinearMap.comp_apply, reconL_apply, recon_self hκ hy one_ne_zero,
    rd_rdInv hψ huy]

variable (J L) in
/-- **The linearized Cauchy–Riemann operator** `D_u`. -/
def linearizedCR (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    CROperator (ComplexAlong.of J hu) where
  toFun η y := crLin J L u η y
  anti η y hyn v := by
    simp only [crLin, if_neg hyn]
    exact eq_neg_of_add_eq_zero_left
      (congrArg (fun T : E2 →L[ℝ] E => T v) (antiPartMap_deriv (J := J) (L := L) (u := u) η y))
  node η y hyn := if_pos hyn
  formula κ hκ ψ hψ himg := by
    refine ⟨fun y => crZeroth J L ψ (ψ (u y)) (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) 1)
      (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) Complex.I), fun y hy => ?_,
      fun η y hy hyn hη => ?_⟩
    · have hsm : SmoothNear (fun z => ψ (u z)) y := by
        filter_upwards [eventually_source hu.continuous (himg y hy)] with z hz
        exact ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z)
      have h1 := (hsm.read hκ hy).mono fun _ hz => hz.fderiv_right (m := ∞) (by simp)
      filter_upwards [κ.open_source.mem_nhds hy, hsm, (κ.continuousAt hy).eventually h1]
        with z hz h2 h3
      have h4 : ∀ c : ℂ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞
          (fun z => fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ z) c) z := fun c =>
        ((h3.clm_apply contDiffAt_const).contMDiffAt).comp z (hκ.smooth z hz)
      exact (contDiffAt_crZeroth hψ (ψ.map_source (himg z hz)) _ _).contMDiffAt.comp z
        (h2.prodMk_space ((h4 1).prodMk_space (h4 Complex.I)))
    · have h1 := (hasDerivAt_crCurve (J := J) (L := L) hu hκ hψ hy (himg y hy) hη).2
      simp only [formRead, crLin, if_neg hyn]
      rw [h1]
      congr 4
      rw [ComplexAlong.mat, fieldRead, readJ, ψ.left_inv (himg y hy)]; rfl

/-- **Memoir, Chapter 4: `D_u` is sc-Fredholm**, for every nodal surface and every smooth map
`u : S → Q` into an almost complex manifold with `u(x) = u(y)` for the nodal pairs. -/
theorem linearizedCR_isScFredholm {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) :
    IsScFredholm ((linearizedCR J L h.smooth).op h) := (linearizedCR J L h.smooth).isScFredholm h

end GWMemoir.General
