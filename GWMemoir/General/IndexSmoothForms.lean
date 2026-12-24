import GWMemoir.General.IndexOperatorSystem
import GWMemoir.General.LinearCRFredholm

/-!
# Smooth forms on the closed surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).
The `(0,1)`-forms along `u` which are smooth on the closed surface `S`, the nodal points included, and
whose values at the nodal points are replaced by `0`.

* `IsSmoothForm JJ ξ`: these forms, read in the centred charts of `S`; `IsSmoothForm.of_charts`: in
  any other charts.
* **`IsSmoothForm.isForm`**, **`IsSmoothForm.formClass`**: they are of every class `(k, δ)`,
  `0 ≤ δ < 2π`.
* `isSmoothForm_extForm`: extensions of test functions on the cylinder.
* **`dense_isSmoothForm`**: they are dense in `H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-- The reading of `ξ` in the charts `κ`, `ψ` extends smoothly to a neighbourhood of `y`. -/
def SmoothFormAt (u : X.S → Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ : Form E X) (y : X.S) : Prop :=
  ∃ r : X.S → E, SmoothNear r y ∧ ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → formRead u κ ψ ξ z = r z

lemma eventually_anti_near {ξ : Form E X} (h : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (y : X.S) :
    ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → JJ.IsAnti ξ z := Eventually.of_forall h

/-- Independence of the charts. -/
lemma SmoothFormAt.change (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    (ha : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) {κ κ' : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) (hκ' : P1soHolChart X κ') {ψ ψ' : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {y : X.S} (hy : y ∈ κ.source) (hy' : y ∈ κ'.source) (huy : u y ∈ ψ.source)
    (huy' : u y ∈ ψ'.source) (h : SmoothFormAt u κ ψ ξ y) : SmoothFormAt u κ' ψ' ξ y := by
  obtain ⟨r, hr, h1⟩ := h
  refine ⟨_, ((smoothNear_chg hu hψ hψ' huy huy').clm_comp (smoothNear_cmat
    (smoothNear_holFactor hκ hκ' hy hy') (JJ.smoothNear_mat hu.continuous hψ huy))).clm_applyR hr, ?_⟩
  filter_upwards [h1, κ.open_source.mem_nhds hy, eventually_source hu.continuous huy,
    eventually_source hu.continuous huy'] with z h2 h3 h4 h5 hz
  rw [formRead_change hκ hψ hψ' h3 h4 h5 (ha z hz), h2 hz]

variable (JJ) in
/-- **A smooth form on the closed surface**, with the value `0` at the nodal points. -/
structure IsSmoothForm (ξ : Form E X) : Prop where
  anti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y
  node : ∀ y ∈ nodalPts X, ξ y = 0
  read : ∀ y, SmoothFormAt u (ctr y) (chartAt E (u y)) ξ y

namespace IsSmoothForm

lemma zero : IsSmoothForm JJ (0 : Form E X) where
  anti y _ v := by simp
  node _ _ := rfl
  read y := ⟨fun _ => 0, SmoothNear.const 0, Eventually.of_forall fun z _ => by simp [formRead]⟩

lemma add {ξ ξ' : Form E X} (h : IsSmoothForm JJ ξ) (h' : IsSmoothForm JJ ξ') :
    IsSmoothForm JJ (ξ + ξ') where
  anti y hy := (h.anti y hy).add (h'.anti y hy)
  node y hy := by rw [Pi.add_apply, h.node y hy, h'.node y hy, add_zero]
  read y := by
    obtain ⟨r, hr, h1⟩ := h.read y
    obtain ⟨r', hr', h1'⟩ := h'.read y
    refine ⟨fun z => r z + r' z, hr.add hr', ?_⟩
    filter_upwards [h1, h1'] with z h2 h3 hz
    rw [← h2 hz, ← h3 hz]
    simp only [formRead, Pi.add_apply, add_apply, map_add]

lemma sum {ι : Type*} (s : Finset ι) {ξ : ι → Form E X} (h : ∀ i ∈ s, IsSmoothForm JJ (ξ i)) :
    IsSmoothForm JJ (∑ i ∈ s, ξ i) :=
  Finset.sum_induction ξ (IsSmoothForm JJ) (fun _ _ => add) zero h

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X} (h : IsSmoothForm JJ ξ)
  {k : ℕ} {δ : ℝ}

include hu h in
/-- The reading on a patch, by the value on `∂_s`. -/
lemma ptAt_formFun (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) (a : Patch E u) {y : X.S}
    (hy : y ∈ a.κ.source) : a.PtAt k δ (a.formFun ξ) y := by
  obtain ⟨r, hr, h1⟩ := (h.read y).change hu h.anti (ctr_hol y) a.hol (chartAt_mem (u y)) a.mem
    (mem_ctr y) hy (mem_chart_source E (u y)) (a.image y hy)
  have h2 : SmoothNear (fun z => cmat (-2 * π * a.κ z) (JJ.mat a.ψ z) (r z)) y :=
    (smoothNear_cmat (Patch.smoothNear_κ hy)
      (Patch.smoothNear_mat (JJ := JJ) hu.continuous hy)).clm_applyR hr
  refine (Patch.PtAt.of_smooth hy h2 (fun hyn => ?_) hδ hδ').congr hy ?_
  · rw [(a.node y hy).2 hyn, mul_zero, cmat_apply]; simp
  · filter_upwards [h1, a.κ.open_source.mem_nhds hy] with z h3 h4 h5
    rw [Patch.formFun_eq h4 (h.anti z h5), h3 h5]

include hu h in
/-- **Smooth forms are of every class** `(k, δ)`, `0 ≤ δ < 2π`. -/
theorem formClass (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) : FormClass u k δ ξ := by
  refine ⟨fun y hyn => ?_, fun y hyn => ?_⟩ <;>
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  · exact Patch.formReg_of_ptAt hu.continuous h.anti hy hyn (h.ptAt_formFun hu hδ hδ' a hy)
  · exact Patch.formEnd_of_ptAt hy hyn (h.ptAt_formFun hu hδ hδ' a hy)

include hu h in
theorem isForm : IsForm JJ ξ where
  anti := h.anti
  node := h.node
  cont y hy := ((h.formClass (k := 2) hu le_rfl (by positivity)).1 y hy).cont

end IsSmoothForm

/-! ## Test functions on the cylinder -/

/-- A smooth periodic function on the cylinder, as a function of `z = e^{-2π(s+it)}`. -/
lemma contDiffAt_polInv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ → V}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ s t, G (s, t + 1) = G (s, t)) {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => G (polInv z)) z₀ := by
  set p₀ := polInv z₀
  let p : ℂ → ℝ × ℝ := fun z => (p₀.1 - (Complex.log (z / z₀)).re / (2 * π),
    p₀.2 - (Complex.log (z / z₀)).im / (2 * π))
  have h1 : ContDiffAt ℝ ∞ (fun z => Complex.log (z / z₀)) z₀ := by
    have h2 : ContDiffAt ℂ ∞ Complex.log (z₀ / z₀) := by
      rw [div_self hz]; exact Complex.contDiffAt_log Complex.one_mem_slitPlane
    exact (ContDiffAt.comp (f := fun z : ℂ => z / z₀) z₀ h2 (contDiffAt_id.div_const z₀)).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ p z₀ :=
    (contDiffAt_const.sub ((Complex.reCLM.contDiff.contDiffAt.comp z₀ h1).div_const _)).prodMk
      (contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.comp z₀ h1).div_const _))
  refine (hG.contDiffAt.comp z₀ h3).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with z hz'
  have h4 : expPolar (p z) = z := by
    have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have h5 : expPolar p₀ = z₀ := expPolar_polInv hz
    have h6 : expPolar (p z) = expPolar p₀ * Complex.exp (Complex.log (z / z₀)) := by
      simp only [expPolar]
      rw [← Complex.exp_add]
      congr 1
      conv_rhs => rw [← Complex.re_add_im (Complex.log (z / z₀))]
      simp only [p]
      push_cast
      field_simp
      ring
    rw [h6, h5, Complex.exp_log (div_ne_zero hz' hz), mul_div_cancel₀ _ hz]
  rw [comp_apply, ← per_polInv hper (p z), h4]

/-- **The extension of a test function is a smooth form.** -/
theorem isSmoothForm_extForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (a : Patch E u) {χ : X.S → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ a.κ.source) {G : ℝ × ℝ → E}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (hsupp : ∃ R, ∀ s t, R < |s| → G (s, t) = 0) : IsSmoothForm JJ (a.extForm JJ χ G) := by
  have ha : ∀ y ∉ nodalPts X, JJ.IsAnti (a.extForm JJ χ G) y := fun y hyn v => by
    by_cases hy : y ∈ a.κ.source
    · simp only [Patch.extForm, Patch.formOf, if_pos (And.intro hy hyn)]
      exact recon_anti a.hol hy _ _ v
    · simp only [Patch.extForm, Patch.formOf, if_neg fun h : y ∈ a.κ.source ∧ y ∉ nodalPts X => hy h.1]
      simp
  have hz : ∀ y, (∀ᶠ z in 𝓝 y, z ∉ nodalPts X → a.extForm JJ χ G z = 0) →
      SmoothFormAt u (ctr y) (chartAt E (u y)) (a.extForm JJ χ G) y := fun y h => by
    refine ⟨fun _ => 0, SmoothNear.const 0, ?_⟩
    filter_upwards [h] with z hz hzn
    rw [formRead, hz hzn]; simp
  refine ⟨ha, fun y hyn => if_neg fun h => h.2 hyn, fun y => ?_⟩
  by_cases hy : y ∈ a.κ.source
  swap
  · refine hz y ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hy (hχs h)] with z hz _
    exact Patch.formOf_zero (by rw [image_eq_zero_of_notMem_tsupport hz, zero_smul])
  by_cases hyn : y ∈ nodalPts X
  · refine hz y ?_
    obtain ⟨R, hR⟩ := hsupp
    have h0 : ‖a.κ y‖ < Real.exp (-2 * Real.pi * R) := by
      rw [(a.node y hy).2 hyn, norm_zero]; exact Real.exp_pos _
    filter_upwards [a.κ.open_source.mem_nhds hy,
      (a.κ.continuousAt hy).norm.eventually (isOpen_Iio.mem_nhds h0)] with z hz hz' hzn
    refine Patch.formOf_zero ?_
    have h1 : R < (a.coord z).1 := by
      refine lt_of_norm_expPolar_lt ?_
      rw [Patch.expPolar_coord hz hzn]; exact hz'
    rw [Patch.push_of_mem hz hzn, ← Prod.mk.eta (p := a.coord z), hR _ _ (h1.trans_le (le_abs_self _)),
      smul_zero]
  · refine SmoothFormAt.change (κ := a.κ) (ψ := a.ψ) hu ha a.hol (ctr_hol y) a.mem (chartAt_mem (u y))
      hy (mem_ctr y) (a.image y hy) (mem_chart_source E (u y)) ?_
    have h1 : SmoothNear (fun z => χ z • G (polInv (a.κ z))) y := by
      have h2 : SmoothNear (fun z => G (polInv (a.κ z))) y := by
        filter_upwards [a.κ.open_source.mem_nhds hy, eventually_off hyn] with z hz hzn
        exact (contDiffAt_polInv hG hper (Patch.ne_zero hz hzn)).contMDiffAt.comp z (a.hol.smooth z hz)
      exact SmoothNear.smul_real (Eventually.of_forall fun z => hχ z) h2
    refine ⟨_, (smoothNear_cmat (Patch.smoothNear_κ_inv hy hyn)
      (Patch.smoothNear_mat (JJ := JJ) hu.continuous hy)).clm_applyR h1, ?_⟩
    filter_upwards [a.κ.open_source.mem_nhds hy] with z hz hzn
    rw [Patch.extForm, Patch.formRead_formOf hz hzn, Patch.push_of_mem hz hzn]
    rfl

/-! ## Density -/

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

variable (JJ) in
/-- **The smooth forms are dense.** -/
theorem dense_isSmoothForm (h : IsCentre A δ) :
    Dense {w : h.forms JJ 0 | IsSmoothForm JJ (h.form JJ w)} := by
  classical
  intro v
  have hu := h.smooth
  have hA := h.sep
  have hd := Neck.δ_nonneg δ h.pos.le h.mono 0
  obtain ⟨ξ, hξ, hr⟩ : ∃ ξ : Form E X, IsForm JJ ξ ∧
    HolAtlas.IsFormRep (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) (n := 0) ξ v.1 := v.2
  have hcl := formClass_of_rep hu hA hξ hr
  obtain ⟨C⟩ := exists_crCover hu.continuous JJ
  -- the pieces
  have hG : ∀ i, CylClass (2 + 0) (δ 0)
      ((C.a i).pull fun y => C.ρ i y • (C.a i).formFun ξ y) := fun i =>
    Patch.cylClass_pull Patch.isCompact_tsupport' (C.supp_ρ i) Patch.smul_zero_off
      (fun y hy => (Patch.ptAt_formFun hu hξ.anti hcl hy).cut (C.smooth_ρ i) hy) hd
  choose t ht using fun i => fun l => ((hG i).cls (p1wiCo E l)).2
  choose T hT using fun i => exists_extOp (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) hu hA
    (C.a i).toPatch (C.smooth_χ i) (C.supp_χ i) 0
  have hv' : ∑ i, T i (t i) = v.1 := by
    refine HolAtlas.IsFormRep.unique (isFormRep_sum _ _ _ fun i => hT i (t i)) ?_
    rw [sum_extForm C hξ _ fun i p hp => ?_]
    · exact hr
    · rw [valAt_eq _ (hG i).cont (hG i).per (ht i), Patch.pull_of_mem hp]
  -- the approximation
  let Ψ : (C.ι → Fin (finrank ℝ E) → H (2 + 0) hd) → (A.formBlocks δ h.pos.le h.mono) 0 :=
    fun w => ∑ i, T i (w i)
  have hΨ : Continuous Ψ :=
    continuous_finsetSum _ fun i _ => (T i).continuous.comp (continuous_apply i)
  let D : Set (H (2 + 0) hd) := {x | ∃ (φ : ℝ × ℝ → ℝ) (hφ : IsTest φ), toH (2 + 0) hd hφ = x}
  have hD : Dense D := (dense_test (2 + 0) hd).mono fun x hx => by
    obtain ⟨φ, hφ, h⟩ := hx; exact ⟨φ, hφ, h.symm⟩
  have hDD : Dense (univ.pi fun _ : C.ι => univ.pi fun _ : Fin (finrank ℝ E) => D) :=
    dense_pi univ fun _ _ => dense_pi univ fun _ _ => hD
  refine closure_subtype.2 ?_
  change v.1 ∈ _
  rw [← hv']
  refine map_mem_closure (f := Ψ) hΨ (hDD t) fun w hw => ?_
  choose φ hφ hw' using fun i l => hw i (mem_univ i) l (mem_univ l)
  have hw2 : w = fun i l => toH (2 + 0) hd (hφ i l) := funext fun i => funext fun l => (hw' i l).symm
  have hs : ∀ i, IsSmoothForm JJ
      ((C.a i).extForm JJ (C.χ i) fun p => ∑ l, φ i l p • finBasis ℝ E l) := fun i => by
    refine isSmoothForm_extForm hu (C.a i).toPatch (C.smooth_χ i) (C.supp_χ i)
      (ContDiff.sum fun l _ => (hφ i l).smooth.smul contDiff_const)
      (fun s t => by simp only [(hφ i _).periodic]) ?_
    choose R hR using fun l => (hφ i l).bddSupp
    refine ⟨∑ l, |R l|, fun s t hs => Finset.sum_eq_zero fun l _ => ?_⟩
    rw [hR l s t (((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |R l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))).trans_lt hs), zero_smul]
  have hsum := IsSmoothForm.sum Finset.univ fun i _ => hs i
  have hrep : HolAtlas.IsFormRep (∑ i, (C.a i).extForm JJ (C.χ i) fun p => ∑ l, φ i l p • finBasis ℝ E l)
      (Ψ w) := isFormRep_sum _ _ _ fun i => by
    have := hT i (w i)
    rw [hw2] at this ⊢
    simpa only [valAt_toH _ _ (hφ i)] using this
  refine ⟨⟨Ψ w, ⟨_, hsum.isForm hu, hrep⟩⟩, ?_, rfl⟩
  have e : h.form JJ ⟨Ψ w, ⟨_, hsum.isForm hu, hrep⟩⟩ = _ :=
    toForm_eq (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep
      (hsum.isForm hu) hrep
  exact (congrArg (IsSmoothForm JJ) e).mpr hsum

end GWMemoir.General
