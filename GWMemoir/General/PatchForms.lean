import GWMemoir.General.PatchCalculus

/-!
# Derivatives, sections and forms on a patch

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (pp. 105–117).  Local
operators of Cauchy–Riemann type in the polar coordinates of a patch, and the passage between
functions on a patch and sections, `(0,1)`-forms along `u`.

* `Patch.dS f`, `Patch.dT f`: the derivatives `∂_s`, `∂_t` in the polar coordinates, as functions on
  the patch: `Patch.fderiv_pt`; **`Patch.ptAt_dS`**, **`Patch.ptAt_dT`**: class `(k+1, δ)` to class
  `(k, δ)`, `k ≥ 2`; `Patch.dS_mul`, `Patch.dS_node`.
* `Patch.dbar M f = ½ (∂_s f + M ∂_t f)`.
* `Patch.secOf f`, `Patch.formOf 𝒥 f`: the section, the anti-linear form with the reading `f`;
  `Patch.formFun ξ`: the reading of a form, by its value on `∂_s`; **`Patch.secClass_secOf`**,
  **`Patch.formClass_formOf`**, **`Patch.ptAt_formFun`**, `Patch.ptAt_secRead`: their classes.
* `exists_cut`: smooth cut-off functions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **Cut-off functions**: `χ = 1` near the closed set `K`, with support in the open set `U`. -/
theorem exists_cut {K U : Set X.S} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ y ∈ K, ∀ᶠ z in 𝓝 y, χ z = 1) ∧
      tsupport χ ⊆ U := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨f, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E2)
    (s := K) (t := V) hK (by rwa [hV.interior_eq])
  refine ⟨f, f.contMDiff, fun y hy => ?_, (closure_mono fun y hy => ?_).trans hVU⟩
  · exact (Filter.eventually_iff_exists_mem.1 h1).elim fun W hW =>
      (Filter.eventually_of_mem (nhds_le_nhdsSet hy hW.1) hW.2)
  · by_contra hyV
    exact hy (h2 y hyV)

namespace Patch

variable {a : Patch E u} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} {δ : ℝ}

/-! ## 1. The derivatives in polar coordinates -/

variable (a) in
/-- `f` read in the coordinate `κ` is differentiable at `y`. -/
def DiffAt (f : X.S → V) (y : X.S) : Prop := DifferentiableAt ℝ (fun z => f (a.κ.symm z)) (a.κ y)

variable (a) in
/-- `∂_s f` in the polar coordinates `κ⁻¹(e^{-2π(s+it)})`. -/
def dS (f : X.S → V) (y : X.S) : V := fderiv ℝ (fun z => f (a.κ.symm z)) (a.κ y) (-2 * π * a.κ y)

variable (a) in
/-- `∂_t f` in the polar coordinates `κ⁻¹(e^{-2π(s+it)})`. -/
def dT (f : X.S → V) (y : X.S) : V :=
  fderiv ℝ (fun z => f (a.κ.symm z)) (a.κ y) (Complex.I * (-2 * π * a.κ y))

lemma tendsto_symm {y : X.S} (hy : y ∈ a.κ.source) : Tendsto a.κ.symm (𝓝 (a.κ y)) (𝓝 y) := by
  have := a.κ.continuousAt_symm (a.κ.map_source hy)
  rwa [ContinuousAt, a.κ.left_inv hy] at this

lemma read_congr {f g : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : f =ᶠ[𝓝 y] g) :
    (fun z => f (a.κ.symm z)) =ᶠ[𝓝 (a.κ y)] fun z => g (a.κ.symm z) := (tendsto_symm hy).eventually h

lemma DiffAt.congr {f g : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (hf : a.DiffAt f y)
    (h : f =ᶠ[𝓝 y] g) : a.DiffAt g y := DifferentiableAt.congr_of_eventuallyEq hf (read_congr hy h).symm

lemma dS_congr {f g : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : f =ᶠ[𝓝 y] g) :
    a.dS f y = a.dS g y := by rw [dS, dS, (read_congr hy h).fderiv_eq]

lemma dT_congr {f g : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : f =ᶠ[𝓝 y] g) :
    a.dT f y = a.dT g y := by rw [dT, dT, (read_congr hy h).fderiv_eq]

lemma _root_.GWMemoir.General.SmoothNear.diffAt {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source)
    (h : SmoothNear f y) : a.DiffAt f y :=
  (h.read a.hol hy).self_of_nhds.differentiableAt (by simp)

lemma DiffAt.add {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.DiffAt (fun z => f z + g z) y := DifferentiableAt.add hf hg

lemma DiffAt.sub {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.DiffAt (fun z => f z - g z) y := DifferentiableAt.sub hf hg

lemma DiffAt.clm {M : X.S → V →L[ℝ] W} {f : X.S → V} {y : X.S} (hM : a.DiffAt M y)
    (hf : a.DiffAt f y) : a.DiffAt (fun z => M z (f z)) y := DifferentiableAt.clm_apply hM hf

lemma dS_add {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.dS (fun z => f z + g z) y = a.dS f y + a.dS g y := by
  rw [dS, fderiv_fun_add hf hg]; rfl

lemma dT_add {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.dT (fun z => f z + g z) y = a.dT f y + a.dT g y := by
  rw [dT, fderiv_fun_add hf hg]; rfl

lemma dS_sub {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.dS (fun z => f z - g z) y = a.dS f y - a.dS g y := by
  rw [dS, fderiv_fun_sub hf hg]; rfl

lemma dT_sub {f g : X.S → V} {y : X.S} (hf : a.DiffAt f y) (hg : a.DiffAt g y) :
    a.dT (fun z => f z - g z) y = a.dT f y - a.dT g y := by
  rw [dT, fderiv_fun_sub hf hg]; rfl

lemma dS_const (c : V) (y : X.S) : a.dS (fun _ => c) y = 0 := by
  rw [dS, fderiv_const_apply]; rfl

lemma dT_const (c : V) (y : X.S) : a.dT (fun _ => c) y = 0 := by
  rw [dT, fderiv_const_apply]; rfl

/-- The product rule. -/
lemma dS_mul {M : X.S → V →L[ℝ] W} {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source)
    (hM : a.DiffAt M y) (hf : a.DiffAt f y) :
    a.dS (fun z => M z (f z)) y = M y (a.dS f y) + a.dS M y (f y) := by
  have h := fderiv_clm_apply hM hf
  rw [dS, h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    a.κ.left_inv hy, dS]

lemma dT_mul {M : X.S → V →L[ℝ] W} {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source)
    (hM : a.DiffAt M y) (hf : a.DiffAt f y) :
    a.dT (fun z => M z (f z)) y = M y (a.dT f y) + a.dT M y (f y) := by
  have h := fderiv_clm_apply hM hf
  rw [dT, h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    a.κ.left_inv hy, dT]

/-- The derivatives of a function on the patch vanish at the nodal point. -/
lemma dS_node {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∈ nodalPts X) :
    a.dS f y = 0 := by rw [dS, (a.node y hy).2 hyn, mul_zero, map_zero]

lemma dT_node {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∈ nodalPts X) :
    a.dT f y = 0 := by rw [dT, (a.node y hy).2 hyn, mul_zero, mul_zero, map_zero]

lemma smoothNear_of_read {f : X.S → V} {g : ℂ → V} {y : X.S} (hy : y ∈ a.κ.source)
    (hg : ∀ᶠ z in 𝓝 (a.κ y), ContDiffAt ℝ ∞ g z) (h : ∀ᶠ z in 𝓝 y, f z = g (a.κ z)) :
    SmoothNear f y := by
  filter_upwards [(a.κ.continuousAt hy).eventually hg, a.κ.open_source.mem_nhds hy,
    eventually_eventually_nhds.2 h] with z h1 h2 h3
  exact (h1.contMDiffAt.comp z (a.hol.smooth z h2)).congr_of_eventuallyEq h3

lemma contDiffAt_fderiv_read {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : SmoothNear f y) :
    ∀ᶠ z in 𝓝 (a.κ y), ContDiffAt ℝ ∞ (fderiv ℝ fun z => f (a.κ.symm z)) z :=
  (h.read a.hol hy).mono fun _ hz => hz.fderiv_right (by simp)

lemma smoothNear_dS {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : SmoothNear f y) :
    SmoothNear (a.dS f) y := by
  refine smoothNear_of_read hy (g := fun z => fderiv ℝ (fun z => f (a.κ.symm z)) z (-2 * π * z)) ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [contDiffAt_fderiv_read hy h] with z hz
  exact hz.clm_apply (contDiffAt_const.mul contDiffAt_id)

lemma smoothNear_dT {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (h : SmoothNear f y) :
    SmoothNear (a.dT f) y := by
  refine smoothNear_of_read hy
    (g := fun z => fderiv ℝ (fun z => f (a.κ.symm z)) z (Complex.I * (-2 * π * z))) ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [contDiffAt_fderiv_read hy h] with z hz
  exact hz.clm_apply (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))

/-- **The chain rule**: `dS f`, `dT f` are the derivatives of `f(κ⁻¹(e^{-2π(s+it)}))`. -/
theorem hasFDerivAt_pt {f : X.S → V} {p : ℝ × ℝ} (hp : p ∈ a.dom) (hf : a.DiffAt f (a.pt p)) :
    DifferentiableAt ℝ (fun q => f (a.pt q)) p ∧
      fderiv ℝ (fun q => f (a.pt q)) p (1, 0) = a.dS f (a.pt p) ∧
      fderiv ℝ (fun q => f (a.pt q)) p (0, 1) = a.dT f (a.pt p) := by
  have h1 : HasFDerivAt (fun z => f (a.κ.symm z)) (fderiv ℝ (fun z => f (a.κ.symm z)) (a.κ (a.pt p)))
      (expPolar p) := by
    have := DifferentiableAt.hasFDerivAt hf
    rwa [κ_pt hp] at this ⊢
  have h2 := h1.comp p (areaP_hasFDerivAt_expPolar p)
  have h3 : fderiv ℝ (fun q => f (a.pt q)) p = _ := h2.fderiv
  refine ⟨h2.differentiableAt, ?_, ?_⟩
  · rw [h3, dS]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, areaPLin_apply, κ_pt hp]
    congr 1; simp; ring
  · rw [h3, dT]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, areaPLin_apply, κ_pt hp]
    congr 1; simp; ring

/-- Functions of class `k ≥ 3` on the patch are differentiable off the nodes. -/
theorem diffAt_of_ptAt (hk : 3 ≤ k) {f : X.S → V} (h : ∀ y ∈ a.κ.source, a.PtAt k δ f y) {y : X.S}
    (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) : a.DiffAt f y := by
  set O : Set ℂ := {z | z ∈ a.κ.target ∧ a.κ.symm z ∈ (nodalPts X)ᶜ}
  have hO : O ∈ 𝓝 (a.κ y) := inter_mem (a.κ.open_target.mem_nhds (a.κ.map_source hy))
    ((tendsto_symm hy) ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hyn))
  have h1 : ∀ z ∈ O, SobInvAt sobInv_Lℂ k (fun z => f (a.κ.symm z)) z := fun z hz =>
    (hloc_iff_chart a.hol hz.1 f).1 ((h _ (a.κ.map_target hz.1)).1 hz.2)
  exact (areaH_contDiffAt_of_sobInvAt sobInv_Lℂ hk hO
    (fun z hz => (h1 z hz).1.continuousWithinAt) (h1 _ (mem_of_mem_nhds hO))).differentiableAt
    one_ne_zero

/-- The derivatives of the function on the cylinder, for functions with compact support. -/
lemma fderiv_pull {f : X.S → V} {K : Set X.S} (hK : IsCompact K) (hKs : K ⊆ a.κ.source)
    (hf : ∀ y ∉ K, f y = 0) (hd : ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt f y) (p : ℝ × ℝ) :
    fderiv ℝ (a.pull f) p (1, 0) = a.pull (a.dS f) p ∧
      fderiv ℝ (a.pull f) p (0, 1) = a.pull (a.dT f) p := by
  by_cases hp : p ∈ a.dom
  · obtain ⟨-, h1, h2⟩ := hasFDerivAt_pt hp (hd _ (pt_mem hp) (pt_off hp))
    rw [(pull_eventuallyEq hp).fderiv_eq, pull_of_mem hp, pull_of_mem hp]
    exact ⟨h1, h2⟩
  · rw [(pull_eventually_zero hK hKs hf hp).fderiv_eq, pull_of_notMem hp, pull_of_notMem hp,
      fderiv_const_apply]
    exact ⟨rfl, rfl⟩

theorem ptAt_dST (hk : 2 ≤ k) (hδ : 0 ≤ δ) {f : X.S → V}
    (h : ∀ y ∈ a.κ.source, a.PtAt (k + 1) δ f y) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (a.dS f) y ∧ a.PtAt k δ (a.dT f) y := by
  obtain ⟨χ, hχ, hχ1, hχs⟩ := exists_cut (X := X) isClosed_singleton a.κ.open_source
    (singleton_subset_iff.2 hy)
  have hχn : ∀ z, SmoothNear (fun z => χ z • ContinuousLinearMap.id ℝ V) z := fun z =>
    Eventually.of_forall fun w => (hχ w).smul contMDiffAt_const
  set g : X.S → V := fun z => (χ z • ContinuousLinearMap.id ℝ V) (f z)
  have hg0 : ∀ z ∉ tsupport χ, g z = 0 := fun z hz => by
    simp only [g, image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_apply]
  have hgc : ∀ z ∈ a.κ.source, a.PtAt (k + 1) δ g z := fun z hz => (h z hz).mul hz (hχn z)
  have hK : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  have hC := cylClass_pull hK hχs hg0 hgc hδ
  have hd := fderiv_pull hK hχs hg0 fun z hz hzn => diffAt_of_ptAt (by omega) hgc hz hzn
  have hfg : ∀ᶠ z in 𝓝 y, g =ᶠ[𝓝 z] f := by
    refine eventually_eventually_nhds.2 ?_
    filter_upwards [hχ1 y rfl] with z hz
    simp only [g, hz, one_smul, ContinuousLinearMap.id_apply]
  have hs := a.κ.open_source.mem_nhds hy
  refine ⟨(ptAt_of_pt (f := a.dS g) (hC.fderiv_s hk).half (fun p hp => ?_) hy).congr hy ?_,
    (ptAt_of_pt (f := a.dT g) (hC.fderiv_t hk).half (fun p hp => ?_) hy).congr hy ?_⟩
  · rw [(hd p).1, pull_of_mem hp]
  · filter_upwards [hfg, hs] with z hz hzs _ using dS_congr hzs hz
  · rw [(hd p).2, pull_of_mem hp]
  · filter_upwards [hfg, hs] with z hz hzs _ using dT_congr hzs hz

/-- **`∂_s` maps the class `(k + 1, δ)` to the class `(k, δ)`**, `k ≥ 2`. -/
theorem ptAt_dS (hk : 2 ≤ k) (hδ : 0 ≤ δ) {f : X.S → V}
    (h : ∀ y ∈ a.κ.source, a.PtAt (k + 1) δ f y) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (a.dS f) y := (ptAt_dST hk hδ h hy).1

/-- **`∂_t` maps the class `(k + 1, δ)` to the class `(k, δ)`**, `k ≥ 2`. -/
theorem ptAt_dT (hk : 2 ≤ k) (hδ : 0 ≤ δ) {f : X.S → V}
    (h : ∀ y ∈ a.κ.source, a.PtAt (k + 1) δ f y) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (a.dT f) y := (ptAt_dST hk hδ h hy).2

variable (a) in
/-- `½ (∂_s f + M ∂_t f)`. -/
def dbar (M : X.S → E →L[ℝ] E) (f : X.S → E) (y : X.S) : E :=
  (1 / 2 : ℝ) • (a.dS f y + M y (a.dT f y))

/-! ## 2. Sections and forms with a given reading -/

variable (a) in
/-- The section with the reading `f` on the patch, `0` outside. -/
def secOf (f : X.S → E) : Section E X := fun y => open Classical in
  if y ∈ a.κ.source then rdInv a.ψ (u y) (f y) else (0 : E)

variable (a) in
/-- The anti-linear form with the reading `f` on the patch, `0` outside and at the nodal point. -/
def formOf (JJ : ComplexAlong (E := E) u) (f : X.S → E) : Form E X := fun y => open Classical in
  if y ∈ a.κ.source ∧ y ∉ nodalPts X then
    recon a.κ y (-2 * π * a.κ y) (JJ.J y) (rdInv a.ψ (u y) (f y)) else 0

variable (a) in
/-- The reading of a form on the patch, by its value on `∂_s`. -/
def formFun (ξ : Form E X) (y : X.S) : E :=
  rd a.ψ (u y) (ξ y (Dsymm a.κ (a.κ y) (-2 * π * a.κ y)))

lemma formFun_pt (ξ : Form E X) {p : ℝ × ℝ} (hp : p ∈ a.dom) :
    a.formFun ξ (a.pt p) = polarRead u a.κ a.ψ ξ p := by
  rw [formFun, κ_pt hp]; rfl

lemma secRead_secOf {f : X.S → E} {y : X.S} (hy : y ∈ a.κ.source) :
    secRead u a.ψ (a.secOf f) y = f y := by
  rw [secRead, secOf, if_pos hy, rd_rdInv a.mem (a.image y hy)]

lemma secOf_secRead {η : Section E X} {y : X.S} (hy : y ∈ a.κ.source) :
    a.secOf (secRead u a.ψ η) y = η y := by
  rw [secOf, if_pos hy, secRead, rdInv_rd a.mem (a.image y hy)]

lemma secOf_smul (ρ : X.S → ℝ) (η : Section E X) (hρ : tsupport ρ ⊆ a.κ.source) (y : X.S) :
    a.secOf (fun z => ρ z • secRead u a.ψ η z) y = ρ y • η y := by
  by_cases hy : y ∈ a.κ.source
  · rw [secOf, if_pos hy, map_smul, secRead, rdInv_rd a.mem (a.image y hy)]
  · rw [secOf, if_neg hy, image_eq_zero_of_notMem_tsupport fun h => hy (hρ h)]
    exact (zero_smul ℝ _).symm

variable {JJ : ComplexAlong (E := E) u}

lemma factor_ne {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    (-2 * π * a.κ y : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (ne_zero hy hyn)

lemma formFun_formOf {f : X.S → E} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    a.formFun (a.formOf JJ f) y = f y := by
  rw [formFun, formOf, if_pos ⟨hy, hyn⟩, recon_self a.hol hy (factor_ne hy hyn),
    rd_rdInv a.mem (a.image y hy)]

lemma formOf_smul (ρ : X.S → ℝ) {ξ : Form E X} (hξ : IsForm JJ ξ) (hρ : tsupport ρ ⊆ a.κ.source)
    (y : X.S) : a.formOf JJ (fun z => ρ z • a.formFun ξ z) y = ρ y • ξ y := by
  by_cases hy : y ∈ a.κ.source
  · by_cases hyn : y ∈ nodalPts X
    · rw [formOf, if_neg fun h => h.2 hyn, hξ.node y hyn, smul_zero]
    · rw [formOf, if_pos ⟨hy, hyn⟩, map_smul, ← reconL_apply, map_smul, formFun,
        rdInv_rd a.mem (a.image y hy), reconL_apply,
        recon_eq a.hol hy (factor_ne hy hyn) (hξ.anti y hyn)]
  · rw [formOf, if_neg fun h => hy h.1, image_eq_zero_of_notMem_tsupport fun h => hy (hρ h),
      zero_smul]

lemma formRead_formOf {f : X.S → E} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    formRead u a.κ a.ψ (a.formOf JJ f) y =
      cmat (-2 * π * a.κ y)⁻¹ (JJ.mat a.ψ y) (f y) := by
  have h1 := a.hol.D_Dsymm (a.κ.map_source hy) 1
  rw [a.κ.left_inv hy] at h1
  rw [formRead, formOf, if_pos ⟨hy, hyn⟩, recon_apply, h1, mul_one, cmat_apply, map_sub, map_smul,
    map_smul, rd_rdInv a.mem (a.image y hy), cmat_apply]
  rfl

lemma formFun_eq {ξ : Form E X} {y : X.S} (hy : y ∈ a.κ.source) (h : JJ.IsAnti ξ y) :
    a.formFun ξ y = cmat (-2 * π * a.κ y) (JJ.mat a.ψ y) (formRead u a.κ a.ψ ξ y) := by
  have h0 := a.κ.left_inv hy
  have h1 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) a.hol (a.κ.map_source hy)
    (by rwa [h0]) (-2 * π * a.κ y) 1
  rw [h0, mul_one] at h1
  rw [formFun, h1, formRead, cmat_apply, cmat_apply, map_sub, map_smul, map_smul,
    JJ.mat_rd a.mem (a.image y hy)]

lemma smoothNear_κ {y : X.S} (hy : y ∈ a.κ.source) : SmoothNear (fun z => -2 * π * a.κ z) y :=
  smoothNear_of_read hy (g := fun z => -2 * π * z)
    (Eventually.of_forall fun _ => contDiffAt_const.mul contDiffAt_id)
    (Eventually.of_forall fun _ => rfl)

lemma smoothNear_κ_inv {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    SmoothNear (fun z => (-2 * π * a.κ z)⁻¹) y := by
  have h1 : ∀ᶠ z in 𝓝 (a.κ y), z ≠ 0 := isOpen_ne.mem_nhds (ne_zero hy hyn)
  refine smoothNear_of_read hy (g := fun z => (-2 * π * z)⁻¹) ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [h1] with z hz
  exact (contDiffAt_const.mul contDiffAt_id).inv
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hz)

lemma smoothNear_mat (hu : Continuous u) {y : X.S} (hy : y ∈ a.κ.source) :
    SmoothNear (JJ.mat a.ψ) y := JJ.smoothNear_mat hu a.mem (a.image y hy)

/-- **The reading of a form of class `(k, δ)`.** -/
theorem ptAt_formFun (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    (hξ : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (h : FormClass u k δ ξ) {y : X.S}
    (hy : y ∈ a.κ.source) : a.PtAt k δ (a.formFun ξ) y := by
  refine ⟨fun hyn => ?_, fun hyn => ?_⟩
  · refine sobInvHloc_congr (sobInvHloc_mul (smoothNear_cmat (smoothNear_κ hy)
      (smoothNear_mat (JJ := JJ) hu.continuous hy)) ((h.1 y hyn).all hu (eventually_anti hξ hyn)
        a.hol hy a.mem (a.image y hy))) ?_
    filter_upwards [a.κ.open_source.mem_nhds hy, eventually_off hyn] with z hz hzn
    exact (formFun_eq hz (hξ z hzn)).symm
  · obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hy hyn (P := fun _ => True)
      (Eventually.of_forall fun _ => trivial)
    exact ((h.2 y hyn).all hu (eventually_anti_node hξ y) a.hol hy ((a.node y hy).2 hyn) a.mem
      (a.image y hy)).congr (s₁ := s₁) fun p hp => (formFun_pt ξ (hs₁ p hp).1).symm

/-- **The reading of a section of class `(k, δ)`.** -/
theorem ptAt_secRead (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η : Section E X}
    (h : SecClass k δ u η) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (fun z => secRead u a.ψ η z - secRead u a.ψ η y) y := by
  have h1 : PtClass k δ (secRead u a.ψ η) y := h.read hk hu a.mem (a.image y hy)
  refine ⟨fun hyn => ?_, fun hyn =>
    h1.node_read hyn a.hol hy ((a.node y hy).2 hyn)⟩
  exact (SobInvAt.add (h1.off hyn) (sobInvAt_const _ (-secRead u a.ψ η y) _)).congr
    (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)

section Global

variable {f : X.S → E} {K : Set X.S}

lemma eventually_zero (hK : IsCompact K) (hf : ∀ y ∉ K, f y = 0) {y : X.S} (hy : y ∉ K) :
    ∀ᶠ z in 𝓝 y, f z = 0 := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz using hf z hz

lemma secOf_zero {y : X.S} (hy : f y = 0) : a.secOf f y = 0 := by
  rw [secOf]; split_ifs
  · rw [hy, map_zero]
  · rfl

lemma formOf_zero {y : X.S} (hy : f y = 0) : a.formOf JJ f y = 0 := by
  rw [formOf]; split_ifs
  · rw [hy, map_zero, ← reconL_apply, map_zero]
  · rfl

/-- **The section with a reading of class `(k, δ)` and compact support in the patch.** -/
theorem secClass_secOf (hK : IsCompact K) (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0)
    (h : ∀ y ∈ a.κ.source, a.PtAt k δ (fun z => f z - f y) y) (hδ : 0 ≤ δ) :
    SecClass k δ u (a.secOf f) := by
  intro y
  by_cases hy : y ∈ a.κ.source
  · refine ⟨a.ψ, a.mem, a.image y hy, ?_⟩
    have he : f =ᶠ[𝓝 y] fun z => rd a.ψ (u z) (a.secOf f z) := by
      filter_upwards [a.κ.open_source.mem_nhds hy] with z hz using (secRead_secOf hz).symm
    refine PtClass.congr (f := f) ⟨fun hyn => ?_, fun hyn => ?_⟩ he
    · exact (SobInvAt.add ((h y hy).1 hyn) (sobInvAt_const _ (f y) _)).congr
        (Eventually.of_forall fun _ => sub_add_cancel _ _)
    · exact ⟨a.κ, a.hol, hy, (a.node y hy).2 hyn, (h y hy).2 hyn⟩
  · refine ⟨chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _, ?_⟩
    refine PtClass.congr (f := fun _ => (0 : E)) (PtClass.const hδ _) ?_
    filter_upwards [eventually_zero hK hf fun h => hy (hKs h)] with z hz
    rw [secOf_zero hz]; exact (map_zero _).symm

lemma formReg_formOf (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hK : IsCompact K)
    (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0)
    (h : ∀ y ∈ a.κ.source, a.PtAt k δ f y) {y : X.S} (hyn : y ∉ nodalPts X) :
    FormReg u k (a.formOf JJ f) y := by
  by_cases hy : y ∈ a.κ.source
  · refine ⟨a.κ, a.hol, hy, a.ψ, a.mem, a.image y hy, sobInvHloc_congr (sobInvHloc_mul
      (smoothNear_cmat (smoothNear_κ_inv hy hyn) (smoothNear_mat (JJ := JJ) hu.continuous hy))
      ((h y hy).1 hyn)) ?_⟩
    filter_upwards [a.κ.open_source.mem_nhds hy, eventually_off hyn] with z hz hzn
    exact (formRead_formOf hz hzn).symm
  · obtain ⟨κ, hκ, hyκ, -⟩ := p1so_exists_holChart X y
    refine ⟨κ, hκ, hyκ, chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _,
      sobInvHloc_congr (f := fun _ => (0 : E)) (sobInvAt_const _ 0 _) ?_⟩
    filter_upwards [eventually_zero hK hf fun h => hy (hKs h)] with z hz
    rw [formRead, formOf_zero hz]; simp

/-- **The form with a reading of class `(k, δ)` and compact support in the patch.** -/
theorem formClass_formOf (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hK : IsCompact K)
    (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0)
    (h : ∀ y ∈ a.κ.source, a.PtAt k δ f y) (hδ : 0 ≤ δ) : FormClass u k δ (a.formOf JJ f) := by
  refine ⟨fun y hyn => formReg_formOf hu hK hKs hf h hyn, fun x hxn => ?_⟩
  by_cases hx : x ∈ a.κ.source
  · obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hx hxn (P := fun _ => True)
      (Eventually.of_forall fun _ => trivial)
    refine ⟨a.κ, a.hol, hx, (a.node x hx).2 hxn, a.ψ, a.mem, a.image x hx,
      ((h x hx).2 hxn).congr (s₁ := s₁) fun p hp => ?_⟩
    rw [← formFun_pt _ (hs₁ p hp).1, formFun_formOf (pt_mem (hs₁ p hp).1) (pt_off (hs₁ p hp).1)]
  · obtain ⟨κ, hκ, hxκ, h0⟩ := p1so_exists_holChart X x
    obtain ⟨s₁, hs₁⟩ := eventually_polar_near hxκ h0
      ((eventually_zero hK hf fun h => hx (hKs h)).filter_mono nhdsWithin_le_nhds)
    refine ⟨κ, hκ, hxκ, h0, chartAt E (u x), HolAtlas.chartAt_mem _, mem_chart_source E _,
      (CylClass.zero hδ).end_.congr (s₁ := s₁) fun p hp => ?_⟩
    rw [polarRead, paramRead, formOf_zero (hs₁ p hp).2]; simp

theorem isForm_formOf (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hK : IsCompact K)
    (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0) (h : ∀ y ∈ a.κ.source, a.PtAt k δ f y) :
    IsForm JJ (a.formOf JJ f) where
  anti y hyn v := by
    by_cases hy : y ∈ a.κ.source
    · simp only [formOf, if_pos (And.intro hy hyn)]
      exact recon_anti a.hol hy _ _ v
    · simp only [formOf, if_neg fun h : y ∈ a.κ.source ∧ y ∉ nodalPts X => hy h.1]; simp
  cont y hyn := (formReg_formOf hu hK hKs hf h hyn).cont
  node y hyn := if_neg fun h => h.2 hyn

end Global

end Patch

end GWMemoir.General
