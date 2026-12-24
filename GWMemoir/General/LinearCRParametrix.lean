import GWMemoir.General.FormSectionScales
import GWMemoir.General.CylinderSolution
import GWMemoir.General.ScParametrix

/-!
# A parametrix for operators of Cauchy–Riemann type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (pp. 105–117): the local
solution operators, given by Proposition 4.15 on the cylinder for a constant complex structure, are
patched by cut-off functions.

* `Patch.dbar_comp`: the commutator of `½ (∂_s + 𝒥 ∂_t)` with a smooth gauge.
* `CROperator.toFun_secOf`: `D` of a section supported in a patch.
* `CROperator.locSol`: the solution of `½ (∂_s + J₀ ∂_t) w = ρ Φ⁻¹ ξ` on a patch, a bounded
  operator in `ξ`; `locSol_eq`, `locSol_class`.
* **`CROperator.param`**: the operator `P ξ = ∑ χ Φ w`, from forms to sections.
* **`CROperator.right_remainder`**: `D (P ξ) - ξ` is of class `(3, δ₁)` for `ξ` of class `(2, δ₀)`.
* **`CROperator.left_remainder`**: `P (D η) - η` is of class `(4 + n, δ_{n+1})` for `η` of class
  `(3 + n, δ_n)`.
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
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-! ## 1. Gauges -/

namespace Patch

variable {a : Patch E u} {k : ℕ} {δ : ℝ}

variable (a) in
/-- The zeroth-order term `½ (∂_s L + M ∂_t L)` of the commutator. -/
def gaugeErr (M L : X.S → E →L[ℝ] E) (y : X.S) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (a.dS L y + (M y).comp (a.dT L y))

lemma smoothNear_gaugeErr {M L : X.S → E →L[ℝ] E} {y : X.S} (hy : y ∈ a.κ.source)
    (hM : SmoothNear M y) (hL : SmoothNear L y) : SmoothNear (a.gaugeErr M L) y := by
  have h1 := smoothNear_dS hy hL
  have h2 := smoothNear_dT hy hL
  filter_upwards [h1, h2, hM] with z h1 h2 h3
  have h4 : ContDiff ℝ ∞ fun L : E →L[ℝ] E => (1 / 2 : ℝ) • L := contDiff_const_smul _
  exact h4.contMDiff.contMDiffAt.comp z (h1.add (h3.clm_comp h2))

lemma gaugeErr_node {M L : X.S → E →L[ℝ] E} {y : X.S} (hy : y ∈ a.κ.source)
    (hyn : y ∈ nodalPts X) : a.gaugeErr M L y = 0 := by
  rw [gaugeErr, dS_node hy hyn, dT_node hy hyn, ContinuousLinearMap.comp_zero, add_zero, smul_zero]

lemma gaugeErr_zero {M L : X.S → E →L[ℝ] E} {y : X.S} (hy : y ∈ a.κ.source)
    (h : L =ᶠ[𝓝 y] fun _ => 0) : a.gaugeErr M L y = 0 := by
  rw [gaugeErr, dS_congr hy h, dT_congr hy h, dS_const, dT_const, ContinuousLinearMap.comp_zero,
    add_zero, smul_zero]

/-- **The product rule for a gauge** `L` with `M L = L K`. -/
theorem dbar_comp {M K L : X.S → E →L[ℝ] E} {f : X.S → E} {y : X.S} (hy : y ∈ a.κ.source)
    (hL : a.DiffAt L y) (hf : a.DiffAt f y) (hLK : ∀ v, M y (L y v) = L y (K y v)) :
    a.dbar M (fun z => L z (f z)) y = L y (a.dbar K f y) + a.gaugeErr M L y (f y) := by
  rw [dbar, dS_mul hy hL hf, dT_mul hy hL hf, map_add, hLK, dbar, gaugeErr]
  simp only [map_add, map_smul, smul_apply, add_apply, ContinuousLinearMap.comp_apply]
  module

lemma dbar_congr {M : X.S → E →L[ℝ] E} {f g : X.S → E} {y : X.S} (hy : y ∈ a.κ.source)
    (h : f =ᶠ[𝓝 y] g) : a.dbar M f y = a.dbar M g y := by
  rw [dbar, dbar, dS_congr hy h, dT_congr hy h]

/-- The operator on the cylinder and on the patch. -/
lemma dbarC_pull {f : X.S → E} {K : Set X.S} (hK : IsCompact K) (hKs : K ⊆ a.κ.source)
    (hf : ∀ y ∉ K, f y = 0) (hd : ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt f y)
    (J : E →L[ℝ] E) (p : ℝ × ℝ) : dbarC J (a.pull f) p = a.pull (a.dbar (fun _ => J) f) p := by
  obtain ⟨h1, h2⟩ := fderiv_pull hK hKs hf hd p
  rw [dbarC, h1, h2]
  by_cases hp : p ∈ a.dom
  · rw [pull_of_mem hp, pull_of_mem hp, pull_of_mem hp, dbar]
  · rw [pull_of_notMem hp, pull_of_notMem hp, pull_of_notMem hp, map_zero, add_zero, smul_zero]

lemma diffAt_push {c : E} {h : ℝ × ℝ → E} (hh : AsymClass 3 δ c h) {y : X.S}
    (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) : a.DiffAt (a.push h) y :=
  diffAt_of_ptAt le_rfl (fun _ hz => ptAt_push hh.half hz) hy hyn

lemma dbar_push {c : E} {h : ℝ × ℝ → E} (hh : AsymClass 3 δ c h) (J : E →L[ℝ] E) {y : X.S}
    (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    a.dbar (fun _ => J) (a.push h) y = dbarC J h (a.coord y) := by
  have hp := coord_mem hy hyn
  obtain ⟨-, h1, h2⟩ := hasFDerivAt_pt (f := a.push h) hp (by
    rw [pt_coord hy hyn]; exact diffAt_push hh hy hyn)
  have h3 : (fun q => a.push h (a.pt q)) =ᶠ[𝓝 (a.coord y)] h := by
    filter_upwards [a.isOpen_dom.mem_nhds hp] with q hq using push_pt (AsymClass.per hh) hq
  rw [h3.fderiv_eq, pt_coord hy hyn] at h1 h2
  rw [dbar, dbarC, h1, h2]

/-- Classes and values: a function of class `(k, δ)` with value `0` at the nodal point. -/
lemma PtAt.sub_value {f : X.S → E} {y : X.S} (h : a.PtAt k δ f y)
    (h0 : y ∈ nodalPts X → f y = 0) : a.PtAt k δ (fun z => f z - f y) y := by
  refine ⟨fun hyn => ?_, fun hyn => ?_⟩
  · exact (SobInvAt.add (h.1 hyn) (sobInvAt_const _ (-f y) _)).congr
      (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)
  · simpa only [h0 hyn, sub_zero] using h.2 hyn

end Patch

lemma formClass_sum (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {ι : Type*} (s : Finset ι) {ξ : ι → Form E X} (h : ∀ i, IsForm JJ (ξ i))
    (hc : ∀ i, FormClass u k δ (ξ i)) : FormClass u k δ (∑ i ∈ s, ξ i) := by
  classical
  have h1 : ∀ s : Finset ι, IsForm JJ (∑ i ∈ s, ξ i) := fun s =>
    Finset.sum_induction _ (IsForm JJ) (fun _ _ h h' => h.add hu h') isForm_zero fun i _ => h i
  have h2 : ∀ (s : Finset ι) (a : Patch E u), ∀ y ∈ a.κ.source,
      a.PtAt k δ (a.formFun (∑ i ∈ s, ξ i)) y := fun s a y hy => by
    induction s using Finset.induction_on with
    | empty =>
      refine (Patch.PtAt.zero hδ).congr hy (Eventually.of_forall fun z _ => ?_)
      simp [Patch.formFun]
    | insert i s hi ih =>
      refine ((Patch.ptAt_formFun hu (h i).anti (hc i) hy).add ih).congr hy
        (Eventually.of_forall fun z _ => ?_)
      rw [Finset.sum_insert hi]
      simp only [Patch.formFun, Pi.add_apply, add_apply, map_add]
  refine ⟨fun y hyn => ?_, fun y hyn => ?_⟩ <;>
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  · exact Patch.formReg_of_ptAt hu.continuous (h1 s).anti hy hyn (h2 s a y hy)
  · exact Patch.formEnd_of_ptAt hy hyn (h2 s a y hy)

/-! ## 2. `D` of a section supported in a patch -/

namespace CROperator

variable (D : CROperator JJ)

/-- `D` is local. -/
lemma toFun_zero (hu : Continuous u) {η : Section E X} {y : X.S}
    (h : ∀ᶠ z in 𝓝 y, (η z : E) = 0) : D.toFun η y = 0 := by
  by_cases hyn : y ∈ nodalPts X
  · exact D.node η y hyn
  obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu y univ_mem
  obtain ⟨N, -, -, hD⟩ := D.formFun_eq hu a
  have h1 : (fun _ => (0 : E)) =ᶠ[𝓝 y] secRead u a.ψ η := by
    filter_upwards [h] with z hz
    exact ((congrArg (rd a.ψ (u z)) hz).trans (_root_.map_zero _)).symm
  have h2 : a.DiffAt (secRead u a.ψ η) y := (SmoothNear.diffAt (f := fun _ => (0 : E)) hy
    (Eventually.of_forall fun _ => contMDiffAt_const)).congr hy h1
  refine Patch.form_ext hy hyn (D.anti _ y hyn) (isForm_zero.anti y hyn) ?_
  rw [hD η y hy hyn h2, ← Patch.dbar_congr hy h1, ← h1.self_of_nhds, _root_.map_zero, Patch.dbar,
    Patch.dS_const, Patch.dT_const]
  simp [Patch.formFun]

/-- **`D` of a section supported in a patch.** -/
theorem toFun_secOf (hu : Continuous u) (a : Patch E u) {N : X.S → E →L[ℝ] E}
    (hD : ∀ η, ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt (secRead u a.ψ η) y →
        a.formFun (D.toFun η) y =
          a.dbar (JJ.mat a.ψ) (secRead u a.ψ η) y + N y (secRead u a.ψ η y))
    {f : X.S → E} {K : Set X.S} (hK : IsCompact K) (hKs : K ⊆ a.κ.source)
    (hf : ∀ y ∉ K, f y = 0) (hd : ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt f y) :
    D.toFun (a.secOf f) = a.formOf JJ fun y => a.dbar (JJ.mat a.ψ) f y + N y (f y) := by
  funext y
  by_cases hyn : y ∈ nodalPts X
  · rw [D.node _ y hyn, Patch.formOf, if_neg fun h => h.2 hyn]
  by_cases hy : y ∈ a.κ.source
  · have h1 : f =ᶠ[𝓝 y] secRead u a.ψ (a.secOf f) := by
      filter_upwards [a.κ.open_source.mem_nhds hy] with z hz using (Patch.secRead_secOf hz).symm
    refine Patch.form_ext hy hyn (D.anti _ y hyn) (fun v => ?_) ?_
    · simp only [Patch.formOf, if_pos (And.intro hy hyn)]
      exact recon_anti a.hol hy _ _ v
    · rw [hD _ y hy hyn ((hd y hy hyn).congr hy h1), Patch.formFun_formOf hy hyn,
        ← Patch.dbar_congr hy h1, ← h1.self_of_nhds]
  · rw [Patch.formOf, if_neg fun h => hy h.1]
    refine D.toFun_zero hu ?_
    filter_upwards [Patch.eventually_zero hK hf fun h => hy (hKs h)] with z hz
      using Patch.secOf_zero hz

theorem map_sum (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * π)
    {ι : Type*} (s : Finset ι) {η : ι → Section E X} (h : ∀ i, SecClass 3 δ u (η i)) :
    D.toFun (∑ i ∈ s, η i) = ∑ i ∈ s, D.toFun (η i) := by
  classical
  have hu' : MapClass (E := E) 3 δ u := MapClass.of_contMDiff hu le_rfl hδ hδ'
  induction s using Finset.induction_on with
  | empty =>
    funext y
    exact D.toFun_zero hu.continuous (Eventually.of_forall fun _ => rfl)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, D.map_add hu hδ hδ' (h i)
      (SecClass.sum le_rfl hu' hδ s fun i _ => h i), ih]

/-! ## 3. The local solutions -/

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (C : CRCover JJ) (i : C.ι)

/-- The gauge `ρ Φ⁻¹`. -/
def _root_.GWMemoir.General.CRCover.gaugeIn (y : X.S) : E →L[ℝ] E := C.ρ i y • (C.a i).Φi y

/-- The gauge `χ Φ`. -/
def _root_.GWMemoir.General.CRCover.gaugeOut (y : X.S) : E →L[ℝ] E := C.χ i y • (C.a i).Φ y

lemma _root_.GWMemoir.General.CRCover.smoothNear_in (hu : Continuous u) {y : X.S}
    (hy : y ∈ (C.a i).κ.source) : SmoothNear (C.gaugeIn i) y :=
  (CRPatch.smoothNear_Φi hu hy).mono fun z hz => (C.smooth_ρ i z).smul hz

lemma _root_.GWMemoir.General.CRCover.smoothNear_out (hu : Continuous u) {y : X.S}
    (hy : y ∈ (C.a i).κ.source) : SmoothNear (C.gaugeOut i) y :=
  (CRPatch.smoothNear_Φ hu hy).mono fun z hz => (C.smooth_χ i z).smul hz

lemma _root_.GWMemoir.General.CRCover.in_zero {y : X.S} (hy : y ∉ tsupport (C.ρ i)) :
    C.gaugeIn i y = 0 := by
  rw [CRCover.gaugeIn, image_eq_zero_of_notMem_tsupport hy, zero_smul]

lemma _root_.GWMemoir.General.CRCover.out_zero {y : X.S} (hy : y ∉ tsupport (C.χ i)) :
    C.gaugeOut i y = 0 := by
  rw [CRCover.gaugeOut, image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- `χ Φ ρ Φ⁻¹ = ρ`. -/
lemma _root_.GWMemoir.General.CRCover.out_in {y : X.S} (hy : y ∈ (C.a i).κ.source) (v : E) :
    C.gaugeOut i y (C.gaugeIn i y v) = C.ρ i y • v := by
  rw [CRCover.gaugeOut, CRCover.gaugeIn, smul_apply, smul_apply, _root_.map_smul,
    CRPatch.Φ_Φi hy]
  by_cases hρ : y ∈ tsupport (C.ρ i)
  · rw [(C.χ_one i y hρ).self_of_nhds, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hρ, zero_smul, smul_zero]

/-- `J₀ (ρ Φ⁻¹) = (ρ Φ⁻¹) 𝒥`. -/
lemma _root_.GWMemoir.General.CRCover.in_mat {y : X.S} (hy : y ∈ (C.a i).κ.source) (v : E) :
    (C.a i).J₀ (C.gaugeIn i y v) = C.gaugeIn i y (JJ.mat (C.a i).ψ y v) := by
  rw [CRCover.gaugeIn, smul_apply, smul_apply, _root_.map_smul, CRPatch.gauge_mat hy]; rfl

/-- `𝒥 (χ Φ) = (χ Φ) J₀`. -/
lemma _root_.GWMemoir.General.CRCover.mat_out {y : X.S} (hy : y ∈ (C.a i).κ.source) (v : E) :
    JJ.mat (C.a i).ψ y (C.gaugeOut i y v) = C.gaugeOut i y ((C.a i).J₀ v) := by
  rw [CRCover.gaugeOut, smul_apply, smul_apply, _root_.map_smul]
  exact congrArg _ (CRPatch.mat_gauge hy v)

/-- The right-hand side `ρ Φ⁻¹ ξ` on the cylinder. -/
def locRhs (ξ : Form E X) : ℝ × ℝ → E :=
  (C.a i).pull fun y => C.gaugeIn i y ((C.a i).formFun ξ y)

lemma cylClass_locRhs (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {ξ : Form E X} (hξ : IsForm JJ ξ) (hc : FormClass u k d ξ) : CylClass k d (locRhs C i ξ) :=
  Patch.cylClass_pull Patch.isCompact_tsupport' (C.supp_ρ i)
    (fun y hy => by rw [C.in_zero i hy, zero_apply])
    (fun _ hy => (Patch.ptAt_formFun hu hξ.anti hc hy).mul hy (C.smoothNear_in i hu.continuous hy))
    hd

theorem exists_locTuple : ∃ T : h.forms JJ 0 →L[ℝ] (Fin (finrank ℝ E) → H 2 h.pos.le),
    ∀ v l, (H.val (T v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E l (locRhs C i (h.form JJ v) p) := by
  let s : h.forms JJ 0 →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun v => locRhs C i (h.form JJ v)
      map_add' := fun v w => funext fun p => by
        simp only [locRhs, Patch.pull, Pi.add_apply]
        split_ifs
        · simp only [_root_.map_add, Patch.formFun, Pi.add_apply, add_apply]
        · rw [add_zero]
      map_smul' := fun c v => funext fun p => by
        simp only [locRhs, Patch.pull, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · simp only [_root_.map_smul, Patch.formFun, Pi.smul_apply, smul_apply]
        · rw [smul_zero] }
  have hs : ∀ p, Continuous fun v => s v p := fun p => by
    change Continuous fun v =>
      (C.a i).pull (fun y => C.gaugeIn i y ((C.a i).formFun (h.form JJ v) y)) p
    by_cases hp : p ∈ (C.a i).dom
    · simp only [Patch.pull_of_mem hp]
      have h1 : ∀ (y : X.S) (w : E2), Continuous fun v : h.forms JJ 0 => h.form JJ v y w :=
        fun y w => (h.continuous_form (JJ := JJ) y).clm_apply continuous_const
      exact (C.gaugeIn i _).continuous.comp ((rd (C.a i).ψ (u _)).continuous.comp (h1 _ _))
    · simp only [Patch.pull_of_notMem hp]; exact continuous_const
  obtain ⟨T, hT, -⟩ := exists_clm_cyl le_rfl h.pos.le s hs fun v =>
    cylClass_locRhs C i h.smooth h.pos.le (h.isForm_form v) (h.formClass_form v)
  exact ⟨T, hT⟩

/-- The right-hand side as an element of `H^{2,δ₀}`. -/
def locTuple : h.forms JJ 0 →L[ℝ] (Fin (finrank ℝ E) → H 2 h.pos.le) := (exists_locTuple h C i).choose

lemma locTuple_ae (v : h.forms JJ 0) (l : Fin (finrank ℝ E)) :
    (H.val (locTuple h C i v l) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => p1wiCo E l (locRhs C i (h.form JJ v) p) := (exists_locTuple h C i).choose_spec v l

/-- **The local solution** of `½ (∂_s + J₀ ∂_t) w = ρ Φ⁻¹ ξ`. -/
def locSol (v : h.forms JJ 0) : ℝ × ℝ → E :=
  solution (C.a i).J₀ (C.a i).sq h.pos (h.lt 0) (locTuple h C i v)

lemma locSol_eq (v : h.forms JJ 0) (p : ℝ × ℝ) :
    dbarC (C.a i).J₀ (locSol h C i v) p = locRhs C i (h.form JJ v) p := by
  have hc := cylClass_locRhs C i h.smooth h.pos.le (h.isForm_form v) (h.formClass_form v)
  exact (solution_spec _ _ _ _ hc.cont hc.per (locTuple_ae h C i v)).2 p

theorem locSol_class {n : ℕ} (v : h.forms JJ 0) (hv : FormClass u (2 + n) (δ n) (h.form JJ v)) :
    ∃ c, AsymClass (2 + n + 1) (δ n) c (locSol h C i v) :=
  solution_regular _ h.pos (h.lt 0) (locTuple_ae h C i v) (Nat.le_add_right 2 n)
    (h.mono.monotone (Nat.zero_le n)) (h.lt n)
    (cylClass_locRhs C i h.smooth (h.nonneg n) (h.isForm_form v) hv)

lemma locSol_class_zero (v : h.forms JJ 0) : ∃ c, AsymClass 3 (δ 0) c (locSol h C i v) :=
  locSol_class (n := 0) h C i v (h.formClass_form v)

/-- The reading `χ Φ w` of the local contribution to `P ξ`. -/
def locRead (v : h.forms JJ 0) (y : X.S) : E := C.gaugeOut i y ((C.a i).push (locSol h C i v) y)

lemma locRead_off (v : h.forms JJ 0) : ∀ y ∉ tsupport (C.χ i), locRead h C i v y = 0 :=
  fun y hy => by rw [locRead, C.out_zero i hy, zero_apply]

lemma locRead_node (v : h.forms JJ 0) {y : X.S} (hyn : y ∈ nodalPts X) :
    locRead h C i v y = 0 := by rw [locRead, Patch.push_node hyn, _root_.map_zero]

lemma secClass_locRead {n : ℕ} (v : h.forms JJ 0)
    (hv : FormClass u (2 + n) (δ n) (h.form JJ v)) :
    SecClass (2 + n + 1) (δ n) u ((C.a i).secOf (locRead h C i v)) := by
  obtain ⟨c, hc⟩ := locSol_class h C i v hv
  exact Patch.secClass_secOf Patch.isCompact_tsupport' (C.supp_χ i) (locRead_off h C i v)
    (fun y hy => ((Patch.ptAt_push hc.half hy).mul hy
      (C.smoothNear_out i h.smooth.continuous hy)).sub_value fun hyn => locRead_node h C i v hyn)
    (h.nonneg n)

/-- The operator `P` as a linear map. -/
def paramL : h.forms JJ 0 →ₗ[ℝ] Section E X where
  toFun v := ∑ i, (C.a i).secOf (locRead h C i v)
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => funext fun y => ?_
    change (C.a i).secOf _ y = ((C.a i).secOf _ y : E) + (C.a i).secOf _ y
    simp only [Patch.secOf, locRead, Patch.push, locSol, solution_eq_clm, _root_.map_add]
    split_ifs <;> simp only [_root_.map_add, _root_.map_zero, add_zero]
  map_smul' c v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => funext fun y => ?_
    change (C.a i).secOf _ y = c • ((C.a i).secOf _ y : E)
    simp only [Patch.secOf, locRead, Patch.push, locSol, solution_eq_clm, _root_.map_smul]
    split_ifs <;> simp only [_root_.map_smul, _root_.map_zero, smul_zero]

lemma paramL_apply (v : h.forms JJ 0) (y : X.S) :
    (paramL h C v y : E) = ∑ i, ((C.a i).secOf (locRead h C i v) y : E) := by
  change (∑ i, (C.a i).secOf (locRead h C i v)) y = _
  exact Finset.sum_apply _ _ _

lemma continuous_paramL (y : X.S) : Continuous fun v => (paramL h C v y : E) := by
  simp only [paramL_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hy : y ∈ (C.a i).κ.source
  · simp only [Patch.secOf, if_pos hy, locRead]
    refine (rdInv _ _).continuous.comp ((C.gaugeOut i y).continuous.comp ?_)
    by_cases hyn : y ∈ nodalPts X
    · simp only [Patch.push_node hyn]; exact continuous_const
    · simp only [Patch.push_of_mem hy hyn, locSol, solution_eq_clm]
      exact (ContinuousLinearMap.continuous _).comp (locTuple h C i).continuous
  · simp only [Patch.secOf, if_neg hy]; exact continuous_const

lemma paramL_node (v : h.forms JJ 0) {y : X.S} (hyn : y ∈ nodalPts X) :
    (paramL h C v y : E) = 0 := by
  rw [paramL_apply]
  exact Finset.sum_eq_zero fun i _ => Patch.secOf_zero (locRead_node h C i v hyn)

theorem exists_param : ∃ P : ScOperator (h.forms JJ) h.sections,
    ∀ v, h.sec (P 0 v) = ∑ i, (C.a i).secOf (locRead h C i v) := by
  refine h.exists_opSections (paramL h C) (continuous_paramL h C) (fun v x y hxy => ?_)
    fun n v => ?_
  · rw [paramL_node h C v ⟨_, hxy, Sym2.mem_mk_left _ _⟩,
      paramL_node h C v ⟨_, hxy, Sym2.mem_mk_right _ _⟩]
  · have h1 : SecClass (2 + n + 1) (δ n) u (paramL h C ((h.forms JJ).toBase n v)) :=
      SecClass.sum (by omega) (MapClass.of_contMDiff h.smooth (by omega) (h.nonneg n) (h.lt n))
        (h.nonneg n) _ fun i _ => secClass_locRead h C i _ (h.formClass_toBase v)
    rwa [show 3 + n = 2 + n + 1 by omega]

/-- **The parametrix** `P ξ = ∑ χ Φ w`. -/
def param : ScOperator (h.forms JJ) h.sections := (exists_param h C).choose

theorem sec_param (v : h.forms JJ 0) :
    h.sec (param h C 0 v) = ∑ i, (C.a i).secOf (locRead h C i v) := (exists_param h C).choose_spec v

/-! ## 4. The remainder `D P - 1` -/

lemma dbarC_push_locSol (v : h.forms JJ 0) {y : X.S} (hy : y ∈ (C.a i).κ.source)
    (hyn : y ∉ nodalPts X) :
    (C.a i).dbar (fun _ => (C.a i).J₀) ((C.a i).push (locSol h C i v)) y =
      C.gaugeIn i y ((C.a i).formFun (h.form JJ v) y) := by
  obtain ⟨c, hc⟩ := locSol_class_zero h C i v
  rw [Patch.dbar_push hc _ hy hyn, locSol_eq, locRhs, Patch.pull_of_mem (Patch.coord_mem hy hyn),
    Patch.pt_coord hy hyn]

lemma diffAt_locRead (v : h.forms JJ 0) {y : X.S} (hy : y ∈ (C.a i).κ.source)
    (hyn : y ∉ nodalPts X) : (C.a i).DiffAt (locRead h C i v) y := by
  obtain ⟨c, hc⟩ := locSol_class_zero h C i v
  exact ((C.smoothNear_out i h.smooth.continuous hy).diffAt hy).clm (Patch.diffAt_push hc hy hyn)

/-- The gauge near a point off the support. -/
lemma _root_.GWMemoir.General.CRCover.out_eventually {y : X.S} (hy : y ∉ tsupport (C.χ i)) :
    C.gaugeOut i =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport (C.χ i)).isOpen_compl.mem_nhds hy] with z hz
    using C.out_zero i hz

lemma _root_.GWMemoir.General.CRCover.in_eventually {y : X.S} (hy : y ∉ tsupport (C.ρ i)) :
    C.gaugeIn i =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport (C.ρ i)).isOpen_compl.mem_nhds hy] with z hz
    using C.in_zero i hz

/-- **`D` of a local contribution** is `ρ ξ` up to a smooth term of order zero which vanishes at the
nodal point. -/
theorem exists_toFun_locRead : ∃ R : X.S → E →L[ℝ] E,
    (∀ y ∈ (C.a i).κ.source, SmoothNear R y) ∧
      (∀ y ∈ (C.a i).κ.source, y ∈ nodalPts X → R y = 0) ∧
      (∀ y ∈ (C.a i).κ.source, y ∉ tsupport (C.χ i) → R y = 0) ∧
      ∀ v, D.toFun ((C.a i).secOf (locRead h C i v)) =
        (C.a i).formOf JJ (fun y => C.ρ i y • (C.a i).formFun (h.form JJ v) y) +
          (C.a i).formOf JJ fun y => R y ((C.a i).push (locSol h C i v) y) := by
  have hu := h.smooth.continuous
  obtain ⟨N, hN, hN0, hD⟩ := D.formFun_eq hu (C.a i).toPatch
  have hL := fun y hy => C.smoothNear_out i hu (y := y) hy
  refine ⟨fun y => (C.a i).gaugeErr (JJ.mat (C.a i).ψ) (C.gaugeOut i) y +
      (N y).comp (C.gaugeOut i y), fun y hy => ?_, fun y hy hyn => ?_, fun y hy hyχ => ?_,
      fun v => ?_⟩
  · filter_upwards [Patch.smoothNear_gaugeErr hy (Patch.smoothNear_mat (JJ := JJ) hu hy) (hL y hy),
      hN y hy, hL y hy] with z h1 h2 h3
    exact h1.add (h2.clm_comp h3)
  · simp only [Patch.gaugeErr_node hy hyn, hN0 y hy hyn, ContinuousLinearMap.zero_comp, add_zero]
  · simp only [Patch.gaugeErr_zero hy (C.out_eventually i hyχ), C.out_zero i hyχ,
      ContinuousLinearMap.comp_zero, add_zero]
  · rw [D.toFun_secOf hu _ hD Patch.isCompact_tsupport' (C.supp_χ i) (locRead_off h C i v)
      fun y hy hyn => diffAt_locRead h C i v hy hyn]
    funext y
    rw [Pi.add_apply]
    by_cases hy : y ∈ (C.a i).κ.source ∧ y ∉ nodalPts X
    · obtain ⟨c, hc⟩ := locSol_class_zero h C i v
      have h1 := Patch.dbar_comp (a := (C.a i).toPatch) (M := JJ.mat (C.a i).ψ)
        (K := fun _ => (C.a i).J₀) hy.1 ((hL y hy.1).diffAt hy.1) (Patch.diffAt_push hc hy.1 hy.2)
        fun w => C.mat_out i hy.1 w
      rw [dbarC_push_locSol h C i v hy.1 hy.2, C.out_in i hy.1] at h1
      have h2 : (C.a i).dbar (JJ.mat (C.a i).ψ) (locRead h C i v) y = _ := h1
      simp only [Patch.formOf, if_pos hy]
      rw [h2, ← reconL_apply, ← reconL_apply, ← reconL_apply, ← _root_.map_add,
        ← _root_.map_add, locRead, add_assoc]
      rfl
    · simp only [Patch.formOf, if_neg hy, add_zero]

/-- **`D P ξ - ξ` is of class `(3, δ₁)`** for `ξ` of class `(2, δ₀)`. -/
theorem right_remainder (v : h.forms JJ 0) :
    FormClass u 3 (δ 1) (D.toFun (h.sec (param h C 0 v)) - h.form JJ v) := by
  have hu := h.smooth.continuous
  choose R hR hR0 hRχ hD using fun i => D.exists_toFun_locRead h C i
  have h1 : D.toFun (h.sec (param h C 0 v)) - h.form JJ v =
      ∑ i, (C.a i).formOf JJ fun y => R i y ((C.a i).push (locSol h C i v) y) := by
    rw [sec_param, D.map_sum h.smooth (h.nonneg 0) (h.lt 0) _ fun i =>
      secClass_locRead (n := 0) h C i v (h.formClass_form v)]
    simp only [hD, Finset.sum_add_distrib]
    have h2 : ∑ i, (C.a i).formOf JJ (fun y => C.ρ i y • (C.a i).formFun (h.form JJ v) y) =
        h.form JJ v := by
      funext y
      rw [Finset.sum_apply]
      simp only [Patch.formOf_smul _ (h.isForm_form v) (C.supp_ρ _) y, ← Finset.sum_smul, C.sum_ρ,
        one_smul]
    rw [h2, add_sub_cancel_left]
  have h3 : ∀ i, IsForm JJ ((C.a i).formOf JJ fun y => R i y ((C.a i).push (locSol h C i v) y)) ∧
      FormClass u 3 (δ 1)
        ((C.a i).formOf JJ fun y => R i y ((C.a i).push (locSol h C i v) y)) := fun i => by
    obtain ⟨c, hc⟩ := locSol_class_zero h C i v
    have h4 : ∀ y ∉ tsupport (C.χ i), (tsupport (C.χ i)).indicator
        (fun y => R i y ((C.a i).push (locSol h C i v) y)) y = 0 := fun y hy =>
      indicator_of_notMem hy _
    have e : (tsupport (C.χ i)).indicator (fun y => R i y ((C.a i).push (locSol h C i v) y)) =
        fun y => (tsupport (C.χ i)).indicator
          (fun y => R i y ((C.a i).push (locSol h C i v) y)) y := rfl
    have h5 : (C.a i).formOf JJ (fun y => R i y ((C.a i).push (locSol h C i v) y)) =
        (C.a i).formOf JJ ((tsupport (C.χ i)).indicator
          fun y => R i y ((C.a i).push (locSol h C i v) y)) := funext fun y => by
      by_cases hy : y ∈ (C.a i).κ.source ∧ y ∉ nodalPts X
      · simp only [Patch.formOf, if_pos hy]
        by_cases hyχ : y ∈ tsupport (C.χ i)
        · rw [indicator_of_mem hyχ]
        · rw [indicator_of_notMem hyχ, hRχ i y hy.1 hyχ, zero_apply]
      · simp only [Patch.formOf, if_neg hy]
    have h6 : ∀ y ∈ (C.a i).κ.source, (C.a i).PtAt 3 (δ 1) ((tsupport (C.χ i)).indicator
        fun y => R i y ((C.a i).push (locSol h C i v) y)) y := fun y hy => by
      refine ((((Patch.ptAt_push hc.half hy).mul_zero hy (hR i y hy) (hR0 i y hy)).mono le_rfl
        (h.nonneg 1) (by linarith [h.lt 1, h.nonneg 0]))).congr hy ?_
      filter_upwards [(C.a i).κ.open_source.mem_nhds hy] with z hz _
      by_cases hzχ : z ∈ tsupport (C.χ i)
      · rw [indicator_of_mem hzχ]
      · rw [indicator_of_notMem hzχ, hRχ i z hz hzχ, zero_apply]
    rw [h5]
    exact ⟨Patch.isForm_formOf h.smooth Patch.isCompact_tsupport' (C.supp_χ i) h4 h6,
      Patch.formClass_formOf h.smooth Patch.isCompact_tsupport' (C.supp_χ i) h4 h6 (h.nonneg 1)⟩
  rw [h1]
  exact formClass_sum h.smooth (h.nonneg 1) _ (fun i => (h3 i).1) fun i => (h3 i).2

/-! ## 5. The remainder `P D - 1` -/

/-- The class of the function in polar coordinates, for a function with support in a compact subset
of the patch. -/
lemma cylClass_pull_on (a : Patch E u) {k : ℕ} {d : ℝ} (hd : 0 ≤ d) {f : X.S → E} {K : Set X.S}
    (hK : IsCompact K) (hKs : K ⊆ a.κ.source) (hf : ∀ y ∈ a.κ.source, y ∉ K → f y = 0)
    (hc : ∀ y ∈ a.κ.source, a.PtAt k d f y) : CylClass k d (a.pull f) := by
  have e : ∀ y ∈ a.κ.source, K.indicator f y = f y := fun y hy => by
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]
    · rw [indicator_of_notMem hyK, hf y hy hyK]
  have e' : a.pull f = a.pull (K.indicator f) := funext fun p => by
    by_cases hp : p ∈ a.dom
    · rw [Patch.pull_of_mem hp, Patch.pull_of_mem hp, e _ (Patch.pt_mem hp)]
    · rw [Patch.pull_of_notMem hp, Patch.pull_of_notMem hp]
  rw [e']
  refine Patch.cylClass_pull hK hKs (fun y hy => indicator_of_notMem hy _) (fun y hy => ?_) hd
  refine (hc y hy).congr hy ?_
  filter_upwards [a.κ.open_source.mem_nhds hy] with z hz _ using (e z hz).symm

/-- **The local solution for `ξ = D η`** is `ρ Φ⁻¹ (η - c)` up to a function of the next class. -/
theorem exists_locSol_split {n : ℕ} (v : h.sections 0)
    (hv : SecClass (3 + n) (δ n) u (h.sec v)) :
    ∃ (c c' : E) (q : ℝ × ℝ → E), AsymClass (3 + n + 1) (δ (n + 1)) c' q ∧
      (∀ y ∈ (C.a i).κ.source, y ∈ nodalPts X → c = secRead u (C.a i).ψ (h.sec v) y) ∧
      ∀ p ∈ (C.a i).dom, locSol h C i (D.op h 0 v) p =
        C.gaugeIn i ((C.a i).pt p) (secRead u (C.a i).ψ (h.sec v) ((C.a i).pt p) - c) + q p := by
  have hu := h.smooth.continuous
  have hnn := h.nonneg n
  have hn1 := h.nonneg (n + 1)
  have hlt := h.lt (n + 1)
  obtain ⟨N, hN, hN0, hD⟩ := D.formFun_eq hu (C.a i).toPatch
  obtain ⟨c, hc0, hc⟩ := Patch.exists_ptAt_sub (a := (C.a i).toPatch) (Nat.le_add_right 3 n)
    (MapClass.of_contMDiff h.smooth (Nat.le_add_right 3 n) hnn (h.lt n)) hv
  have hL := fun y hy => C.smoothNear_in i hu (y := y) hy
  set M := JJ.mat (C.a i).ψ
  set F := secRead u (C.a i).ψ (h.sec v)
  set z : X.S → E := fun y => C.gaugeIn i y (F y - c) with hz
  set R : X.S → E →L[ℝ] E := fun y => (C.gaugeIn i y).comp (N y) -
    (C.a i).gaugeErr (fun _ => (C.a i).J₀) (C.gaugeIn i) y with hR
  set r : X.S → E := fun y => R y (F y - c) + C.gaugeIn i y (N y c) with hr
  have hRs : ∀ y ∈ (C.a i).κ.source, SmoothNear R y := fun y hy => by
    filter_upwards [Patch.smoothNear_gaugeErr hy (Eventually.of_forall fun _ => contMDiffAt_const)
      (hL y hy), hN y hy, hL y hy] with w h1 h2 h3
    exact (h3.clm_comp h2).sub h1
  have hR0 : ∀ y ∈ (C.a i).κ.source, y ∈ nodalPts X → R y = 0 := fun y hy hyn => by
    simp only [hR, Patch.gaugeErr_node hy hyn, hN0 y hy hyn, ContinuousLinearMap.comp_zero,
      sub_zero]
  have hRρ : ∀ y ∈ (C.a i).κ.source, y ∉ tsupport (C.ρ i) → R y = 0 := fun y hy hyρ => by
    simp only [hR, Patch.gaugeErr_zero hy (C.in_eventually i hyρ), C.in_zero i hyρ,
      ContinuousLinearMap.zero_comp, sub_zero]
  -- the classes
  have hzc : CylClass (3 + n) (δ n) ((C.a i).pull z) := Patch.cylClass_pull Patch.isCompact_tsupport'
    (C.supp_ρ i) (fun y hy => by rw [hz]; simp only [C.in_zero i hy, zero_apply])
    (fun y hy => (hc y hy).mul hy (hL y hy)) hnn
  have hzd : ∀ y ∈ (C.a i).κ.source, y ∉ nodalPts X → (C.a i).DiffAt (fun w => F w - c) y :=
    fun y hy hyn => Patch.diffAt_of_ptAt (Nat.le_add_right 3 n) hc hy hyn
  have hrc : CylClass (3 + n) (δ (n + 1)) ((C.a i).pull r) := by
    refine cylClass_pull_on _ hn1 Patch.isCompact_tsupport' (C.supp_ρ i) (fun y hy hyρ => ?_)
      fun y hy => ?_
    · simp only [hr, hRρ y hy hyρ, C.in_zero i hyρ, zero_apply, add_zero]
    · refine (((hc y hy).mul_zero hy (hRs y hy) (hR0 y hy)).mono le_rfl hn1 (by linarith)).add
        (Patch.PtAt.of_smooth hy ?_ (fun hyn => ?_) hn1 hlt)
      · filter_upwards [hL y hy, hN y hy] with w h1 h2
        exact h1.clm_apply (h2.clm_apply contMDiffAt_const)
      · simp only [hN0 y hy hyn, zero_apply, _root_.map_zero]
  obtain ⟨c', q, hq, hqe⟩ := exists_solution (C.a i).sq (h.pos.trans_le
    (h.mono.monotone (Nat.zero_le (n + 1)))) hlt (by omega) hrc
  refine ⟨c, c', q, hq, hc0, fun p hp => ?_⟩
  -- uniqueness
  obtain ⟨c'', hs⟩ := locSol_class_zero h C i (D.op h 0 v)
  have hz3 : CylClass 3 (δ 0) ((C.a i).pull z) :=
    hzc.mono (Nat.le_add_right 3 n) (h.nonneg 0) (h.mono.monotone (Nat.zero_le n))
  have hq3 : AsymClass 3 (δ 0) c' q :=
    hq.mono (by omega) (h.nonneg 0) (h.mono.monotone (Nat.zero_le (n + 1)))
  have hsum : AsymClass 3 (δ 0) c' fun p => (C.a i).pull z p + q p := by
    have h1 := CylClass.add hz3 hq3
    simpa only [AsymClass, add_assoc] using h1
  have heq : ∀ p, dbarC (C.a i).J₀ (fun p => (C.a i).pull z p + q p) p =
      dbarC (C.a i).J₀ (locSol h C i (D.op h 0 v)) p := fun p => by
    have d1 := (hz3.contDiff_one le_rfl).differentiable (by simp) p
    have d2 := (hq3.contDiff_one le_rfl).differentiable (by simp) p
    have h1 : dbarC (C.a i).J₀ (fun p => (C.a i).pull z p + q p) p =
        dbarC (C.a i).J₀ ((C.a i).pull z) p + dbarC (C.a i).J₀ q p := by
      rw [dbarC, fderiv_fun_add d1 d2, dbarC, dbarC]
      simp only [add_apply, _root_.map_add]
      module
    rw [h1, hqe, locSol_eq, D.op_spec, locRhs, Patch.dbarC_pull Patch.isCompact_tsupport'
      (C.supp_ρ i) (fun y hy => by rw [C.in_zero i hy, zero_apply])
      fun y hy hyn => ((hL y hy).diffAt hy).clm (hzd y hy hyn)]
    by_cases hp : p ∈ (C.a i).dom
    · rw [Patch.pull_of_mem hp, Patch.pull_of_mem hp, Patch.pull_of_mem hp]
      have hy := Patch.pt_mem hp
      have hyn := Patch.pt_off hp
      have hF : (C.a i).DiffAt F ((C.a i).pt p) := diffAt_secRead h.smooth (h.nonneg 0) (h.lt 0)
        (h.secClass_sec v) hy hyn
      rw [hD _ _ hy hyn hF, ← Patch.dbar_sub_const _ F c,
        Patch.dbar_comp (K := M) hy ((hL _ hy).diffAt hy) (hzd _ hy hyn)
          fun w => C.in_mat i hy w, hr, hR]
      change _ = C.gaugeIn i _ (_ + N _ (F _))
      simp only [sub_apply, ContinuousLinearMap.comp_apply, _root_.map_add, map_sub]
      module
    · rw [Patch.pull_of_notMem hp, Patch.pull_of_notMem hp, Patch.pull_of_notMem hp, add_zero]
  have := congrFun (solution_unique (C.a i).sq h.pos (h.lt 0) hsum hs heq).1 p
  rw [← this, Patch.pull_of_mem hp]

/-- **`P D η - η` is of class `(4 + n, δ_{n+1})`** for `η` of class `(3 + n, δ_n)`. -/
theorem left_remainder {n : ℕ} (v : h.sections 0) (hv : SecClass (3 + n) (δ n) u (h.sec v)) :
    SecClass (3 + n + 1) (δ (n + 1)) u (h.sec (param h C 0 (D.op h 0 v)) - h.sec v) := by
  have hn1 := h.nonneg (n + 1)
  have hlt := h.lt (n + 1)
  have hu' : MapClass (E := E) (3 + n + 1) (δ (n + 1)) u :=
    MapClass.of_contMDiff h.smooth (by omega) hn1 hlt
  choose c c' q hq hc hs using fun i => D.exists_locSol_split h C i v hv
  -- the two families of remainders
  have h1 : ∀ i, SecClass (3 + n + 1) (δ (n + 1)) u
      ((C.a i).secOf fun y => C.gaugeOut i y ((C.a i).push (q i) y)) := fun i =>
    Patch.secClass_secOf Patch.isCompact_tsupport' (C.supp_χ i)
      (fun y hy => by rw [C.out_zero i hy, zero_apply])
      (fun y hy => ((Patch.ptAt_push (hq i).half hy).mul hy
        (C.smoothNear_out i h.smooth.continuous hy)).sub_value fun hyn => by
          rw [Patch.push_node hyn, _root_.map_zero]) hn1
  have h2 : ∀ i, SecClass (3 + n + 1) (δ (n + 1)) u
      ((C.a i).secOf fun y => -(C.ρ i y • c i)) := fun i =>
    Patch.secClass_secOf Patch.isCompact_tsupport' (C.supp_ρ i)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, neg_zero])
      (fun y hy => Patch.PtAt.of_smooth hy (Eventually.of_forall fun w =>
        (((C.smooth_ρ i w).smul contMDiffAt_const).neg).sub contMDiffAt_const)
        (fun _ => sub_self _) hn1 hlt) hn1
  have h3 : h.sec (param h C 0 (D.op h 0 v)) - h.sec v =
      ∑ i, ((C.a i).secOf (fun y => C.gaugeOut i y ((C.a i).push (q i) y)) +
        (C.a i).secOf fun y => -(C.ρ i y • c i)) := by
    have h4 : ∀ i y, ((C.a i).secOf (locRead h C i (D.op h 0 v)) y : E) =
        C.ρ i y • (h.sec v y : E) +
          (((C.a i).secOf (fun y => C.gaugeOut i y ((C.a i).push (q i) y)) y : E) +
            ((C.a i).secOf (fun y => -(C.ρ i y • c i)) y : E)) := fun i y => by
      by_cases hy : y ∈ (C.a i).κ.source
      · rw [← Patch.secOf_secRead (η := h.sec v) hy]
        simp only [Patch.secOf, if_pos hy]
        rw [← _root_.map_smul, ← _root_.map_add, ← _root_.map_add]
        congr 1
        by_cases hyn : y ∈ nodalPts X
        · rw [locRead_node h C i _ hyn, Patch.push_node hyn, _root_.map_zero, hc i y hy hyn]
          simp
        · have hp := Patch.coord_mem hy hyn
          rw [locRead, Patch.push_of_mem hy hyn, hs i _ hp, Patch.pt_coord hy hyn, _root_.map_add,
            C.out_in i hy, Patch.push_of_mem hy hyn, smul_sub]
          abel
      · simp only [Patch.secOf, if_neg hy]
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (C.supp_ρ i h), zero_smul, add_zero,
          add_zero]
    rw [sec_param, sub_eq_iff_eq_add]
    funext y
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => h4 i y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, C.sum_ρ, one_smul, add_comm]
    rfl
  rw [h3]
  exact SecClass.sum (by omega) hu' hn1 _ fun i _ => (h1 i).add (by omega) hu' (h2 i)

end CROperator

end GWMemoir.General
