import GWMemoir.NodeKSH1

/-!
# Sections of `TS²` and anti-linear sections of `Hom_ℝ(TS², TS²)` in the two charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (p. 15): `Γ₀(α)` is the
space of smooth sections of `TS → S` vanishing at the special points, and `Ω^{0,1}(α)` the space
of complex anti-linear sections of `Hom_ℝ(TS, TS) → S`.  On `S²` (tangent spaces `E2`, complex
structure `jStdMap`) a section is read in the holomorphic charts `χ` (`nodeU_chart`) and
`σ = sig` through the derivatives `Dχ`, `Dσ` (`DsigS`):

* `nodeKS_vfCoef ξ = (z ↦ Dχ ξ(χ⁻¹ z), w ↦ Dσ ξ(σ⁻¹ w))`; `ξ` is smooth when both are
  (`nodeKS_IsSmoothVF`);
* `nodeKS_formCoef η = (z ↦ Dχ η(χ⁻¹ z)(Dχ⁻¹(z) 1), w ↦ Dσ η(σ⁻¹ w)(Dσ⁻¹(w) 1))`; `η` is smooth
  when both are (`nodeKS_IsSmoothForm`).

Results: **`nodeKS_vfCoef_bijOn`**: `nodeKS_vfCoef` maps the smooth sections of `TS²` vanishing
at `P` bijectively onto `nodeKS_Gam0 P`; **`nodeKS_formCoef_bijOn`**: `nodeKS_formCoef` maps the
smooth anti-linear sections of `Hom_ℝ(TS², TS²)` bijectively onto `nodeKS_Om`.  Both maps are
real linear and turn `j` into multiplication by `i`, so `Γ₀`, `Ω^{0,1}`, `∂̄` (which in these
charts is `∂/∂z̄`, the formula of the Memoir) and `H¹` of `NodeKSH1` are those of the Memoir.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-- `Dχ` at `y`. -/
abbrev nodeKS_Dchi (y : S2) : E2 →L[ℝ] ℂ := DsigS (-1) (by norm_num) y

/-- `Dσ` at `y`. -/
abbrev nodeKS_Dsig (y : S2) : E2 →L[ℝ] ℂ := DsigS 1 (by norm_num) y

/-- `Dχ⁻¹` at `z`. -/
abbrev nodeKS_Dchi' (z : ℂ) : ℂ →L[ℝ] E2 := DtauS (-1) (by norm_num) z

/-- `Dσ⁻¹` at `w`. -/
abbrev nodeKS_Dsig' (w : ℂ) : ℂ →L[ℝ] E2 := DtauS 1 (by norm_num) w

/-- **The change of charts on tangent vectors**: `Dσ = -w² Dχ` at `σ⁻¹ w = χ⁻¹(1/w)`. -/
lemma nodeKS_Dsig_eq {w : ℂ} (hw : w ≠ 0) (v : E2) :
    nodeKS_Dsig (sig.symm w) v = -(w ^ 2) * nodeKS_Dchi (nodeU_chart.symm w⁻¹) v := by
  have hy : nodeU_chart.symm w⁻¹ = sig.symm w := holChart_neg_symm_inv w hw
  set c := nodeKS_Dchi (nodeU_chart.symm w⁻¹) v
  have hv : v = nodeKS_Dchi' w⁻¹ c := (DtauS_DsigS (-1) (by norm_num) w⁻¹ v).symm
  have hn := DtauS_neg (inv_ne_zero hw) c
  rw [inv_inv] at hn
  have e : nodeKS_Dsig (sig.symm w) v = -((w⁻¹) ^ 2)⁻¹ * c := by
    conv_lhs => rw [hv]
    change DsigS 1 _ (sig.symm w) (DtauS (-1) _ w⁻¹ c) = _
    rw [hn]
    exact DsigS_DtauS 1 (by norm_num) w _
  rw [e, inv_pow, inv_inv]

/-! ## 1. Vector fields -/

/-- The coefficients of a section `ξ` of `TS²` in the charts `χ` and `σ`. -/
def nodeKS_vfCoef (ξ : S2 → E2) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => nodeKS_Dchi (nodeU_chart.symm z) (ξ (nodeU_chart.symm z)),
    fun w => nodeKS_Dsig (sig.symm w) (ξ (sig.symm w)))

/-- A section of `TS²` is **smooth** if its coefficients in both charts are smooth. -/
def nodeKS_IsSmoothVF (ξ : S2 → E2) : Prop :=
  ContDiff ℝ ∞ (nodeKS_vfCoef ξ).1 ∧ ContDiff ℝ ∞ (nodeKS_vfCoef ξ).2

lemma nodeKS_vfCoef_rel (ξ : S2 → E2) {w : ℂ} (hw : w ≠ 0) :
    (nodeKS_vfCoef ξ).2 w = -(w ^ 2) * (nodeKS_vfCoef ξ).1 w⁻¹ := by
  have hy : nodeU_chart.symm w⁻¹ = sig.symm w := holChart_neg_symm_inv w hw
  change nodeKS_Dsig (sig.symm w) (ξ (sig.symm w)) =
    -(w ^ 2) * nodeKS_Dchi (nodeU_chart.symm w⁻¹) (ξ (nodeU_chart.symm w⁻¹))
  rw [nodeKS_Dsig_eq hw, hy]

lemma nodeKS_vfCoef_mem {ξ : S2 → E2} (h : nodeKS_IsSmoothVF ξ) : nodeKS_vfCoef ξ ∈ nodeKS_VF :=
  ⟨h.1, h.2, fun _ hw => nodeKS_vfCoef_rel ξ hw⟩

/-- `ξ(y) = 0` exactly when the coefficient of `ξ` vanishes at `y` (`nodeKS_vanish`). -/
lemma nodeKS_vanish_iff (ξ : S2 → E2) (y : S2) : nodeKS_vanish (nodeKS_vfCoef ξ) y ↔ ξ y = 0 := by
  by_cases hy : y = -pt 2
  · subst hy
    have hinj := injective_DsigS 1 (by norm_num) 0
    have h0 : sig.symm 0 = -pt 2 := nodeSa_sig_symm_zero
    have e : (nodeKS_vfCoef ξ).2 0 = nodeKS_Dsig (sig.symm 0) (ξ (sig.symm 0)) := rfl
    constructor
    · intro h
      have h2 := h.1 rfl
      rw [e] at h2
      rw [← h0]
      exact hinj (h2.trans (map_zero _).symm)
    · intro h
      refine ⟨fun _ => ?_, fun h' => absurd rfl h'⟩
      rw [e, h0, h, map_zero]
  · have hinj := injective_DsigS (-1) (by norm_num) (nodeU_chart y)
    have hc : nodeU_chart.symm (nodeU_chart y) = y := nodeSa_chi_symm_chi hy
    have e : (nodeKS_vfCoef ξ).1 (nodeU_chart y) =
        nodeKS_Dchi (nodeU_chart.symm (nodeU_chart y)) (ξ (nodeU_chart.symm (nodeU_chart y))) :=
      rfl
    constructor
    · intro h
      have h2 := h.2 hy
      rw [e] at h2
      have := hinj (h2.trans (map_zero _).symm)
      rwa [hc] at this
    · intro h
      refine ⟨fun h' => absurd h' hy, fun _ => ?_⟩
      rw [e, hc, h, map_zero]

lemma nodeKS_vfCoef_injective : Injective nodeKS_vfCoef := by
  intro ξ ξ' h
  funext y
  have hsub : nodeKS_vfCoef (fun x => ξ x - ξ' x) = 0 := by
    have e : nodeKS_vfCoef (fun x => ξ x - ξ' x) = nodeKS_vfCoef ξ - nodeKS_vfCoef ξ' := by
      refine Prod.ext (funext fun z => ?_) (funext fun w => ?_) <;>
        simp [nodeKS_vfCoef, map_sub]
    rw [e, h, sub_self]
  have hv : nodeKS_vanish (nodeKS_vfCoef fun x => ξ x - ξ' x) y := by
    rw [hsub]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  exact sub_eq_zero.1 ((nodeKS_vanish_iff _ y).1 hv)

/-- Every pair in `nodeKS_VF` is the pair of coefficients of a smooth section of `TS²`. -/
theorem nodeKS_vfCoef_surjective {X : (ℂ → ℂ) × (ℂ → ℂ)} (hX : X ∈ nodeKS_VF) :
    ∃ ξ : S2 → E2, nodeKS_IsSmoothVF ξ ∧ nodeKS_vfCoef ξ = X := by
  classical
  let ξ : S2 → E2 := fun y => if y = -pt 2 then nodeKS_Dsig' 0 (X.2 0)
    else nodeKS_Dchi' (nodeU_chart y) (X.1 (nodeU_chart y))
  have e : nodeKS_vfCoef ξ = X := by
    refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
    · change nodeKS_Dchi (nodeU_chart.symm z) (ξ (nodeU_chart.symm z)) = X.1 z
      simp only [ξ, if_neg (nodeSa_chi_symm_ne z), nodeSa_chi_chi_symm]
      exact DsigS_DtauS (-1) (by norm_num) z _
    · change nodeKS_Dsig (sig.symm w) (ξ (sig.symm w)) = X.2 w
      by_cases hw : w = 0
      · subst hw
        simp only [ξ, if_pos nodeSa_sig_symm_zero]
        exact DsigS_DtauS 1 (by norm_num) 0 _
      · have hy : nodeU_chart.symm w⁻¹ = sig.symm w := holChart_neg_symm_inv w hw
        have hne : sig.symm w ≠ -pt 2 := by rw [← hy]; exact nodeSa_chi_symm_ne _
        have hc : nodeU_chart (sig.symm w) = w⁻¹ := by rw [← hy]; exact nodeSa_chi_chi_symm _
        simp only [ξ, if_neg hne, hc]
        rw [nodeKS_Dsig_eq hw]
        change -(w ^ 2) * DsigS (-1) _ (nodeU_chart.symm w⁻¹) (DtauS (-1) _ w⁻¹ (X.1 w⁻¹)) = _
        rw [DsigS_DtauS (-1) (by norm_num) w⁻¹, hX.2.2 w hw]
  refine ⟨ξ, ?_, e⟩
  rw [nodeKS_IsSmoothVF, e]
  exact ⟨hX.1, hX.2.1⟩

/-- The smooth sections of `TS²` vanishing at the points `P i`: the Memoir's `Γ₀`. -/
def nodeKS_Gam0Sec {n : ℕ} (P : Fin n → S2) : Set (S2 → E2) :=
  {ξ | nodeKS_IsSmoothVF ξ ∧ ∀ i, ξ (P i) = 0}

/-- **`Γ₀` read in the charts**: the coefficient map is a bijection from the smooth sections of
`TS²` vanishing at `P` onto `nodeKS_Gam0 P`. -/
theorem nodeKS_vfCoef_bijOn {n : ℕ} (P : Fin n → S2) :
    BijOn nodeKS_vfCoef (nodeKS_Gam0Sec P) (nodeKS_Gam0 P) := by
  refine ⟨fun ξ hξ => ⟨nodeKS_vfCoef_mem hξ.1, fun i => (nodeKS_vanish_iff ξ (P i)).2 (hξ.2 i)⟩,
    nodeKS_vfCoef_injective.injOn, fun X hX => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := nodeKS_vfCoef_surjective hX.1
  exact ⟨ξ, ⟨hξ, fun i => (nodeKS_vanish_iff ξ (P i)).1 (hX.2 i)⟩, rfl⟩

/-- The coefficient map turns `j` into multiplication by `i`. -/
lemma nodeKS_vfCoef_j (ξ : S2 → E2) :
    nodeKS_vfCoef (fun y => jStdMap y (ξ y)) = Complex.I • nodeKS_vfCoef ξ := by
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · exact DsigS_j (-1) (by norm_num) _ (holChart_symm_mem (-1) (by norm_num) z) _
  · exact DsigS_j 1 (by norm_num) _ (holChart_symm_mem 1 (by norm_num) w) _

/-! ## 2. Anti-linear forms -/

/-- `η` is complex anti-linear: `η(y)(j v) = -j η(y)(v)`. -/
def nodeKS_IsAnti (η : S2 → E2 →L[ℝ] E2) : Prop :=
  ∀ y v, η y (jStdMap y v) = -jStdMap y (η y v)

/-- In a chart, an anti-linear form is `c ↦ c̄ · coefficient`. -/
lemma nodeKS_form_chart (s : ℝ) (hs : s ^ 2 = 1) {η : S2 → E2 →L[ℝ] E2} (hη : nodeKS_IsAnti η)
    (z c : ℂ) :
    DsigS s hs ((holChart s hs).symm z) (η ((holChart s hs).symm z) (DtauS s hs z c)) =
      (starRingEnd ℂ) c *
        DsigS s hs ((holChart s hs).symm z) (η ((holChart s hs).symm z) (DtauS s hs z 1)) := by
  set y := (holChart s hs).symm z
  have hsrc := holChart_symm_mem s hs z
  have hc : c = c.re • (1 : ℂ) + c.im • (Complex.I * 1) := by apply Complex.ext <;> simp
  have hj : DsigS s hs y (η y (DtauS s hs z (Complex.I * 1))) =
      -(Complex.I * DsigS s hs y (η y (DtauS s hs z 1))) := by
    rw [DtauS_I, hη, map_neg, DsigS_j s hs y hsrc]
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hj]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]
  ring

/-- The coefficients `g dz̄ ⊗ ∂_z = h dw̄ ⊗ ∂_w` of a form `η`. -/
def nodeKS_formCoef (η : S2 → E2 →L[ℝ] E2) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z => nodeKS_Dchi (nodeU_chart.symm z) (η (nodeU_chart.symm z) (nodeKS_Dchi' z 1)),
    fun w => nodeKS_Dsig (sig.symm w) (η (sig.symm w) (nodeKS_Dsig' w 1)))

/-- A form is **smooth** if its coefficients in both charts are smooth. -/
def nodeKS_IsSmoothForm (η : S2 → E2 →L[ℝ] E2) : Prop :=
  ContDiff ℝ ∞ (nodeKS_formCoef η).1 ∧ ContDiff ℝ ∞ (nodeKS_formCoef η).2

lemma nodeKS_formCoef_rel {η : S2 → E2 →L[ℝ] E2} (hη : nodeKS_IsAnti η) {w : ℂ} (hw : w ≠ 0) :
    (nodeKS_formCoef η).2 w = w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * (nodeKS_formCoef η).1 w⁻¹ := by
  have hy : nodeU_chart.symm w⁻¹ = sig.symm w := holChart_neg_symm_inv w hw
  have hn := DtauS_neg (inv_ne_zero hw) (-((w⁻¹) ^ 2))
  rw [inv_inv] at hn
  have h1 : -(((w⁻¹) ^ 2)⁻¹) * -((w⁻¹) ^ 2) = (1 : ℂ) := by field_simp
  rw [h1] at hn
  change nodeKS_Dsig (sig.symm w) (η (sig.symm w) (DtauS 1 _ w 1)) =
    w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ *
      nodeKS_Dchi (nodeU_chart.symm w⁻¹) (η (nodeU_chart.symm w⁻¹) (nodeKS_Dchi' w⁻¹ 1))
  rw [← hn, nodeKS_Dsig_eq hw, ← hy]
  have := nodeKS_form_chart (-1) (by norm_num) hη w⁻¹ (-((w⁻¹) ^ 2))
  change -(w ^ 2) * DsigS (-1) _ (nodeU_chart.symm w⁻¹)
    (η (nodeU_chart.symm w⁻¹) (DtauS (-1) _ w⁻¹ (-((w⁻¹) ^ 2)))) = _
  rw [this]
  simp only [map_neg, map_pow, map_inv₀]
  change _ = w ^ 2 * ((starRingEnd ℂ) w ^ 2)⁻¹ * DsigS (-1) _ (nodeU_chart.symm w⁻¹)
    (η (nodeU_chart.symm w⁻¹) (DtauS (-1) _ w⁻¹ 1))
  rw [inv_pow]
  ring

lemma nodeKS_formCoef_mem {η : S2 → E2 →L[ℝ] E2} (hη : nodeKS_IsAnti η)
    (h : nodeKS_IsSmoothForm η) : nodeKS_formCoef η ∈ nodeKS_Om :=
  ⟨h.1, h.2, fun _ hw => nodeKS_formCoef_rel hη hw⟩

/-- An anti-linear form is determined by its coefficients. -/
lemma nodeKS_formCoef_injOn :
    InjOn nodeKS_formCoef {η : S2 → E2 →L[ℝ] E2 | nodeKS_IsAnti η} := by
  intro η hη η' hη' h
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hy : y = -pt 2
  · subst hy
    have h0 : sig.symm 0 = -pt 2 := nodeSa_sig_symm_zero
    have hinj := injective_DsigS 1 (by norm_num) 0
    rw [h0] at hinj
    apply hinj
    have hv : v = DtauS 1 (by norm_num) 0 (DsigS 1 (by norm_num) (sig.symm 0) v) :=
      (DtauS_DsigS 1 (by norm_num) 0 v).symm
    rw [h0] at hv
    rw [hv]
    have e := nodeKS_form_chart 1 (by norm_num) hη 0 (DsigS 1 (by norm_num) (-pt 2) v)
    have e' := nodeKS_form_chart 1 (by norm_num) hη' 0 (DsigS 1 (by norm_num) (-pt 2) v)
    have hc := congrFun (congrArg Prod.snd h) 0
    change nodeKS_Dsig (sig.symm 0) (η (sig.symm 0) (nodeKS_Dsig' 0 1)) =
      nodeKS_Dsig (sig.symm 0) (η' (sig.symm 0) (nodeKS_Dsig' 0 1)) at hc
    rw [h0] at e e' hc
    change DsigS 1 _ (-pt 2) _ = DsigS 1 _ (-pt 2) _
    rw [e, e', hc]
  · have hc : nodeU_chart.symm (nodeU_chart y) = y := nodeSa_chi_symm_chi hy
    have hinj := injective_DsigS (-1) (by norm_num) (nodeU_chart y)
    rw [hc] at hinj
    apply hinj
    set z := nodeU_chart y
    have hv : v = DtauS (-1) (by norm_num) z (DsigS (-1) (by norm_num) (nodeU_chart.symm z) v) :=
      (DtauS_DsigS (-1) (by norm_num) z v).symm
    rw [hc] at hv
    rw [hv]
    have e := nodeKS_form_chart (-1) (by norm_num) hη z (DsigS (-1) (by norm_num) y v)
    have e' := nodeKS_form_chart (-1) (by norm_num) hη' z (DsigS (-1) (by norm_num) y v)
    have hcz := congrFun (congrArg Prod.fst h) z
    change nodeKS_Dchi (nodeU_chart.symm z) (η (nodeU_chart.symm z) (nodeKS_Dchi' z 1)) =
      nodeKS_Dchi (nodeU_chart.symm z) (η' (nodeU_chart.symm z) (nodeKS_Dchi' z 1)) at hcz
    rw [hc] at e e' hcz
    change DsigS (-1) _ y _ = DsigS (-1) _ y _
    rw [e, e', hcz]

/-- The anti-linear map `v ↦ Dσ_s⁻¹(z)(g · conj(Dσ_s(y) v))` at `y`, `z = σ_s y`. -/
def nodeKS_formAt (s : ℝ) (hs : s ^ 2 = 1) (y : S2) (g : ℂ) : E2 →L[ℝ] E2 :=
  (DtauS s hs (holChart s hs y)).comp
    ((g • Complex.conjCLE.toContinuousLinearMap).comp (DsigS s hs y))

lemma nodeKS_formAt_apply (s : ℝ) (hs : s ^ 2 = 1) (y : S2) (g : ℂ) (v : E2) :
    nodeKS_formAt s hs y g v =
      DtauS s hs (holChart s hs y) (g * (starRingEnd ℂ) (DsigS s hs y v)) :=
  rfl

lemma nodeKS_formAt_anti (s : ℝ) (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (g : ℂ) (v : E2) :
    nodeKS_formAt s hs y g (jStdMap y v) = -jStdMap y (nodeKS_formAt s hs y g v) := by
  have hyy : (holChart s hs).symm (holChart s hs y) = y := (holChart s hs).left_inv hy
  rw [nodeKS_formAt_apply, nodeKS_formAt_apply, DsigS_j s hs y hy]
  have e1 : g * (starRingEnd ℂ) (Complex.I * DsigS s hs y v) =
      Complex.I * (-(g * (starRingEnd ℂ) (DsigS s hs y v))) := by
    rw [map_mul, Complex.conj_I]; ring
  rw [e1, DtauS_I, hyy, map_neg, map_neg]

lemma nodeKS_formAt_coef (s : ℝ) (hs : s ^ 2 = 1) (z g : ℂ) :
    DsigS s hs ((holChart s hs).symm z)
      (nodeKS_formAt s hs ((holChart s hs).symm z) g (DtauS s hs z 1)) = g := by
  rw [nodeKS_formAt_apply, DsigS_DtauS, holChart_holChart_symm, DsigS_DtauS, map_one, mul_one]

/-- Every pair in `nodeKS_Om` is the pair of coefficients of a smooth anti-linear form. -/
theorem nodeKS_formCoef_surjective {G : (ℂ → ℂ) × (ℂ → ℂ)} (hG : G ∈ nodeKS_Om) :
    ∃ η : S2 → E2 →L[ℝ] E2, nodeKS_IsAnti η ∧ nodeKS_IsSmoothForm η ∧ nodeKS_formCoef η = G := by
  classical
  let η : S2 → E2 →L[ℝ] E2 := fun y => if y = -pt 2 then nodeKS_formAt 1 (by norm_num) y (G.2 0)
    else nodeKS_formAt (-1) (by norm_num) y (G.1 (nodeU_chart y))
  have hη1 : ∀ y, y = -pt 2 → η y = nodeKS_formAt 1 (by norm_num) y (G.2 0) :=
    fun y hy => if_pos hy
  have hη2 : ∀ y, y ≠ -pt 2 → η y = nodeKS_formAt (-1) (by norm_num) y (G.1 (nodeU_chart y)) :=
    fun y hy => if_neg hy
  clear_value η
  have hanti : nodeKS_IsAnti η := by
    intro y v
    by_cases hy : y = -pt 2
    · have hsrc : y ∈ (holChart 1 (by norm_num)).source := (mem_sig_source_iff y).2
        (by rw [hy]; exact nodeSa_pt2_ne_neg.symm)
      rw [hη1 y hy]
      exact nodeKS_formAt_anti 1 (by norm_num) hsrc _ v
    · have hsrc : y ∈ (holChart (-1) (by norm_num)).source := (nodeSa_mem_chi_source_iff y).2 hy
      rw [hη2 y hy]
      exact nodeKS_formAt_anti (-1) (by norm_num) hsrc _ v
  have hfirst : ∀ z, (nodeKS_formCoef η).1 z = G.1 z := by
    intro z
    change nodeKS_Dchi (nodeU_chart.symm z) (η (nodeU_chart.symm z) (nodeKS_Dchi' z 1)) = G.1 z
    rw [hη2 _ (nodeSa_chi_symm_ne z), nodeSa_chi_chi_symm]
    exact nodeKS_formAt_coef (-1) (by norm_num) z (G.1 z)
  have e : nodeKS_formCoef η = G := by
    refine Prod.ext (funext hfirst) (funext fun w => ?_)
    by_cases hw : w = 0
    · subst hw
      change nodeKS_Dsig (sig.symm 0) (η (sig.symm 0) (nodeKS_Dsig' 0 1)) = G.2 0
      rw [hη1 _ nodeSa_sig_symm_zero]
      exact nodeKS_formAt_coef 1 (by norm_num) 0 (G.2 0)
    · rw [nodeKS_formCoef_rel hanti hw, hfirst, hG.2.2 w hw]
  exact ⟨η, hanti, by rw [nodeKS_IsSmoothForm, e]; exact ⟨hG.1, hG.2.1⟩, e⟩

/-- **`Ω^{0,1}` read in the charts**: the coefficient map is a bijection from the smooth
anti-linear sections of `Hom_ℝ(TS², TS²)` onto `nodeKS_Om`. -/
theorem nodeKS_formCoef_bijOn :
    BijOn nodeKS_formCoef {η | nodeKS_IsAnti η ∧ nodeKS_IsSmoothForm η} nodeKS_Om := by
  refine ⟨fun η hη => nodeKS_formCoef_mem hη.1 hη.2,
    nodeKS_formCoef_injOn.mono fun η hη => hη.1, fun G hG => ?_⟩
  obtain ⟨η, h1, h2, h3⟩ := nodeKS_formCoef_surjective hG
  exact ⟨η, ⟨h1, h2⟩, h3⟩

/-- The coefficient map turns `j ∘ η` into multiplication by `i`. -/
lemma nodeKS_formCoef_j (η : S2 → E2 →L[ℝ] E2) :
    nodeKS_formCoef (fun y => (jStdMap y).comp (η y)) = Complex.I • nodeKS_formCoef η := by
  refine Prod.ext (funext fun z => ?_) (funext fun w => ?_)
  · change DsigS (-1) _ (nodeU_chart.symm z) (jStdMap (nodeU_chart.symm z)
      (η (nodeU_chart.symm z) (DtauS (-1) _ z 1))) =
        Complex.I * DsigS (-1) _ (nodeU_chart.symm z) (η (nodeU_chart.symm z) (DtauS (-1) _ z 1))
    exact DsigS_j (-1) (by norm_num) _ (holChart_symm_mem (-1) (by norm_num) z) _
  · change DsigS 1 _ (sig.symm w) (jStdMap (sig.symm w) (η (sig.symm w) (DtauS 1 _ w 1))) =
      Complex.I * DsigS 1 _ (sig.symm w) (η (sig.symm w) (DtauS 1 _ w 1))
    exact DsigS_j 1 (by norm_num) _ (holChart_symm_mem 1 (by norm_num) w) _

end GWMemoir
