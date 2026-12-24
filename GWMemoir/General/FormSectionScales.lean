import GWMemoir.General.LinearCROperator

/-!
# The sc-Banach spaces of sections and of `(0,1)`-forms along a smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.3: the two
sc-Banach spaces between which the linearized Cauchy–Riemann operator acts, for an arbitrary nodal
surface with weights `0 < δ₀ < δ₁ < … < 2π`.

* `IsCentre A δ`: a smooth map `u : S → Q` with `u(x) = u(y)` for the nodal pairs, a holomorphic
  atlas `A` along `u`, and weights as in the memoir.
* `IsCentre.sections`, `IsCentre.forms`: the sc-Banach spaces with the levels
  `H^{3+n,δ_n}_c(S, u^*TQ)` and `H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)`.
* `IsCentre.sec`, `IsCentre.form`: their points as sections and as forms;
  **`IsCentre.mem_sections_level`**, **`IsCentre.mem_forms_level`**: the levels are given by the
  classes `(3 + n, δ_n)` and `(2 + n, δ_n)`, which do not involve the atlas.
* **`IsCentre.exists_opSections`**, **`IsCentre.exists_opForms`**: sc-operators into these spaces
  from qualitative regularity.
* **`IsCentre.exists_formsIso`**: the space of the forms does not depend on the atlas.
* **`CROperator.op`**: operators of Cauchy–Riemann type as sc-operators.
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

/-- **The data of the linear theory**: a smooth map with equal values at the nodal pairs, an atlas
along it, and weights `0 < δ₀ < δ₁ < … < 2π`. -/
structure IsCentre (A : HolAtlas (E := E) X u) (δ : ℕ → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u
  matching : ∀ x y, s(x, y) ∈ X.nodes → u x = u y
  sep : A.IsSeparated
  pos : 0 < δ 0
  mono : StrictMono δ
  lt : ∀ n, δ n < 2 * π

namespace IsCentre

variable {A A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (h' : IsCentre A' δ)

include h in
lemma nonneg (n : ℕ) : 0 ≤ δ n := h.pos.le.trans (h.mono.monotone (Nat.zero_le n))

include h in
lemma regular : IsRegularMap (E := E) δ u :=
  IsRegularMap.of_contMDiff h.smooth h.matching h.nonneg h.lt

/-- **`H^{3+n,δ_n}_c(S, u^*TQ)`.** -/
def sections : ScBanach :=
  A.sectionSc δ h.pos.le h.mono (sectionsDense h.sep h.regular h.lt h.pos.le h.mono)

variable (JJ) in
/-- **`H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)`.** -/
def forms : ScBanach := A.formSc JJ δ h.pos.le h.mono h.smooth h.sep

/-! ## 1. Sections -/

/-- The section of a point of the space. -/
def sec : h.sections 0 →ₗ[ℝ] Section E X :=
  toSec (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous

lemma continuous_sec (y : X.S) : Continuous fun v => (h.sec v y : E) :=
  continuous_toSec (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous y

lemma isContSection_sec (v : h.sections 0) : IsContSection u (h.sec v) :=
  isContSection_toSec (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous v

lemma isMatching_sec (v : h.sections 0) : IsMatchingSection X (h.sec v) :=
  isMatchingSection_toSec (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono)
    h.smooth.continuous v

lemma isRep_sec (v : h.sections 0) :
    HolAtlas.IsRep (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) (h.sec v) v.1 :=
  isRep_toSec (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous v

lemma sec_injective : Injective h.sec := fun v w hvw => Subtype.ext (HolAtlas.IsRep.unique (h.isRep_sec v)
  (hvw ▸ h.isRep_sec w))

lemma exists_sec_eq {η : Section E X} (hm : IsMatchingSection X η)
    (hc : SecClass 3 (δ 0) u η) : ∃ v, h.sec v = η := by
  have hc' := hc.isContSection le_rfl h.smooth.continuous
  obtain ⟨v, hv⟩ := exists_rep_of_secClass (h0 := h.pos.le) (hmono := h.mono) (n := 0) h.sep
    (h.regular.cls 0) hc
  exact ⟨⟨v, (mem_sectionSpace h.smooth.continuous).2 ⟨η, hc', hm, hv⟩⟩,
    toSec_eq (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous hc' hv⟩

/-- **Level `n` of the space of the sections.** -/
theorem mem_sections_level {n : ℕ} {v : h.sections 0} :
    v ∈ range (h.sections.toBase n) ↔ SecClass (3 + n) (δ n) u (h.sec v) := by
  refine ((A.blocks δ h.pos.le h.mono).ofSubspace_mem_range_toBase_iff
    (sectionsDense h.sep h.regular h.lt h.pos.le h.mono)).trans ?_
  rw [← exists_level_iff (h0 := h.pos.le) (hmono := h.mono) h.sep (h.regular.cls n)]
  refine ⟨fun ⟨w, hw⟩ => ⟨w, h.isContSection_sec v, by rw [hw]; exact h.isRep_sec v⟩,
    fun ⟨w, _, hw⟩ => ⟨w, hw.unique (h.isRep_sec v)⟩⟩

lemma secClass_toBase {n : ℕ} (v : h.sections n) :
    SecClass (3 + n) (δ n) u (h.sec (h.sections.toBase n v)) := h.mem_sections_level.1 ⟨v, rfl⟩

lemma secClass_sec (v : h.sections 0) : SecClass 3 (δ 0) u (h.sec v) := h.secClass_toBase (n := 0) v

/-- **Sc-operators into the space of the sections.** -/
theorem exists_opSections {G : ScBanach} (Φ : G 0 →ₗ[ℝ] Section E X)
    (hc : ∀ y, Continuous fun v => (Φ v y : E)) (hm : ∀ v, IsMatchingSection X (Φ v))
    (hcl : ∀ n v, SecClass (3 + n) (δ n) u (Φ (G.toBase n v))) :
    ∃ T : ScOperator G h.sections, ∀ v, h.sec (T 0 v) = Φ v := by
  obtain ⟨T, hT⟩ := exists_clm (h0 := h.pos.le) (hmono := h.mono) (n := 0) h.sep
    (h.regular.cls 0) Φ hc (fun v => hcl 0 v)
  have hT' : ∀ v, HolAtlas.IsRep (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) (Φ v) (T v) := hT
  have hs : ∀ v, IsContSection u (Φ v) := fun v =>
    (hcl 0 v).isContSection le_rfl h.smooth.continuous
  let T₀ : G 0 →L[ℝ] h.sections 0 := T.codRestrict _ fun v =>
    (mem_sectionSpace h.smooth.continuous).2 ⟨Φ v, hs v, hm v, hT' v⟩
  have h1 : ∀ v, h.sec (T₀ v) = Φ v := fun v =>
    toSec_eq (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous (hs v) (hT' v)
  have h2 : IsScOperator T₀ := isScOperator_of_mapsTo fun n v => by
    rw [h.mem_sections_level, h1]; exact hcl n v
  exact ⟨h2.toScOperator, fun v => by rw [h2.toScOperator_zero, h1]⟩

/-! ## 2. Forms -/

variable (JJ) in
/-- The form of a point of the space. -/
def form : h.forms JJ 0 →ₗ[ℝ] Form E X :=
  toForm (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep

lemma continuous_form (y : X.S) : Continuous fun v => h.form JJ v y :=
  continuous_toForm (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep y

lemma isForm_form (v : h.forms JJ 0) : IsForm JJ (h.form JJ v) :=
  isForm_toForm (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep v

lemma isFormRep_form (v : h.forms JJ 0) :
    HolAtlas.IsFormRep (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) (n := 0)
      (h.form JJ v) v.1 :=
  isFormRep_toForm (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep v

lemma form_injective : Injective (h.form JJ) := fun v w hvw =>
  Subtype.ext (HolAtlas.IsFormRep.unique (h.isFormRep_form v) (hvw ▸ h.isFormRep_form w))

lemma exists_form_eq {ξ : Form E X} (hξ : IsForm JJ ξ) (hc : FormClass u 2 (δ 0) ξ) :
    ∃ v, h.form JJ v = ξ := by
  obtain ⟨v, hv⟩ := exists_formRep (h0 := h.pos.le) (hmono := h.mono) (n := 0) h.smooth h.sep
    hξ.anti hc
  exact ⟨⟨v, ⟨ξ, hξ, hv⟩⟩,
    toForm_eq (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep hξ hv⟩

/-- **Level `n` of the space of the forms.** -/
theorem mem_forms_level {n : ℕ} {v : h.forms JJ 0} :
    v ∈ range ((h.forms JJ).toBase n) ↔ FormClass u (2 + n) (δ n) (h.form JJ v) := by
  refine ((A.formBlocks δ h.pos.le h.mono).ofSubspace_mem_range_toBase_iff
    (formsDense h.smooth h.sep JJ)).trans ?_
  rw [← mem_form_level_iff (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep (h.isForm_form v)]
  refine ⟨fun ⟨w, hw⟩ => ⟨w, isFormRep_toBase.1 (by rw [hw]; exact h.isFormRep_form v)⟩,
    fun ⟨w, hw⟩ => ⟨w, (isFormRep_toBase.2 hw).unique (h.isFormRep_form v)⟩⟩

lemma formClass_toBase {n : ℕ} (v : h.forms JJ n) :
    FormClass u (2 + n) (δ n) (h.form JJ ((h.forms JJ).toBase n v)) :=
  h.mem_forms_level.1 ⟨v, rfl⟩

lemma formClass_form (v : h.forms JJ 0) : FormClass u 2 (δ 0) (h.form JJ v) :=
  h.formClass_toBase (n := 0) v

/-- **Sc-operators into the space of the forms.** -/
theorem exists_opForms {G : ScBanach} (Φ : G 0 →ₗ[ℝ] Form E X)
    (hc : ∀ y, Continuous fun v => Φ v y) (hf : ∀ v, IsForm JJ (Φ v))
    (hcl : ∀ n v, FormClass u (2 + n) (δ n) (Φ (G.toBase n v))) :
    ∃ T : ScOperator G (h.forms JJ), ∀ v, h.form JJ (T 0 v) = Φ v := by
  obtain ⟨T, hT⟩ := exists_clm_form (JJ := JJ) (h0 := h.pos.le) (hmono := h.mono) (n := 0) h.smooth
    h.sep Φ hc hf (fun v => hcl 0 v)
  let T₀ : G 0 →L[ℝ] h.forms JJ 0 := T.codRestrict _ fun v => ⟨Φ v, hf v, hT v⟩
  have h1 : ∀ v, h.form JJ (T₀ v) = Φ v := fun v =>
    toForm_eq (JJ := JJ) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep (hf v) (hT v)
  have h2 : IsScOperator T₀ := isScOperator_of_mapsTo fun n v => by
    rw [h.mem_forms_level, h1]; exact hcl n v
  exact ⟨h2.toScOperator, fun v => by rw [h2.toScOperator_zero, h1]⟩

variable (JJ) in
/-- **The space of the forms does not depend on the atlas.** -/
theorem exists_formsIso : ∃ (T : ScOperator (h.forms JJ) (h'.forms JJ))
    (T' : ScOperator (h'.forms JJ) (h.forms JJ)), (∀ v, h'.form JJ (T 0 v) = h.form JJ v) ∧
      (∀ v, h.form JJ (T' 0 v) = h'.form JJ v) ∧ (∀ v, T' 0 (T 0 v) = v) ∧
        ∀ v, T 0 (T' 0 v) = v := by
  obtain ⟨T, hT⟩ := h'.exists_opForms (h.form JJ) h.continuous_form h.isForm_form
    fun n v => h.formClass_toBase v
  obtain ⟨T', hT'⟩ := h.exists_opForms (h'.form JJ) h'.continuous_form h'.isForm_form
    fun n v => h'.formClass_toBase v
  exact ⟨T, T', hT, hT', fun v => h.form_injective (by rw [hT', hT]),
    fun v => h'.form_injective (by rw [hT, hT'])⟩

end IsCentre

/-! ## 3. Operators of Cauchy–Riemann type -/

namespace CROperator

variable (D : CROperator JJ) {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

/-- `D` on the points of the space, as a linear map. -/
def onSections : h.sections 0 →ₗ[ℝ] Form E X where
  toFun v := D.toFun (h.sec v)
  map_add' v w := by
    rw [_root_.map_add, D.map_add h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec v)
      (h.secClass_sec w)]
  map_smul' c v := by
    rw [_root_.map_smul, D.map_smul h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec v)]; rfl

/-- The derivatives of the reading at a point depend continuously on the section. -/
lemma continuous_read (a : Patch E u) {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    (Continuous fun v => a.dS (secRead u a.ψ (h.sec v)) y) ∧
      Continuous fun v => a.dT (secRead u a.ψ (h.sec v)) y := by
  -- a cut-off supported off the nodal points
  set U : Set X.S := a.κ.source ∩ (nodalPts X)ᶜ
  have hU : IsOpen U := a.κ.open_source.inter (finite_nodalPts X).isClosed.isOpen_compl
  obtain ⟨χ, hχ, hχ1, hχs⟩ := exists_cut (X := X) isClosed_singleton hU
    (singleton_subset_iff.2 ⟨hy, hyn⟩)
  have hχs' : tsupport χ ⊆ a.κ.source := hχs.trans inter_subset_left
  have hcont : ∀ z, Continuous fun v => secRead u a.ψ (h.sec v) z := fun z =>
    (rd a.ψ (u z)).continuous.comp (h.continuous_sec z)
  have hcl : ∀ v, ∀ z ∈ a.κ.source,
      a.PtAt 3 (δ 0) (fun w => χ w • secRead u a.ψ (h.sec v) w) z := fun v z hz => by
    by_cases hzn : z ∈ nodalPts X
    · refine (Patch.PtAt.zero (h.nonneg 0)).congr hz ?_
      have h1 : z ∉ tsupport χ := fun h1 => (hχs h1).2 hzn
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h1] with w hw _
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    · obtain ⟨c, -, hc⟩ := Patch.exists_ptAt_sub (a := a) le_rfl
        (MapClass.of_contMDiff h.smooth le_rfl (h.nonneg 0) (h.lt 0)) (h.secClass_sec v)
      have h1 : a.PtAt 3 (δ 0) (fun _ => c) z := Patch.PtAt.of_smooth hz
        (Eventually.of_forall fun _ => contMDiffAt_const) (fun h => absurd h hzn) (h.nonneg 0)
        (h.lt 0)
      have h2 := ((hc z hz).add h1).cut hχ hz
      simpa only [sub_add_cancel] using h2
  let s : h.sections 0 →ₗ[ℝ] (ℝ × ℝ → E) :=
    { toFun := fun v => a.pull fun w => χ w • secRead u a.ψ (h.sec v) w
      map_add' := fun v w => funext fun p => by
        simp only [Patch.pull, Pi.add_apply]
        split_ifs
        · rw [_root_.map_add, secRead_add, smul_add]
        · rw [add_zero]
      map_smul' := fun c v => funext fun p => by
        simp only [Patch.pull, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rw [_root_.map_smul, secRead_smul, smul_comm]
        · rw [smul_zero] }
  have hs : ∀ p, Continuous fun v => s v p := fun p => by
    by_cases hp : p ∈ a.dom
    · have e : ∀ v, s v p = χ (a.pt p) • secRead u a.ψ (h.sec v) (a.pt p) := fun v =>
        Patch.pull_of_mem (f := fun w => χ w • secRead u a.ψ (h.sec v) w) hp
      simp only [e]; exact (hcont _).const_smul _
    · have e : ∀ v, s v p = 0 := fun v =>
        Patch.pull_of_notMem (f := fun w => χ w • secRead u a.ψ (h.sec v) w) hp
      simp only [e]; exact continuous_const
  have hcyl : ∀ v, CylClass 3 (δ 0) (s v) := fun v => Patch.cylClass_pull Patch.isCompact_tsupport'
    hχs' Patch.smul_zero_off (hcl v) (h.nonneg 0)
  have key := continuous_fderiv_family (k := 2) le_rfl (h.nonneg 0) s hs hcyl (a.coord y)
  have hfd := fun v => Patch.fderiv_pull (a := a) (Patch.isCompact_tsupport' (χ := χ)) hχs'
    (Patch.smul_zero_off (f := secRead u a.ψ (h.sec v)))
    (fun z hz hzn => Patch.diffAt_of_ptAt le_rfl (hcl v) hz hzn) (a.coord y)
  have hev : ∀ v, (fun w => χ w • secRead u a.ψ (h.sec v) w) =ᶠ[𝓝 y] secRead u a.ψ (h.sec v) :=
    fun v => by filter_upwards [hχ1 y rfl] with w hw; rw [hw, one_smul]
  have hm := Patch.coord_mem hy hyn
  refine ⟨key.1.congr fun v => ?_, key.2.congr fun v => ?_⟩
  · refine (hfd v).1.trans ?_
    rw [Patch.pull_of_mem hm, Patch.pt_coord hy hyn, Patch.dS_congr hy (hev v)]
  · refine (hfd v).2.trans ?_
    rw [Patch.pull_of_mem hm, Patch.pt_coord hy hyn, Patch.dT_congr hy (hev v)]

/-- The values of `D η` depend continuously on `η`. -/
theorem continuous_onSections (y : X.S) : Continuous fun v => D.onSections h v y := by
  by_cases hyn : y ∈ nodalPts X
  · have e : ∀ v, D.onSections h v y = 0 := fun v => D.node _ y hyn
    simp only [e]; exact continuous_const
  obtain ⟨a, hy, -⟩ := exists_patch (E := E) h.smooth.continuous y univ_mem
  obtain ⟨N, -, -, hD⟩ := D.formFun_eq h.smooth.continuous a
  obtain ⟨h1, h2⟩ := continuous_read h a hy hyn
  have hcont : Continuous fun v => secRead u a.ψ (h.sec v) y :=
    (rd a.ψ (u y)).continuous.comp (h.continuous_sec y)
  have h3 : Continuous fun v => a.formFun (D.toFun (h.sec v)) y := by
    have e : ∀ v, a.formFun (D.toFun (h.sec v)) y = _ := fun v => hD (h.sec v) y hy hyn
      (diffAt_secRead h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec v) hy hyn)
    simp only [e]
    exact ((h1.add ((JJ.mat a.ψ y).continuous.comp h2)).const_smul (1 / 2 : ℝ)).add
      ((N y).continuous.comp hcont)
  have e : ∀ v, D.onSections h v y = reconL a.κ y (-2 * π * a.κ y) (JJ.J y)
      (rdInv a.ψ (u y) (a.formFun (D.toFun (h.sec v)) y)) := fun v => by
    rw [Patch.formFun, rdInv_rd a.mem (a.image y hy)]
    exact (recon_eq a.hol hy (Patch.factor_ne hy hyn) (D.anti _ y hyn)).symm
  simp only [e]
  exact (reconL _ _ _ _).continuous.comp ((rdInv a.ψ (u y)).continuous.comp h3)

theorem exists_op : ∃ T : ScOperator h.sections (h.forms JJ),
    ∀ v, h.form JJ (T 0 v) = D.toFun (h.sec v) :=
  h.exists_opForms (D.onSections h) (D.continuous_onSections h)
    (fun v => D.isForm h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec v))
    fun n v => D.formClass h.smooth (by omega) (h.nonneg n) (h.lt n)
      (by have := h.secClass_toBase v; rwa [show 3 + n = 2 + n + 1 by omega] at this)

/-- **The sc-operator `D : H^{3+n,δ_n}_c(S, u^*TQ) → H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)`.** -/
def op : ScOperator h.sections (h.forms JJ) := (D.exists_op h).choose

theorem op_spec (v : h.sections 0) : h.form JJ (D.op h 0 v) = D.toFun (h.sec v) :=
  (D.exists_op h).choose_spec v

end CROperator

end GWMemoir.General
