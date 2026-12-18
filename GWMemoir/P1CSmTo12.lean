import GWMemoir.P1CSmTo11

/-!
# The corner charts and the smooth chart: the inputs of the section part as sc-smooth maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

On the overlap the section part of `τ_C` at `x = ((a₁, a₂), x')` is a pointwise function
(`p1csXg`, `GWMemoir.P1CSmTo3`) of `a₁`, of the point `Θ_C(a₂)(y)` of the glued sphere, of the
triple `p` of values at the marked points, of the point of `S²` and of three sections of trivial
bundles on `S²` (`y' = S_{a₁}(Θ_C y)`):

  `A_x(y) = φ(y') ψ(y') ι η_A(y')`,   `Z₁(y) = nodeSec_G a₁ ζ₁' y'`,
  `Z₂(y) = nodeSec_G a₂ ζ₂' (Θ_C y)`,

`φ = 1 - cut(9/10, 19/20)`, `ψ = 1 - cut(4/5, 9/10)`, `ζ₁'`, `ζ₂'` the sections of
`GWMemoir.P1CSmTo8`, `GWMemoir.P1CSmTo10`.  With these inputs the blended point is the one of
`GWMemoir.P1CSmTo3` (**`p1csKz_eq`**, by `p1csKE_congr₁`, `p1csKE_congr₂`), so it has norm `1`
(**`norm_p1csKz`**).

* `p1csEnc`: a linear identification of `(ℂ × ℂ) × (ℝ²)³` with `ℝ¹⁰`; `p1csLam`:
  `x ↦ (a₁, a₂, η_x(y_l))` in `ℝ¹⁰` (`y_l` the marked points of `chain3`), a continuous linear
  map;
* **`p1cs_exists_inputs`**: near every `(a₁⁰, a₂⁰)` with `0 < |a₁⁰|, |a₂⁰| < 1/2`, an sc-smooth map
  `X` on `{(a₁, a₂) ∈ B} ⊕ E_c` with `X(x) = (λ(x), v₁, v₂, v₃)`, `v₁` representing `A_x`, `v₂`
  representing `ι Z₁`, `v₃` representing `ι Z₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The finite-dimensional parameters -/

section Lam

lemma p1cs_finrank10 :
    Module.finrank ℝ ((ℂ × ℂ) × (Fin 3 → E2)) = Module.finrank ℝ (Fin 10 → ℝ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Complex.finrank_real_complex, Module.finrank_fin_fun]
  simp [finrank_euclideanSpace]

/-- **A linear identification of `(ℂ × ℂ) × (ℝ²)³` with `ℝ¹⁰`.** -/
def p1csEnc : ((ℂ × ℂ) × (Fin 3 → E2)) ≃L[ℝ] (Fin 10 → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ p1cs_finrank10).toContinuousLinearEquiv

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3))

/-- **The parameters `(a₁, a₂, η_x(y_l))` of `x = ((a₁, a₂), x')` in `ℝ¹⁰`.** -/
def p1csLam : (parDom (ℂ × ℂ) (ntEuSc C)) 0 →L[ℝ] (Fin 10 → ℝ) :=
  (p1csEnc : ((ℂ × ℂ) × (Fin 3 → E2)) →L[ℝ] (Fin 10 → ℝ)).comp
    ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) ((ntEuSc C) 0)).prod (p1cevLin C τ))

lemma p1csEnc_symm_lam (x : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :
    p1csEnc.symm (p1csLam C τ x) = (x.1, p1cevLin C τ x) :=
  p1csEnc.symm_apply_apply _

end Lam

/-! ## 2. The blended point at the inputs -/

section KE

/-- The `A`-input: `y ↦ φ(y) ψ(y) ι η_A(y)`. -/
def p1csAf (η : Section E2 chain3.X) (y : S2) : E3 := p1nsPhi y • p1csZ0 η (Sum.inl y)

lemma p1csAf_far (η : Section E2 chain3.X) {y : S2} (hy : p1nsHt y ≤ 4 / 5) :
    p1csAf η y = incD y (η (NTSph.comp chain3.k 0 y)) := by
  change p1nsPhi y • p1nsPsi y • incD y (η (NTSph.comp chain3.k 0 y)) = _
  rw [p1nsPhi_eq_one (by linarith), p1nsPsi_eq_one hy, one_smul, one_smul]

/-- `y ↦ ι η_A(y)` is continuous for a continuous section `η` along `u_c`. -/
theorem p1cs_continuous_incD {η : Section E2 chain3.X} (hc : IsContSection ntCentre3.fold η) :
    Continuous fun y : S2 => incD y (η (NTSph.comp chain3.k 0 y)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : ContinuousAt (fun y : S2 =>
      tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (NTSph.comp chain3.k 0 y))) y₀ := by
    have h := (hc (NTSph.comp chain3.k 0 y₀)).comp (f := NTSph.comp chain3.k 0)
      (NTSph.isOpenEmbedding_comp chain3.k 0).continuous.continuousAt
    simp only [Function.comp_def, p1cs_fold_A] at h
    exact h
  have h2 : ContinuousAt (fun y : S2 => extChartAt 𝓘(ℝ, E2) y₀ y) y₀ := continuousAt_extChartAt y₀
  have h3 : ContinuousAt (fun y : S2 => fderiv ℝ (s2Inc y₀) (extChartAt 𝓘(ℝ, E2) y₀ y)
      (tangentCoordChange 𝓘(ℝ, E2) y y₀ y (η (NTSph.comp chain3.k 0 y)))) y₀ :=
    (((contDiff_s2Inc y₀).continuous_fderiv (by simp)).continuousAt.comp h2).clm_apply h1
  refine h3.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  exact (p1ns_incD_chart y₀ y hy _).symm

lemma p1csAf_continuous {η : Section E2 chain3.X} (hc : IsContSection ntCentre3.fold η) :
    Continuous (p1csAf η) := by
  have hφ : Continuous fun y : S2 => p1nsPhi y := p1nsPhi.contMDiff.continuous
  have hψ : Continuous p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous
  exact hφ.smul (hψ.smul (p1cs_continuous_incD hc))

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The blended point at the inputs with `ζ₁'`, `ζ₂'` is the one with `ζ₁`, `ζ₂`**, for
`0 < |a₁|, |a₂| < 1/2`. -/
theorem p1csKz_eq {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (η : Section E2 chain3.X) (y : S2) (A : E3) :
    p1csKE β a₁ y A (nodeSec_G β a₁ (p1csZ1 η) (p1tsS a₁ y))
        (nodeSec_G β a₂ (p1csZ2 η) y) =
      p1csKE β a₁ y A (nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y))
        (nodeSec_G β a₂ (p1cgZeta2 η) y) := by
  rw [← p1cgSc_eq_S ha₁ y]
  rw [p1csKE_congr₂ (ζ := p1csZ2 η) (ζ' := p1cgZeta2 η)
    (fun z hz => p1csZ2_agree_inl η (by linarith)) (fun z => p1csZ2_agree_inr η z)]
  exact (p1csKE_congr₁ ha₁ (ζ := p1cgZeta1 η) (ζ' := p1csZ1 η)
    (fun z hz => (p1csZ1_agree_inl η (by linarith)).symm)
    (fun z hz => (p1csZ1_agree_inr η hz.le).symm) _ _ _).symm

include hβ in
/-- **The blended point at the inputs has norm `1`.** -/
theorem norm_p1csKz {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (η : Section E2 chain3.X)
    (y : S2) :
    ‖p1csKE β a₁ y (p1csAf η (p1tsS a₁ y)) (nodeSec_G β a₁ (p1csZ1 η) (p1tsS a₁ y))
        (nodeSec_G β a₂ (p1csZ2 η) y)‖ = 1 := by
  rw [p1csKz_eq hβ ha₁ η y, ← p1cgSc_eq_S ha₁ y]
  exact norm_p1csKE hβ ha₁ ha₂ η y (p1csAf_far η)

end KE

/-! ## 3. The inputs as one sc-smooth map -/

section Inputs

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3))

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- The section `η_x` of a point `x = ((a₁, a₂), x')`. -/
abbrev p1csEta (x : DC 0) : Section E2 chain3.X := ntocEta C x.2

/-- The section `A_x(y) = φ ψ ι η_A (S_{a₁}(Θ_C(a₂) y))`. -/
def p1csAz (x : DC 0) (y : S2) : E3 :=
  p1csAf (p1csEta C x) (p1tsS x.1.1 (p1csTh τ x.1.2 y))

/-- The section `Z₁(y) = nodeSec_G a₁ ζ₁' (S_{a₁}(Θ_C(a₂) y))`. -/
def p1csZ1z (x : DC 0) (y : S2) : E2 :=
  nodeSec_G stdCutoff x.1.1 (p1csZ1 (p1csEta C x)) (p1tsS x.1.1 (p1csTh τ x.1.2 y))

/-- The section `Z₂(y) = nodeSec_G a₂ ζ₂' (Θ_C(a₂) y)`. -/
def p1csZ2z (x : DC 0) (y : S2) : E2 :=
  nodeSec_G stdCutoff x.1.2 (p1csZ2 (p1csEta C x)) (p1csTh τ x.1.2 y)

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The inputs of the section part as one sc-smooth map**: near every `(a₁⁰, a₂⁰)` with
`0 < |a₁⁰|, |a₂⁰| < 1/2`, an open `B ∋ (a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ` and an sc-smooth `X` on
`{(a₁, a₂) ∈ B} ⊕ E_c` with `X(x) = (λ(x), v₁, v₂, v₃)`, `v₁ ~ A_x`, `v₂ ~ ι Z₁`, `v₃ ~ ι Z₂`. -/
theorem p1cs_exists_inputs {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ X : DC 0 → (p1nsX 10 As δs h0s hmonos) 0,
        IsScSmooth (famDom (ntEuSc C) B) X ∧
        ∀ x ∈ famDom (ntEuSc C) B,
          ((X x).1 : Fin 10 → ℝ) = p1csLam C τ x ∧
          IsRep (A := p1nsCst E3 As) (p1csAz C τ x) (X x).2.1 ∧
          IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ1z C τ x y)) (X x).2.2.1 ∧
          IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ2z C τ x y)) (X x).2.2.2 := by
  obtain ⟨B₁, hB₁o, h₁, hB₁Λ, Ac, hAc, hAcr⟩ := p1cs_exists_AFam δs h0s hmonos (p1nsCst E3 As)
    C τ p1nsPhi p1nsPhi_near ha₁ ha₂
  obtain ⟨B₂, hB₂o, h₂, -, Z₁, hZ₁, hZ₁r⟩ := p1cs_exists_Z1Fam (p1nsCst E2 As) δs h0s hmonos
    C τ ha₁ ha₂
  obtain ⟨B₃, hB₃o, h₃, -, Z₂, hZ₂, hZ₂r⟩ := p1cs_exists_Z2Fam (p1nsCst E2 As) δs h0s hmonos
    C τ ha₁ ha₂
  set B := B₁ ∩ (B₂ ∩ B₃) with hBdef
  have hBo : IsOpen B := hB₁o.inter (hB₂o.inter hB₃o)
  set iT := (nt_isScSubspace_Eu C).inclOp
  set F₁ : ℂ × ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun w => (ScOperator.id _).comp ((Ac w).comp iT) with hF₁def
  set F₂ : ℂ × ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun w => (p1nsJ δs h0s hmonos).comp ((Z₁ w).comp iT) with hF₂def
  set F₃ : ℂ × ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    fun w => (p1nsJ δs h0s hmonos).comp ((Z₂ w).comp iT) with hF₃def
  have hf₁ : ∀ n, IsScFam n (ℂ × ℂ) (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) B F₁ :=
    fun n => ((hAc n).mono inter_subset_left).sandwich (ScOperator.id _) iT
  have hf₂ : ∀ n, IsScFam n (ℂ × ℂ) (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) B F₂ :=
    fun n => ((hZ₁ n).mono (inter_subset_right.trans inter_subset_left)).sandwich
      (p1nsJ δs h0s hmonos) iT
  have hf₃ : ∀ n, IsScFam n (ℂ × ℂ) (ntEuSc C) (blocks (p1nsCst E3 As) δs h0s hmonos) B F₃ :=
    fun n => ((hZ₂ n).mono (inter_subset_right.trans inter_subset_right)).sandwich
      (p1nsJ δs h0s hmonos) iT
  have hD := isScDomain_famDom (X := ntEuSc C) hBo
  have hs1 : IsScSmooth (famDom (ntEuSc C) B) (famMap F₁) := fun n => (hf₁ n).isSck hBo
  have hs2 : IsScSmooth (famDom (ntEuSc C) B) (famMap F₂) := fun n => (hf₂ n).isSck hBo
  have hs3 : IsScSmooth (famDom (ntEuSc C) B) (famMap F₃) := fun n => (hf₃ n).isSck hBo
  have hsl : IsScSmooth (E := DC) (F := ScBanach.const (Fin 10 → ℝ)) (famDom (ntEuSc C) B)
      (p1csLam C τ) :=
    (p1cev_clm_isScSmooth (p1csLam C τ)).of_subset hD (subset_univ _)
  refine ⟨B, hBo, ⟨h₁, h₂, h₃⟩, fun w hw => hB₁Λ hw.1,
    scPair (p1csLam C τ) (scPair (famMap F₁) (scPair (famMap F₂) (famMap F₃))),
    hsl.scPair hD (hs1.scPair hD (hs2.scPair hD hs3)), fun x hx => ⟨rfl, ?_, ?_, ?_⟩⟩
  · have hsp := ntocEta_spec C x.2
    have h : IsRep (A := p1nsCst E3 As) (p1csAz C τ x) (Ac x.1 0 (iT 0 x.2)) :=
      hAcr x.1 hx.1 (iT 0 x.2) (p1csEta C x) hsp.2.2.1
    exact h
  · have hsp := ntocEta_spec C x.2
    have h := p1nsJ_isRep (hZ₁r x.1 hx.2.1 (iT 0 x.2) (p1csEta C x) hsp.2.2.1 hsp.1 hsp.2.1)
    exact h
  · have hsp := ntocEta_spec C x.2
    have h := p1nsJ_isRep (hZ₂r x.1 hx.2.2 (iT 0 x.2) (p1csEta C x) hsp.2.2.1 hsp.1 hsp.2.1)
    exact h

end Inputs

end GWMemoir
