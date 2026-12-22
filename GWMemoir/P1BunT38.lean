import GWMemoir.P1BunT37

/-!
# The coefficients of the fibre map for a general normalization

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4 (pp. 101–121): the fibre map `NA` of `GWMemoir.P1BunT37`, written with
coefficients which depend on the parameters `λ`, on the point `y` and on the value `c` of the
section `ξ` of the smooth chart, as in `GWMemoir.P1BunT30`, `GWMemoir.P1BunT31` for `Θ = Θ_a`.

* `P1BvtPar`: parameters `λ ↦ (a(λ), Θ_λ, N_λ)`; `P1BvtPar.SmAt`: they are smooth at `λ`;
* `p1bvtG1`, `p1bvtG2`, `p1bvtH1`, `p1bvtH2`: the four coefficient matrices, smooth where
  `P1BvtGood` holds; `p1bvtL1`, `p1bvtL2`, `p1bvtK1`, `p1bvtK2`: the same along `S²`;
* **`p1bvt_exists_coefs`**: four coefficients in the sense of `P1Bu1Coef` with these readings;
* **`p1bvtNA_eq`**: `NA F = L₁ · ι Θ^*((1 - χ) F₁) + L₂ · Hat(Q F)`;
* **`p1bvtNB_eq`**: `NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ⁻¹)^*(K₁ ϖ), 0)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The parameters and the maps `z`, `e`, `w` -/

/-- **Parameters** `λ ↦ (a(λ), Θ_λ, N_λ)`. -/
structure P1BvtPar (d : ℕ) where
  a : (Fin d → ℝ) → ℂ
  Θ : (Fin d → ℝ) → S2D
  N : (Fin d → ℝ) → HolAutS2

/-- The parameters are smooth at `λ`, with `0 < |a(λ)| < 1/2`. -/
structure P1BvtPar.SmAt {d : ℕ} (π : P1BvtPar d) (l : Fin d → ℝ) : Prop where
  ha : π.a l ∈ t4kΛ
  sΘ : ∀ y : S2, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (Fin d → ℝ) × S2 => π.Θ q.1 q.2) (l, y)
  sφ : ∀ w : S2, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, w)
  sψ : ∀ w : S2, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (l, w)

section Maps

variable {d : ℕ} (π : P1BvtPar d) (zi : S2) (ε : ℝ)

/-- `z = Θ_λ(y)`, `y = φ_i⁻¹(x)`. -/
def p1bvtZ (q : P1BvArg d) : S2 :=
  π.Θ q.2.1 ((extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1))

/-- `w = N_λ⁻¹(e)`. -/
def p1bvtW (q : P1BvArg d) : S2 := (π.N q.2.1).ψ (p1bvE zi ε q)

/-- **The domain of the coefficients.** -/
structure P1BvtGood (q : P1BvArg d) : Prop where
  par : π.SmAt q.2.1
  xc : p1bvXc zi ε q ∈ s2Good jStd zi
  src : p1bvtW π zi ε q ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen (p1bvtZ π zi ε q))).source
  top : p1bvtW π zi ε q ∈ (φp).source ∨ p1nsHt (p1bvtZ π zi ε q) < 21 / 25

variable {π zi ε} {q : P1BvArg d}

lemma p1bvtZ_smooth (h : π.SmAt q.2.1) : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
    (p1bvtZ π zi ε) q := by
  have h2 : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _)
      ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) q (h.sΘ _)
    (p1bvLam_smooth.contMDiffAt.prodMk h2)

lemma p1bvtW_smooth (h : π.SmAt q.2.1) : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
    (p1bvtW π zi ε) q :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) q (h.sψ _)
    (p1bvLam_smooth.contMDiffAt.prodMk p1bvE_smooth)

/-- **`P1BvtGood` is an open condition.** -/
theorem p1bvt_good_nhds (hsm : ∀ᶠ l in 𝓝 q.2.1, π.SmAt l) (h : P1BvtGood π zi ε q) :
    ∀ᶠ q' in 𝓝 q, P1BvtGood π zi ε q' := by
  have hz := (p1bvtZ_smooth (zi := zi) (ε := ε) h.par).continuousAt
  have hw := (p1bvtW_smooth (zi := zi) (ε := ε) h.par).continuousAt
  have h1 : ∀ᶠ q' : P1BvArg d in 𝓝 q, π.SmAt q'.2.1 :=
    (p1bvLam_smooth (q := q)).continuousAt.eventually hsm
  have h2 : ∀ᶠ q' in 𝓝 q, p1bvXc zi ε q' ∈ s2Good jStd zi :=
    contDiff_p1bvXc.continuous.continuousAt.eventually (isOpen_s2Good.mem_nhds h.xc)
  have hcz : ContinuousAt (fun q' => p1lCen (p1bvtZ π zi ε q' : E3)) q :=
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen _).continuousAt
      (continuous_subtype_val.continuousAt.comp hz)
  have h3 : ∀ᶠ q' in 𝓝 q, 1 + inner ℝ (p1lCen (p1bvtZ π zi ε q' : E3))
      (p1bvtW π zi ε q' : E3) ≠ 0 :=
    (continuousAt_const.add (hcz.inner (continuous_subtype_val.continuousAt.comp hw))).eventually_ne
      (p1bv_source_iff.1 h.src)
  have h4 : ∀ᶠ q' in 𝓝 q, p1bvtW π zi ε q' ∈ (φp).source ∨
      p1nsHt (p1bvtZ π zi ε q') < 21 / 25 := by
    rcases h.top with ht | ht
    · exact (hw.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds
        ht)).mono fun _ => Or.inl
    · exact ((contMDiff_p1nsHt.continuous.continuousAt.comp hz).eventually_lt_const ht).mono
        fun _ => Or.inr
  filter_upwards [h1, h2, h3, h4] with q' a1 a2 a3 a4
  exact ⟨a1, a2, p1bv_source_iff.2 a3, a4⟩

/-! ## 2. The four coefficient matrices -/

variable (π zi ε)

/-- **`Γ⁻¹ ∘ dN(w)`**, on `ℝ³`, read at the end in the chart at `z_i`. -/
def p1bvtMP (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  (p1btaGm jStd zi (p1bvXc zi ε q)).comp
    (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (q.2.1, (p1bvtW π zi ε q : E3)))

/-- **`dN⁻¹(e) ∘ Γ`**, with values in `ℝ³`, read at the beginning in the chart at `z_i`. -/
def p1bvtPi (q : P1BvArg d) : E2 →L[ℝ] E3 :=
  (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (q.2.1, (p1bvE zi ε q : E3))).comp
    ((fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε q))).comp (s2Gam jStd zi (p1bvXc zi ε q)))

/-- `(1 + χ(z)) Γ⁻¹ dN M`. -/
def p1bvtG1 (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  (1 + p1bu1Chi (p1bvtZ π zi ε q)) • (p1bvtMP π zi ε q).comp
    (p1bvMm (p1lCen (p1bvtZ π zi ε q)) (p1bvtZ π zi ε q) (p1bvtW π zi ε q))

/-- `χ(z) Γ⁻¹ dN K`. -/
def p1bvtG2 (q : P1BvArg d) : E2 →L[ℝ] E2 :=
  p1bu1Chi (p1bvtZ π zi ε q) • (p1bvtMP π zi ε q).comp
    (fderiv ℝ (s2Inc (pt 2)) (p1bt9fR (pt 2) (p1bvtW π zi ε q)))

/-- `(1 - χ(z)²) M⁻¹ dN⁻¹ Γ`. -/
def p1bvtH1 (q : P1BvArg d) : E2 →L[ℝ] E3 :=
  (1 - p1bu1Chi (p1bvtZ π zi ε q) ^ 2) •
    (p1bvMm (p1lCen (p1bvtZ π zi ε q)) (p1bvtW π zi ε q) (p1bvtZ π zi ε q)).comp (p1bvtPi π zi ε q)

/-- `(1 - (1 - χ(z)²)²) K⁻¹ dN⁻¹ Γ`. -/
def p1bvtH2 (q : P1BvArg d) : E2 →L[ℝ] E2 :=
  (1 - (1 - p1bu1Chi (p1bvtZ π zi ε q) ^ 2) ^ 2) •
    (fderiv ℝ (p1bt9fR (pt 2)) (p1bvtW π zi ε q : E3)).comp (p1bvtPi π zi ε q)

variable {π zi ε}

lemma p1bvtChi_smooth (h : π.SmAt q.2.1) :
    ContDiffAt ℝ ∞ (fun q => p1bu1Chi (p1bvtZ π zi ε q)) q :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2))
    (g := p1nsCut (21 / 25) (43 / 50)) (f := p1bvtZ π zi ε) q
    (contMDiff_p1nsCut (21 / 25) (43 / 50) _) (p1bvtZ_smooth h))

/-- Below the height `21/25` the cut-off is locally zero. -/
lemma p1bvtChi_zero (h : π.SmAt q.2.1) (ht : p1nsHt (p1bvtZ π zi ε q) < 21 / 25) :
    ∀ᶠ q' in 𝓝 q, p1bu1Chi (p1bvtZ π zi ε q') = 0 := by
  have hz := (p1bvtZ_smooth (zi := zi) (ε := ε) h).continuousAt
  filter_upwards [(contMDiff_p1nsHt.continuous.continuousAt.comp hz).eventually_lt_const ht]
    with q' hq'
  by_contra hc
  exact absurd (p1bu1Chi_ht hc) (not_lt.2 (le_of_lt hq'))

lemma p1bvtMP_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtMP π zi ε) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => p1btaGm jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp q ((p1bta_contDiffOn_Gm jStd zi).contDiffAt (isOpen_s2Good.mem_nhds h.xc))
      contDiff_p1bvXc.contDiffAt
  refine h1.clm_comp ?_
  exact ContDiffAt.comp (g := p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2))
    (f := fun q : P1BvArg d => (q.2.1, (p1bvtW π zi ε q : E3))) q
    (p1bvAmb_smooth (h.par.sφ _)) (p1bvLam_smooth.prodMk (p1bv_coe (p1bvtW_smooth h.par)))

lemma p1bvtPi_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtPi π zi ε) q := by
  have hdom : p1bvXc zi ε q ∈ s2Dom zi := s2Good_sub jStd zi h.xc
  have hx := (contDiff_p1bvXc (d := d) (zi := zi) (ε := ε)).contDiffAt (x := q)
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2Gam jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2Gam jStd zi) (f := p1bvXc (d := d) zi ε) q
      ((contDiffOn_s2Gam jStd zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds hdom)) hx
  have h2 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2E zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2E zi) (f := p1bvXc (d := d) zi ε) q
      ((contDiffOn_s2E zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds hdom)) hx
  have h3 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε q))) q :=
    ContDiffAt.comp q ((contDiff_s2Inc zi).fderiv_right (m := ∞) (by simp)).contDiffAt h2
  refine ContDiffAt.clm_comp ?_ (h3.clm_comp h1)
  exact ContDiffAt.comp (g := p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2))
    (f := fun q : P1BvArg d => (q.2.1, (p1bvE zi ε q : E3))) q
    (p1bvAmb_smooth (h.par.sψ _)) (p1bvLam_smooth.prodMk (p1bv_coe p1bvE_smooth))

lemma p1bvtCenZ_smooth (h : π.SmAt q.2.1) :
    ContDiffAt ℝ ∞ (fun q => p1lCen (p1bvtZ π zi ε q : E3)) q :=
  ContDiffAt.comp (g := p1lCen) (f := fun q => (p1bvtZ π zi ε q : E3)) q
    (contDiffAt_p1lCen _) (p1bv_coe (p1bvtZ_smooth h))

lemma p1bvtMm_smooth_zw (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (fun q =>
    p1bvMm (p1lCen (p1bvtZ π zi ε q)) (p1bvtZ π zi ε q) (p1bvtW π zi ε q)) q :=
  ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2)
    (f := fun q => (p1lCen (p1bvtZ π zi ε q), (p1bvtZ π zi ε q : E3), (p1bvtW π zi ε q : E3))) q
    (p1bvMm_smooth (p1lCen_ne _) (p1bv_source_iff.1 h.src))
    ((p1bvtCenZ_smooth h.par).prodMk ((p1bv_coe (p1bvtZ_smooth h.par)).prodMk
      (p1bv_coe (p1bvtW_smooth h.par))))

lemma p1bvtMm_smooth_wz (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (fun q =>
    p1bvMm (p1lCen (p1bvtZ π zi ε q)) (p1bvtW π zi ε q) (p1bvtZ π zi ε q)) q :=
  ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2)
    (f := fun q => (p1lCen (p1bvtZ π zi ε q), (p1bvtW π zi ε q : E3), (p1bvtZ π zi ε q : E3))) q
    (p1bvMm_smooth (p1bv_source_iff.1 h.src) (p1lCen_ne _))
    ((p1bvtCenZ_smooth h.par).prodMk ((p1bv_coe (p1bvtW_smooth h.par)).prodMk
      (p1bv_coe (p1bvtZ_smooth h.par))))

theorem p1bvtG1_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtG1 π zi ε) q :=
  (contDiffAt_const.add (p1bvtChi_smooth h.par)).smul
    ((p1bvtMP_smooth h).clm_comp (p1bvtMm_smooth_zw h))

theorem p1bvtH1_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtH1 π zi ε) q :=
  (contDiffAt_const.sub ((p1bvtChi_smooth h.par).pow 2)).smul
    ((p1bvtMm_smooth_wz h).clm_comp (p1bvtPi_smooth h))

theorem p1bvtG2_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtG2 π zi ε) q := by
  rcases h.top with ht | ht
  · have h1 : ContDiffAt ℝ ∞ (fun q => p1bt9fR (pt 2) (p1bvtW π zi ε q : E3)) q :=
      ContDiffAt.comp (g := p1bt9fR (pt 2)) (f := fun q => (p1bvtW π zi ε q : E3)) q
        (p1bt9_contDiffAt_fR (pt 2) _ ht) (p1bv_coe (p1bvtW_smooth h.par))
    have h2 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (s2Inc (pt 2))
        (p1bt9fR (pt 2) (p1bvtW π zi ε q : E3))) q :=
      ContDiffAt.comp q ((contDiff_s2Inc (pt 2)).fderiv_right (m := ∞) (by simp)).contDiffAt h1
    exact (p1bvtChi_smooth h.par).smul ((p1bvtMP_smooth h).clm_comp h2)
  · refine (contDiffAt_const (c := (0 : E2 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    filter_upwards [p1bvtChi_zero h.par ht] with q' hq'
    rw [p1bvtG2, hq', zero_smul]

theorem p1bvtH2_smooth (h : P1BvtGood π zi ε q) : ContDiffAt ℝ ∞ (p1bvtH2 π zi ε) q := by
  rcases h.top with ht | ht
  · have h2 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (p1bt9fR (pt 2)) (p1bvtW π zi ε q : E3)) q :=
      ContDiffAt.comp q ((p1bt9_contDiffAt_fR (pt 2) _ ht).fderiv_right (m := ∞) (by simp))
        (p1bv_coe (p1bvtW_smooth h.par))
    exact (contDiffAt_const.sub ((contDiffAt_const.sub ((p1bvtChi_smooth h.par).pow 2)).pow 2)).smul
      (h2.clm_comp (p1bvtPi_smooth h))
  · refine (contDiffAt_const (c := (0 : E2 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    filter_upwards [p1bvtChi_zero h.par ht] with q' hq'
    rw [p1bvtH2, hq']
    norm_num

end Maps

/-! ## 3. The matrices along `S²` -/

section Vals

variable {d : ℕ} (π : P1BvtPar d) (l : Fin d → ℝ) (η : Section E2 twoSpheres)
  (ξ : Section E2 sphere3)

/-- `z = Θ_a(y)`. -/
abbrev p1bvtz (y : S2) : S2 := π.Θ l y

/-- `w = G(Θ_a(y))`. -/
abbrev p1bvtw (y : S2) : S2 := p1bu1G (π.a l) η (π.Θ l y)

/-- `Γ⁻¹ T retr dN` on `ℝ³`. -/
def p1bvtP' (y : S2) : E3 →L[ℝ] E2 :=
  ((Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
    (retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩))).comp
    (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, (p1bvtw π l η y : E3)))

/-- **`L₁`**, from `ℝ³` to `T_y S²`. -/
def p1bvtL1 (y : S2) : E3 →L[ℝ] E2 :=
  (1 + p1bu1Chi (p1bvtz π l y)) • (p1bvtP' π l η ξ y).comp
    (p1bvMm (p1lCen (p1bvtz π l y)) (p1bvtz π l y) (p1bvtw π l η y))

/-- **`L₂ = χ Γ⁻¹ dN K`**. -/
def p1bvtL2 (y : S2) : E2 →L[ℝ] E2 :=
  p1bu1Chi (p1bvtz π l y) • (p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y).comp
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η y) (p1bvtw π l η y))

/-- **`K₁ = (1 - χ²) T ι M⁻¹ dN⁻¹ Γ`**, with values in `ℝ³`. -/
def p1bvtK1 (y : S2) : E2 →L[ℝ] E3 :=
  (1 - p1bu1Chi (p1bvtz π l y) ^ 2) • (incD (p1bvtz π l y)).comp
    ((Ring.inverse (p1bu1M η (p1bvtz π l y))).comp (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y))

/-- **`K₂ = (1 - (1 - χ²)²) K⁻¹ dN⁻¹ Γ`**. -/
def p1bvtK2 (y : S2) : E2 →L[ℝ] E2 :=
  (1 - (1 - p1bu1Chi (p1bvtz π l y) ^ 2) ^ 2) •
    (tangentCoordChange 𝓘(ℝ, E2) (p1bvtw π l η y) (pt 2 : S2) (p1bvtw π l η y)).comp
      (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y)

variable {π l η ξ}

/-- `w` is in the chart at the centre `c(z)`. -/
lemma p1bvt_w_source (ha : π.a l ∈ t4kΛ) (z : S2) :
    p1bu1G (π.a l) η z ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen z)).source := by
  rcases le_total (1 / 2) (p1nsHt z) with hz | hz
  · have e : p1bu1Cen z = pt 2 := Subtype.ext (p1ns_cen_eq hz)
    rw [e]
    exact p1bu1G_source η hz
  · have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
      p1bu1_gl_far Neck.isCutoff_stdCutoff ha _ (by linarith)
    rw [hG, p1bu1_ex_chart]
    exact s2_symm_mem_source _ _

/-- `M(z) v = T_{c → w} T_{z → c} v` where `χ(z) ≠ 1`. -/
lemma p1bvtM_eq (ha : π.a l ∈ t4kΛ) {z : S2} (hz : p1bu1Chi z ≠ 1) :
    p1bu1M η z = (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) (p1bu1G (π.a l) η z)
      (p1bu1G (π.a l) η z)).comp (tangentCoordChange 𝓘(ℝ, E2) z (p1bu1Cen z) z) := by
  have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far Neck.isCutoff_stdCutoff ha _ (p1bu1Chi_ht' hz).le
  rw [hG]
  exact p1bu1_transport_chart z (η (Sum.inl z))

/-- `M(z)⁻¹ v = T_{c → z} T_{w → c} v` where `χ(z) ≠ 1`. -/
lemma p1bvtMi_eq (ha : π.a l ∈ t4kΛ) (hU : IsUnit (p1bu1M η z)) (hz : p1bu1Chi z ≠ 1) :
    Ring.inverse (p1bu1M η z) = (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) z z).comp
      (tangentCoordChange 𝓘(ℝ, E2) (p1bu1G (π.a l) η z) (p1bu1Cen z) (p1bu1G (π.a l) η z)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set w := p1bu1G (π.a l) η z
  set u := tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) z z
    (tangentCoordChange 𝓘(ℝ, E2) w (p1bu1Cen z) w v) with hu
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen z)).source := p1bvt_w_source ha z
  have h1 : p1bu1M η z u = v := by
    rw [p1bvtM_eq ha hz]
    change tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) w w
      (tangentCoordChange 𝓘(ℝ, E2) z (p1bu1Cen z) z u) = v
    rw [hu, s2_tcc_inv' _ _ (p1bu1_mem_source z), s2_tcc_inv _ _ hw]
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T u) (Ring.inverse_mul_cancel _ hU)
  change Ring.inverse (p1bu1M η z) (p1bu1M η z u) = u at h2
  rw [h1] at h2
  exact h2

lemma p1bvt_amb_φ (w : S2) (v : E2) :
    p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, (w : E3)) (incD w v) =
      incD ((π.N l).φ w) ((π.N l).d w v) :=
  p1bvAmb_incD (Φ := fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2)
    (((π.N l).smooth_φ w).mdifferentiableAt (by simp)) v

lemma p1bvt_amb_ψ (w : S2) (v : E2) :
    p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (l, (w : E3)) (incD w v) =
      incD ((π.N l).ψ w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.N l).ψ w v) :=
  p1bvAmb_incD (Φ := fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2)
    (((π.N l).smooth_ψ w).mdifferentiableAt (by simp)) v

variable (H : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ)
include H

/-- `P' (T ι v) = NL v`. -/
lemma p1bvtP'_incD (y : S2) (v : E2) : p1bvtP' π l η ξ y (incD (p1bvtw π l η y) v) =
    p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y v := by
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
    (retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) (p1bvAmb _ (l, (p1bvtw π l η y : E3))
      (incD (p1bvtw π l η y) v))) = _
  rw [p1bvt_amb_φ, ← H.hex y, retrD_incD]
  rfl

/-- **`L₁(y) (T ι v) = (1 + χ) NL M v`**, multiplied by `1 - χ`. -/
theorem p1bvtL1_incD (y : S2) (v : E2) :
    (1 - p1bu1Chi (p1bvtz π l y)) • p1bvtL1 π l η ξ y (incD (p1bvtz π l y) v) =
      (1 - p1bu1Chi (p1bvtz π l y) ^ 2) •
        p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y (p1bu1M η (p1bvtz π l y) v) := by
  set z := p1bvtz π l y
  by_cases hz : p1bu1Chi z = 1
  · rw [hz]; simp
  · have h1 : p1bvMm (p1lCen z) z (p1bvtw π l η y) (incD z v) =
        incD (p1bvtw π l η y) (p1bu1M η z v) := by
      rw [p1bvtM_eq H.ha hz]
      exact p1bvMm_incD (p1bu1_mem_source z) (p1bvt_w_source H.ha z) v
    change (1 - p1bu1Chi z) • ((1 + p1bu1Chi z) • p1bvtP' π l η ξ y
      (p1bvMm (p1lCen z) z (p1bvtw π l η y) (incD z v))) = _
    rw [h1, p1bvtP'_incD H, smul_smul]
    congr 1
    ring

omit H in
/-- The value of `K₁` where `χ ≠ 1`. -/
lemma p1bvtK1_eq (H : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ) (y : S2) (v : E2) :
    p1bvtK1 π l η ξ y v = (1 - p1bu1Chi (p1bvtz π l y) ^ 2) •
      p1bvMm (p1lCen (p1bvtz π l y)) (p1bvtw π l η y) (p1bvtz π l y)
        (incD (p1bvtw π l η y) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y v)) := by
  set z := p1bvtz π l y with hzd
  by_cases hz : p1bu1Chi z = 1
  · have h0 : 1 - p1bu1Chi z ^ 2 = 0 := by rw [hz]; norm_num
    rw [h0, zero_smul]
    change (1 - p1bu1Chi z ^ 2) • incD z (Ring.inverse (p1bu1M η z)
      (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y v)) = 0
    rw [h0, zero_smul]
  · change (1 - p1bu1Chi z ^ 2) • incD z (Ring.inverse (p1bu1M η z) _) = _
    rw [p1bvtMi_eq H.ha (H.hU z) hz]
    exact congrArg _ (p1bvMm_incD (c := p1bu1Cen z) (p1bvt_w_source H.ha z)
      (p1bu1_mem_source z) _).symm

/-! ## 4. The readings in the discs -/

section Read

variable (zi : S2) (ε : ℝ) (p : ℝ × ℝ)

local notation "qp" => p1bvPt l ξ zi ε p
local notation "yp" => p1bt9y zi ε p

lemma p1bvtZ_pt : p1bvtZ π zi ε qp = p1bvtz π l yp := rfl

lemma p1bvtE_pt' : p1bvE zi ε qp = (π.N l).φ (p1bvtw π l η yp) :=
  (p1bvE_pt zi ε p).trans (H.hex yp).symm

lemma p1bvtW_pt : p1bvtW π zi ε qp = p1bvtw π l η yp := by
  change (π.N l).ψ (p1bvE zi ε qp) = _
  rw [p1bvtE_pt' H, (π.N l).left]

variable (hdom : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Dom zi)
include hdom

lemma p1bvtP_pt (u : E3) : p1bvtMP π zi ε qp u =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvtP' π l η ξ yp u) := by
  change p1btaGm jStd zi (p1bvXc zi ε qp) (p1bvAmb _ (l, (p1bvtW π zi ε qp : E3)) u) = _
  rw [p1bvtW_pt H]
  exact p1bta_Gm_apply jStd zi ξ hdom _

lemma p1bvtPi_pt (v : E2) : p1bvtPi π zi ε qp v = incD (p1bvtw π l η yp)
    (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v)) := by
  have h1 : fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε qp)) (s2Gam jStd zi (p1bvXc zi ε qp) v) =
      incD (p1bvE zi ε qp) (ncM_localAddition.transport jStd (ncMU yp) (ξ yp)
        (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v)) := by
    rw [fderiv_s2Inc, s2E_symm zi hdom, s2Gam_eq jStd zi hdom]
    change incD (p1bvE zi ε qp) (tangentCoordChange 𝓘(ℝ, E2) zi (p1bvE zi ε qp) (p1bvE zi ε qp)
      (tangentCoordChange 𝓘(ℝ, E2) (p1bvE zi ε qp) zi (p1bvE zi ε qp)
        (ncM_localAddition.transport jStd yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp
          (s2C zi ξ (p1bvPl zi ε p))) (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v)))) = _
    refine (congrArg (incD (p1bvE zi ε qp)) (s2_tcc_inv zi (p1bvE zi ε qp) hdom _)).trans ?_
    exact congrArg (fun c => incD (p1bvE zi ε qp) (ncM_localAddition.transport jStd yp c
      (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v))) (s2C_tcc zi ξ _)
  change p1bvAmb _ (l, (p1bvE zi ε qp : E3)) (fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε qp))
    (s2Gam jStd zi (p1bvXc zi ε qp) v)) = _
  rw [h1, p1bvt_amb_ψ, p1bvtE_pt' H, (π.N l).left]
  rfl

theorem p1bvtG1_pt (u : E3) : p1bvtG1 π zi ε qp u =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvtL1 π l η ξ yp u) := by
  change (1 + p1bu1Chi (p1bvtZ π zi ε qp)) • p1bvtMP π zi ε qp (p1bvMm (p1lCen (p1bvtZ π zi ε qp))
    (p1bvtZ π zi ε qp) (p1bvtW π zi ε qp) u) = _
  rw [p1bvtP_pt H zi ε p hdom, p1bvtZ_pt H, p1bvtW_pt H]
  exact (map_smul (tangentCoordChange 𝓘(ℝ, E2) yp zi yp) _ _).symm

theorem p1bvtG2_pt (v : E2) : p1bvtG2 π zi ε qp v =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvtL2 π l η ξ yp v) := by
  change p1bu1Chi (p1bvtZ π zi ε qp) • p1bvtMP π zi ε qp (fderiv ℝ (s2Inc (pt 2))
    (p1bt9fR (pt 2) (p1bvtW π zi ε qp)) v) = _
  rw [p1bvtP_pt H zi ε p hdom, p1bvtZ_pt H, p1bvtW_pt H]
  refine Eq.trans ?_ (map_smul (tangentCoordChange 𝓘(ℝ, E2) yp zi yp)
    (p1bu1Chi (p1bvtz π l yp)) (p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ yp
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η yp) (p1bvtw π l η yp) v))).symm
  by_cases hz : p1bu1Chi (p1bvtz π l yp) = 0
  · rw [hz, zero_smul, zero_smul]
  · have hw : p1bvtw π l η yp ∈ (φp).source :=
      p1bu1G_source η (by linarith [p1bu1Chi_ht hz])
    rw [p1bt9fR, retr_coe, fderiv_s2Inc, (φp).left_inv hw]
    exact congrArg (fun x => p1bu1Chi (p1bvtz π l yp) • tangentCoordChange 𝓘(ℝ, E2) yp zi yp x)
      (p1bvtP'_incD H yp _)

theorem p1bvtH1_pt (v : E2) : p1bvtH1 π zi ε qp v =
    p1bvtK1 π l η ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v) := by
  change (1 - p1bu1Chi (p1bvtZ π zi ε qp) ^ 2) • p1bvMm (p1lCen (p1bvtZ π zi ε qp))
    (p1bvtW π zi ε qp) (p1bvtZ π zi ε qp) (p1bvtPi π zi ε qp v) = _
  rw [p1bvtPi_pt H zi ε p hdom, p1bvtZ_pt H, p1bvtW_pt H]
  exact (p1bvtK1_eq H _ _).symm

theorem p1bvtH2_pt (v : E2) : p1bvtH2 π zi ε qp v =
    p1bvtK2 π l η ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v) := by
  change (1 - (1 - p1bu1Chi (p1bvtZ π zi ε qp) ^ 2) ^ 2) • fderiv ℝ (p1bt9fR (pt 2))
    (p1bvtW π zi ε qp : E3) (p1bvtPi π zi ε qp v) = _
  rw [p1bvtPi_pt H zi ε p hdom, p1bvtZ_pt H, p1bvtW_pt H]
  by_cases hz : p1bu1Chi (p1bvtz π l yp) = 0
  · have h0 : 1 - (1 - p1bu1Chi (p1bvtz π l yp) ^ 2) ^ 2 = 0 := by rw [hz]; norm_num
    change _ = (1 - (1 - p1bu1Chi (p1bvtz π l yp) ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
      (p1bvtw π l η yp) (pt 2 : S2) (p1bvtw π l η yp) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ yp _)
    rw [h0, zero_smul, zero_smul]
  · have hw : p1bvtw π l η yp ∈ (φp).source :=
      p1bu1G_source η (by linarith [p1bu1Chi_ht hz])
    rw [p1bt9_fderiv_fR (pt 2) _ hw, retrD_incD]
    rfl

omit hdom in
/-- **The coefficients are defined at the data of the base.** -/
theorem p1bvtGood_pt (hsm : π.SmAt l) (hxc : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Good jStd zi) :
    P1BvtGood π zi ε qp := by
  refine ⟨hsm, hxc, ?_, ?_⟩
  · rw [p1bvtW_pt H, p1bvtZ_pt H]
    exact p1bvt_w_source H.ha _
  · rw [p1bvtW_pt H, p1bvtZ_pt H]
    rcases lt_or_ge (p1nsHt (p1bvtz π l yp)) (21 / 25) with h | h
    · exact Or.inr h
    · exact Or.inl (p1bu1G_source η (by linarith))

end Read

end Vals

/-! ## 5. The coefficients -/

section Coefs

variable {d : ℕ} {π : P1BvtPar d} {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- One family of matrices gives coefficients. -/
lemma p1bvt_exists_coef1 {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] (hA : DiscsInCharts A) {ξ₀ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ₀) {l₀ : Fin d → ℝ} (h0 : l₀ ≠ 0)
    (hsm : ∀ᶠ l in 𝓝 l₀, π.SmAt l)
    (f : S2 → ℝ → P1BvArg d → E' →L[ℝ] E'')
    (hf : ∀ zi ε q, P1BvtGood π zi ε q → ContDiffAt ℝ ∞ (f zi ε) q)
    (hgood : ∀ i, ∀ p ∈ closedDisc, P1BvtGood π (A.center i) (A.ε i)
      (p1bvPt l₀ ξ₀ (A.center i) (A.ε i) p)) :
    ∃ (g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')) (ε : ℝ), 0 < ε ∧
      ∀ i, ∀ p ∈ closedDisc, ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε →
          P1BvtGood π (A.center i) (A.ε i) (p1bvPt l ξ (A.center i) (A.ε i) p) ∧
          ∀ k m, g.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (f (A.center i) (A.ε i) (p1bvPt l ξ (A.center i) (A.ε i) p)
              (Module.finBasis ℝ E' m)) := by
  obtain ⟨g, ε, hε, hg⟩ := p1bv_exists_coef (E' := E') (E'' := E'') hA hc h0
    (f := fun i => f (A.center i) (A.ε i))
    (Ω := fun i => {q | ∀ᶠ q' in 𝓝 q, P1BvtGood π (A.center i) (A.ε i) q'})
    (fun i => isOpen_iff_mem_nhds.2 fun q hq => eventually_eventually_nhds.2 hq)
    (fun i q hq => (hf _ _ _ (Filter.Eventually.self_of_nhds hq)).contDiffWithinAt)
    (fun i p hp => p1bvt_good_nhds hsm (hgood i p hp))
  exact ⟨g, ε, hε, fun i p hp l ξ hl hξ => ⟨(hg i p hp l _ hl hξ).1.self_of_nhds,
    (hg i p hp l _ hl hξ).2⟩⟩

/-- **The four coefficients of the fibre map.** -/
theorem p1bvt_exists_coefs (hA : DiscsInCharts A) {ξ₀ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ₀) {l₀ : Fin d → ℝ} (h0 : l₀ ≠ 0)
    (hsm : ∀ᶠ l in 𝓝 l₀, π.SmAt l) {η₀ : Section E2 twoSpheres}
    (H₀ : P1BvtBase (π.a l₀) (π.Θ l₀) η₀ (π.N l₀) ξ₀)
    (hxc : ∀ i, ∀ p ∈ closedDisc, (p1bvPl (A.center i) (A.ε i) p, p1bvRd A ξ₀ i p) ∈
      s2Good jStd (A.center i)) :
    ∃ (g₁ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E3))
      (g₂ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E2))
      (h₁ : P1Bu1Coef A d (Module.finrank ℝ E3) (Module.finrank ℝ E2))
      (h₂ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E2)) (ε : ℝ), 0 < ε ∧
      ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3) (η : Section E2 twoSpheres),
        P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ → ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc,
          (∀ k m, g₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (p1bvtL1 π l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
                (Module.finBasis ℝ E3 m)))) ∧
          (∀ k m, g₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (p1bvtL2 π l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
                (Module.finBasis ℝ E2 m)))) ∧
          (∀ k m, h₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1bvtK1 π l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
              (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
                (sphere3.discPt (A.center i) (A.ε i) p : S2)
                (sphere3.discPt (A.center i) (A.ε i) p : S2) (Module.finBasis ℝ E2 m)))) ∧
          (∀ k m, h₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1bvtK2 π l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
              (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
                (sphere3.discPt (A.center i) (A.ε i) p : S2)
                (sphere3.discPt (A.center i) (A.ε i) p : S2) (Module.finBasis ℝ E2 m)))) := by
  have hgood : ∀ i, ∀ p ∈ closedDisc, P1BvtGood π (A.center i) (A.ε i)
      (p1bvPt l₀ ξ₀ (A.center i) (A.ε i) p) := fun i p hp =>
    p1bvtGood_pt H₀ _ _ p hsm.self_of_nhds (hxc i p hp)
  obtain ⟨g₁, e₁, he₁, H₁⟩ := p1bvt_exists_coef1 hA hc h0 hsm (p1bvtG1 π)
    (fun _ _ _ h => p1bvtG1_smooth h) hgood
  obtain ⟨g₂, e₂, he₂, H₂⟩ := p1bvt_exists_coef1 hA hc h0 hsm (p1bvtG2 π)
    (fun _ _ _ h => p1bvtG2_smooth h) hgood
  obtain ⟨g₃, e₃, he₃, H₃⟩ := p1bvt_exists_coef1 hA hc h0 hsm (p1bvtH1 π)
    (fun _ _ _ h => p1bvtH1_smooth h) hgood
  obtain ⟨g₄, e₄, he₄, H₄⟩ := p1bvt_exists_coef1 hA hc h0 hsm (p1bvtH2 π)
    (fun _ _ _ h => p1bvtH2_smooth h) hgood
  refine ⟨g₁, g₂, g₃, g₄, min (min e₁ e₂) (min e₃ e₄),
    lt_min (lt_min he₁ he₂) (lt_min he₃ he₄), fun l ξ η H hl hξ i p hp => ?_⟩
  have m₁ : min (min e₁ e₂) (min e₃ e₄) ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : min (min e₁ e₂) (min e₃ e₄) ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m₃ : min (min e₁ e₂) (min e₃ e₄) ≤ e₃ := (min_le_right _ _).trans (min_le_left _ _)
  have m₄ : min (min e₁ e₂) (min e₃ e₄) ≤ e₄ := (min_le_right _ _).trans (min_le_right _ _)
  have k₁ := H₁ i p hp l ξ (hl.trans_le m₁) ((hξ i p hp).trans_le m₁)
  have k₂ := H₂ i p hp l ξ (hl.trans_le m₂) ((hξ i p hp).trans_le m₂)
  have k₃ := H₃ i p hp l ξ (hl.trans_le m₃) ((hξ i p hp).trans_le m₃)
  have k₄ := H₄ i p hp l ξ (hl.trans_le m₄) ((hξ i p hp).trans_le m₄)
  have hdom : p1bvXc (A.center i) (A.ε i) (p1bvPt l ξ (A.center i) (A.ε i) p) ∈
      s2Dom (A.center i) := s2Good_sub jStd _ k₁.1.xc
  exact ⟨fun k m => (k₁.2 k m).trans (congrArg (crd k) (p1bvtG1_pt H _ _ p hdom _)),
    fun k m => (k₂.2 k m).trans (congrArg (crd k) (p1bvtG2_pt H _ _ p hdom _)),
    fun k m => (k₃.2 k m).trans (congrArg (crd k) (p1bvtH1_pt H _ _ p hdom _)),
    fun k m => (k₄.2 k m).trans (congrArg (crd k) (p1bvtH2_pt H _ _ p hdom _))⟩

end Coefs

/-! ## 6. The two decompositions -/

section Dec

variable {d : ℕ} {π : P1BvtPar d} {l : Fin d → ℝ} {η : Section E2 twoSpheres}
  {ξ : Section E2 sphere3}

/-- **`NA F = L₁ · Θ_a^*(T ι (1 - χ) F₁) + L₂ · Hat(Q F)`.** -/
theorem p1bvtNA_eq (H : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ) (F : Form E2 twoSpheres) :
    p1bvtNA H F = p1bvMl (p1bvtL1 π l η ξ) (zwPull (π.Θ l)
        (p1bvMl incD (zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F)))) +
      p1bvMl (p1bvtL2 π l η ξ) (p1bvtHat (π.a l) (π.Θ l) ((p1bu1TrN H.ha η H.hU).Q F)) := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  set z := p1bvtz π l y with hz
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.Θ l) y v
  have h1 := p1bvtL1_incD H y (F (Sum.inl z) v')
  have e1 : p1bvtNA H F y v = p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
      ((1 - p1bu1Chi z ^ 2) • p1bu1M η z (F (Sum.inl z) v') +
        p1bu1Chi z • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η y) (p1bvtw π l η y)
          (p1bvtHat (π.a l) (π.Θ l) ((p1bu1TrN H.ha η H.hU).Q F) y v)) := rfl
  rw [e1]
  change p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y
      ((1 - p1bu1Chi z ^ 2) • p1bu1M η z (F (Sum.inl z) v') +
      p1bu1Chi z • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvtw π l η y) (p1bvtw π l η y)
        (p1bvtHat (π.a l) (π.Θ l) ((p1bu1TrN H.ha η H.hU).Q F) y v)) =
    p1bvtL1 π l η ξ y (incD z ((1 - p1bu1Chi z) • F (Sum.inl z) v')) +
      p1bu1Chi z • p1bvtNL (π.a l) (π.Θ l) η (π.N l) ξ y (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (p1bvtw π l η y) (p1bvtw π l η y)
          (p1bvtHat (π.a l) (π.Θ l) ((p1bu1TrN H.ha η H.hU).Q F) y v))
  rw [map_add, map_smul, map_smul, map_smul, map_smul, ← h1]

/-- **`NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ_a⁻¹)^*(K₁ ϖ), 0)`.** -/
theorem p1bvtNB_eq (H : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ) (ϖ : Form E2 sphere3) :
    p1bvtNB H ϖ = (p1bu1TrN H.ha η H.hU).U
        (p1bvtSpl (π.a l) (π.Θ l) (p1bvMl (p1bvtK2 π l η ξ) ϖ)) +
      p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1bvMl retrD
        (zwPull (π.Θ l).symm (p1bvMl (p1bvtK1 π l η ξ) ϖ)))) := by
  have hT : ∀ z : S2, π.Θ l ((π.Θ l).symm z) = z := (π.Θ l).apply_symm_apply
  have e2 : (p1bu1TrN H.ha η H.hU).R₂ (zwPull (π.Θ l).symm
      (p1bu1Mz (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ) ϖ)) =
      zwPull (π.Θ l).symm (p1bvMl (p1bvtK2 π l η ξ) ϖ) := by
    refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
    set y : S2 := (π.Θ l).symm z with hy
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.Θ l).symm z v
    change (1 - (1 - p1bu1Chi z ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
      (p1bu1G (π.a l) η z) (pt 2 : S2) (p1bu1G (π.a l) η z)
        (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (ϖ y v')) =
      (1 - (1 - p1bu1Chi (π.Θ l y) ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
        (p1bu1G (π.a l) η (π.Θ l y)) (pt 2 : S2)
          (p1bu1G (π.a l) η (π.Θ l y)) (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (ϖ y v'))
    rw [hy, hT z]
  have e1 : (p1bu1TrN H.ha η H.hU).R₁ (zwPull (π.Θ l).symm
      (p1bu1Mz (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ) ϖ)) =
      p1bvMl retrD (zwPull (π.Θ l).symm (p1bvMl (p1bvtK1 π l η ξ) ϖ)) := by
    refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
    set y : S2 := (π.Θ l).symm z with hy
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.Θ l).symm z v
    change (1 - p1bu1Chi z ^ 2) • Ring.inverse (p1bu1M η z)
        (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (ϖ y v')) =
      retrD z ((1 - p1bu1Chi (π.Θ l y) ^ 2) • incD (π.Θ l y)
        (Ring.inverse (p1bu1M η (π.Θ l y))
          (p1bvtNLi (π.a l) (π.Θ l) η (π.N l) ξ y (ϖ y v'))))
    rw [hy, hT z, map_smul, retrD_incD]
  change (p1bu1TrN H.ha η H.hU).U (p1bu1Cut (π.a l) ((p1bu1TrN H.ha η H.hU).R₂ _)) +
    p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) ((p1bu1TrN H.ha η H.hU).R₁ _)) = _
  rw [e1, e2]
  rfl

end Dec

end GWMemoir
