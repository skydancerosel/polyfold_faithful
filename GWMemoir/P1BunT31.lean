import GWMemoir.P1BunT30

/-!
# The coefficients of the fibre map of the node chart: values and the two decompositions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4 (pp. 101–121).  With the base data `P1Bu1Base a s η N ξ`
(`N ∘ G ∘ Θ_a = ex(ξ)`):

* `p1bvL1`, `p1bvL2`, `p1bvK1`, `p1bvK2`: the four matrices of `GWMemoir.P1BunT30` as maps along
  `S²`; `p1bvG1_eq`, …: their readings in the discs of an atlas;
* **`p1bv_exists_coefs`**: four coefficients in the sense of `P1Bu1Coef` with these readings, for
  parameters near `λ₀` and sections near `ξ₀`;
* **`p1bvNA_eq`**: `NA F = L₁ · ι Θ_a^*((1 - χ) F₁) + L₂ · Hat(Q F)`;
* **`p1bvNB_eq`**: `NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ_a⁻¹)^*(K₁ ϖ), 0)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Vals

variable {d : ℕ} (π : P1BvPar d) (s : Fin 3) (l : Fin d → ℝ) (η : Section E2 twoSpheres)
  (ξ : Section E2 sphere3)

/-- `z = Θ_a(y)`. -/
abbrev p1bvz (y : S2) : S2 := p1nsTh s (π.a l) y

/-- `w = G(Θ_a(y))`. -/
abbrev p1bvw (y : S2) : S2 := p1bu1G (π.a l) η (p1nsTh s (π.a l) y)

/-- `Γ⁻¹ T retr dN` on `ℝ³`. -/
def p1bvP' (y : S2) : E3 →L[ℝ] E2 :=
  ((Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
    (retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩))).comp
    (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, (p1bvw π s l η y : E3)))

/-- **`L₁`**, from `ℝ³` to `T_y S²`. -/
def p1bvL1 (y : S2) : E3 →L[ℝ] E2 :=
  (1 + p1bu1Chi (p1bvz π s l y)) • (p1bvP' π s l η ξ y).comp
    (p1bvMm (p1lCen (p1bvz π s l y)) (p1bvz π s l y) (p1bvw π s l η y))

/-- **`L₂ = χ Γ⁻¹ dN K`**. -/
def p1bvL2 (y : S2) : E2 →L[ℝ] E2 :=
  p1bu1Chi (p1bvz π s l y) • (p1bu1NL (π.a l) s η (π.N l) ξ y).comp
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvw π s l η y) (p1bvw π s l η y))

/-- **`K₁ = (1 - χ²) T ι M⁻¹ dN⁻¹ Γ`**, with values in `ℝ³`. -/
def p1bvK1 (y : S2) : E2 →L[ℝ] E3 :=
  (1 - p1bu1Chi (p1bvz π s l y) ^ 2) • (incD (p1bvz π s l y)).comp
    ((Ring.inverse (p1bu1M η (p1bvz π s l y))).comp (p1bu1NLi (π.a l) s η (π.N l) ξ y))

/-- **`K₂ = (1 - (1 - χ²)²) K⁻¹ dN⁻¹ Γ`**. -/
def p1bvK2 (y : S2) : E2 →L[ℝ] E2 :=
  (1 - (1 - p1bu1Chi (p1bvz π s l y) ^ 2) ^ 2) •
    (tangentCoordChange 𝓘(ℝ, E2) (p1bvw π s l η y) (pt 2 : S2) (p1bvw π s l η y)).comp
      (p1bu1NLi (π.a l) s η (π.N l) ξ y)

variable {π s l η ξ}

/-- `w` is in the chart at the centre `c(z)`. -/
lemma p1bv_w_source (ha : π.a l ∈ t4kΛ) (z : S2) :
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
lemma p1bvM_eq (ha : π.a l ∈ t4kΛ) {z : S2} (hz : p1bu1Chi z ≠ 1) :
    p1bu1M η z = (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) (p1bu1G (π.a l) η z)
      (p1bu1G (π.a l) η z)).comp (tangentCoordChange 𝓘(ℝ, E2) z (p1bu1Cen z) z) := by
  have hG : p1bu1G (π.a l) η z = p1NLoc.ex ⟨z, η (Sum.inl z)⟩ :=
    p1bu1_gl_far Neck.isCutoff_stdCutoff ha _ (p1bu1Chi_ht' hz).le
  rw [hG]
  exact p1bu1_transport_chart z (η (Sum.inl z))

/-- `M(z)⁻¹ v = T_{c → z} T_{w → c} v` where `χ(z) ≠ 1`. -/
lemma p1bvMi_eq (ha : π.a l ∈ t4kΛ) (hU : IsUnit (p1bu1M η z)) (hz : p1bu1Chi z ≠ 1) :
    Ring.inverse (p1bu1M η z) = (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) z z).comp
      (tangentCoordChange 𝓘(ℝ, E2) (p1bu1G (π.a l) η z) (p1bu1Cen z) (p1bu1G (π.a l) η z)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set w := p1bu1G (π.a l) η z
  set u := tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) z z
    (tangentCoordChange 𝓘(ℝ, E2) w (p1bu1Cen z) w v) with hu
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen z)).source := p1bv_w_source ha z
  have h1 : p1bu1M η z u = v := by
    rw [p1bvM_eq ha hz]
    change tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen z) w w
      (tangentCoordChange 𝓘(ℝ, E2) z (p1bu1Cen z) z u) = v
    rw [hu, s2_tcc_inv' _ _ (p1bu1_mem_source z), s2_tcc_inv _ _ hw]
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T u) (Ring.inverse_mul_cancel _ hU)
  change Ring.inverse (p1bu1M η z) (p1bu1M η z u) = u at h2
  rw [h1] at h2
  exact h2

lemma p1bv_amb_φ (w : S2) (v : E2) :
    p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, (w : E3)) (incD w v) =
      incD ((π.N l).φ w) ((π.N l).d w v) :=
  p1bvAmb_incD (Φ := fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2)
    (((π.N l).smooth_φ w).mdifferentiableAt (by simp)) v

lemma p1bv_amb_ψ (w : S2) (v : E2) :
    p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (l, (w : E3)) (incD w v) =
      incD ((π.N l).ψ w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (π.N l).ψ w v) :=
  p1bvAmb_incD (Φ := fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2)
    (((π.N l).smooth_ψ w).mdifferentiableAt (by simp)) v

variable (H : P1Bu1Base (π.a l) s η (π.N l) ξ)
include H

/-- `P' (T ι v) = NL v`. -/
lemma p1bvP'_incD (y : S2) (v : E2) : p1bvP' π s l η ξ y (incD (p1bvw π s l η y) v) =
    p1bu1NL (π.a l) s η (π.N l) ξ y v := by
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
    (retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) (p1bvAmb _ (l, (p1bvw π s l η y : E3))
      (incD (p1bvw π s l η y) v))) = _
  rw [p1bv_amb_φ, ← H.hex y, retrD_incD]
  rfl

/-- **`L₁(y) (T ι v) = (1 + χ) NL M v`**, multiplied by `1 - χ`. -/
theorem p1bvL1_incD (y : S2) (v : E2) :
    (1 - p1bu1Chi (p1bvz π s l y)) • p1bvL1 π s l η ξ y (incD (p1bvz π s l y) v) =
      (1 - p1bu1Chi (p1bvz π s l y) ^ 2) •
        p1bu1NL (π.a l) s η (π.N l) ξ y (p1bu1M η (p1bvz π s l y) v) := by
  set z := p1bvz π s l y
  by_cases hz : p1bu1Chi z = 1
  · rw [hz]; simp
  · have h1 : p1bvMm (p1lCen z) z (p1bvw π s l η y) (incD z v) =
        incD (p1bvw π s l η y) (p1bu1M η z v) := by
      rw [p1bvM_eq H.ha hz]
      exact p1bvMm_incD (p1bu1_mem_source z) (p1bv_w_source H.ha z) v
    change (1 - p1bu1Chi z) • ((1 + p1bu1Chi z) • p1bvP' π s l η ξ y
      (p1bvMm (p1lCen z) z (p1bvw π s l η y) (incD z v))) = _
    rw [h1, p1bvP'_incD H, smul_smul]
    congr 1
    ring

omit H in
/-- The value of `K₁` where `χ ≠ 1`. -/
lemma p1bvK1_eq (H : P1Bu1Base (π.a l) s η (π.N l) ξ) (y : S2) (v : E2) :
    p1bvK1 π s l η ξ y v = (1 - p1bu1Chi (p1bvz π s l y) ^ 2) •
      p1bvMm (p1lCen (p1bvz π s l y)) (p1bvw π s l η y) (p1bvz π s l y)
        (incD (p1bvw π s l η y) (p1bu1NLi (π.a l) s η (π.N l) ξ y v)) := by
  set z := p1bvz π s l y with hzd
  by_cases hz : p1bu1Chi z = 1
  · have h0 : 1 - p1bu1Chi z ^ 2 = 0 := by rw [hz]; norm_num
    rw [h0, zero_smul]
    change (1 - p1bu1Chi z ^ 2) • incD z (Ring.inverse (p1bu1M η z)
      (p1bu1NLi (π.a l) s η (π.N l) ξ y v)) = 0
    rw [h0, zero_smul]
  · change (1 - p1bu1Chi z ^ 2) • incD z (Ring.inverse (p1bu1M η z) _) = _
    rw [p1bvMi_eq H.ha (H.hU z) hz]
    exact congrArg _ (p1bvMm_incD (c := p1bu1Cen z) (p1bv_w_source H.ha z)
      (p1bu1_mem_source z) _).symm

/-! ## 2. The readings in the discs -/

section Read

variable (zi : S2) (ε : ℝ) (p : ℝ × ℝ)

/-- `place p`, for a centre in `S²`. -/
def p1bvPl (zi : S2) (ε : ℝ) (p : ℝ × ℝ) : E2 := sphere3.place zi ε p

/-- The point of the coefficients: `(p, λ, c̃ ξ(p))`. -/
abbrev p1bvPt (l : Fin d → ℝ) (ξ : Section E2 sphere3) (zi : S2) (ε : ℝ) (p : ℝ × ℝ) : P1BvArg d :=
  (p, l, s2C zi ξ (p1bvPl zi ε p))

local notation "qp" => p1bvPt l ξ zi ε p
local notation "yp" => p1bt9y zi ε p

lemma p1bvZ_pt : p1bvZ π s zi ε qp = p1bvz π s l yp := (p1nsTh_eq_f s H.ha _).symm

omit H in
lemma p1bvE_pt : p1bvE zi ε qp = ncM_localAddition.ex ⟨ncMU yp, ξ yp⟩ := s2Ex_s2C zi ξ _

lemma p1bvE_pt' : p1bvE zi ε qp = (π.N l).φ (p1bvw π s l η yp) :=
  (p1bvE_pt zi ε p).trans (H.hex yp).symm

lemma p1bvW_pt : p1bvW π zi ε qp = p1bvw π s l η yp := by
  change (π.N l).ψ (p1bvE zi ε qp) = _
  rw [p1bvE_pt' H, (π.N l).left]

variable (hdom : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Dom zi)
include hdom

lemma p1bvP_pt (u : E3) : p1bvMP π zi ε qp u =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvP' π s l η ξ yp u) := by
  change p1btaGm jStd zi (p1bvXc zi ε qp) (p1bvAmb _ (l, (p1bvW π zi ε qp : E3)) u) = _
  rw [p1bvW_pt H]
  exact p1bta_Gm_apply jStd zi ξ hdom _

lemma p1bvPi_pt (v : E2) : p1bvPi π zi ε qp v = incD (p1bvw π s l η yp)
    (p1bu1NLi (π.a l) s η (π.N l) ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v)) := by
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
  rw [h1, p1bv_amb_ψ, p1bvE_pt' H, (π.N l).left]
  rfl

theorem p1bvG1_pt (u : E3) : p1bvG1 π s zi ε qp u =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvL1 π s l η ξ yp u) := by
  change (1 + p1bu1Chi (p1bvZ π s zi ε qp)) • p1bvMP π zi ε qp (p1bvMm (p1lCen (p1bvZ π s zi ε qp))
    (p1bvZ π s zi ε qp) (p1bvW π zi ε qp) u) = _
  rw [p1bvP_pt H zi ε p hdom, p1bvZ_pt H, p1bvW_pt H]
  exact (map_smul (tangentCoordChange 𝓘(ℝ, E2) yp zi yp) _ _).symm

theorem p1bvG2_pt (v : E2) : p1bvG2 π s zi ε qp v =
    tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bvL2 π s l η ξ yp v) := by
  change p1bu1Chi (p1bvZ π s zi ε qp) • p1bvMP π zi ε qp (fderiv ℝ (s2Inc (pt 2))
    (p1bt9fR (pt 2) (p1bvW π zi ε qp)) v) = _
  rw [p1bvP_pt H zi ε p hdom, p1bvZ_pt H, p1bvW_pt H]
  refine Eq.trans ?_ (map_smul (tangentCoordChange 𝓘(ℝ, E2) yp zi yp)
    (p1bu1Chi (p1bvz π s l yp)) (p1bu1NL (π.a l) s η (π.N l) ξ yp
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvw π s l η yp) (p1bvw π s l η yp) v))).symm
  by_cases hz : p1bu1Chi (p1bvz π s l yp) = 0
  · rw [hz, zero_smul, zero_smul]
  · have hw : p1bvw π s l η yp ∈ (φp).source :=
      p1bu1G_source η (by linarith [p1bu1Chi_ht hz])
    rw [p1bt9fR, retr_coe, fderiv_s2Inc, (φp).left_inv hw]
    exact congrArg (fun x => p1bu1Chi (p1bvz π s l yp) • tangentCoordChange 𝓘(ℝ, E2) yp zi yp x)
      (p1bvP'_incD H yp _)

theorem p1bvH1_pt (v : E2) : p1bvH1 π s zi ε qp v =
    p1bvK1 π s l η ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v) := by
  change (1 - p1bu1Chi (p1bvZ π s zi ε qp) ^ 2) • p1bvMm (p1lCen (p1bvZ π s zi ε qp))
    (p1bvW π zi ε qp) (p1bvZ π s zi ε qp) (p1bvPi π zi ε qp v) = _
  rw [p1bvPi_pt H zi ε p hdom, p1bvZ_pt H, p1bvW_pt H]
  exact (p1bvK1_eq H _ _).symm

theorem p1bvH2_pt (v : E2) : p1bvH2 π s zi ε qp v =
    p1bvK2 π s l η ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v) := by
  change (1 - (1 - p1bu1Chi (p1bvZ π s zi ε qp) ^ 2) ^ 2) • fderiv ℝ (p1bt9fR (pt 2))
    (p1bvW π zi ε qp : E3) (p1bvPi π zi ε qp v) = _
  rw [p1bvPi_pt H zi ε p hdom, p1bvZ_pt H, p1bvW_pt H]
  by_cases hz : p1bu1Chi (p1bvz π s l yp) = 0
  · have h0 : 1 - (1 - p1bu1Chi (p1bvz π s l yp) ^ 2) ^ 2 = 0 := by rw [hz]; norm_num
    change _ = (1 - (1 - p1bu1Chi (p1bvz π s l yp) ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
      (p1bvw π s l η yp) (pt 2 : S2) (p1bvw π s l η yp) (p1bu1NLi (π.a l) s η (π.N l) ξ yp _)
    rw [h0, zero_smul, zero_smul]
  · have hw : p1bvw π s l η yp ∈ (φp).source :=
      p1bu1G_source η (by linarith [p1bu1Chi_ht hz])
    rw [p1bt9_fderiv_fR (pt 2) _ hw, retrD_incD]
    rfl

omit hdom in
/-- **The coefficients are defined at the data of the base.** -/
theorem p1bvGood_pt (hsm : π.SmAt l) (hxc : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Good jStd zi) :
    P1BvGood π s zi ε qp := by
  refine ⟨hsm, hxc, ?_, ?_⟩
  · rw [p1bvW_pt H, p1bvZ_pt H]
    exact p1bv_w_source H.ha _
  · rw [p1bvW_pt H, p1bvZ_pt H]
    rcases lt_or_ge (p1nsHt (p1bvz π s l yp)) (21 / 25) with h | h
    · exact Or.inr h
    · exact Or.inl (p1bu1G_source η (by linarith))

end Read

end Vals

/-! ## 3. The coefficients -/

section Coefs

variable {d : ℕ} {π : P1BvPar d} {s : Fin 3} {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- One family of matrices gives coefficients. -/
lemma p1bv_exists_coef1 {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] (hA : DiscsInCharts A) {ξ₀ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ₀) {l₀ : Fin d → ℝ} (h0 : l₀ ≠ 0)
    (hsm : ∀ᶠ l in 𝓝 l₀, π.SmAt l)
    (f : S2 → ℝ → P1BvArg d → E' →L[ℝ] E'')
    (hf : ∀ zi ε q, P1BvGood π s zi ε q → ContDiffAt ℝ ∞ (f zi ε) q)
    (hgood : ∀ i, ∀ p ∈ closedDisc, P1BvGood π s (A.center i) (A.ε i)
      (p1bvPt l₀ ξ₀ (A.center i) (A.ε i) p)) :
    ∃ (g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')) (ε : ℝ), 0 < ε ∧
      ∀ i, ∀ p ∈ closedDisc, ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε →
          P1BvGood π s (A.center i) (A.ε i) (p1bvPt l ξ (A.center i) (A.ε i) p) ∧
          ∀ k m, g.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (f (A.center i) (A.ε i) (p1bvPt l ξ (A.center i) (A.ε i) p)
              (Module.finBasis ℝ E' m)) := by
  obtain ⟨g, ε, hε, hg⟩ := p1bv_exists_coef (E' := E') (E'' := E'') hA hc h0
    (f := fun i => f (A.center i) (A.ε i))
    (Ω := fun i => {q | ∀ᶠ q' in 𝓝 q, P1BvGood π s (A.center i) (A.ε i) q'})
    (fun i => isOpen_iff_mem_nhds.2 fun q hq => eventually_eventually_nhds.2 hq)
    (fun i q hq => (hf _ _ _ (Filter.Eventually.self_of_nhds hq)).contDiffWithinAt)
    (fun i p hp => p1bv_good_nhds hsm (hgood i p hp))
  exact ⟨g, ε, hε, fun i p hp l ξ hl hξ => ⟨(hg i p hp l _ hl hξ).1.self_of_nhds,
    (hg i p hp l _ hl hξ).2⟩⟩

/-- **The four coefficients of the fibre map.** -/
theorem p1bv_exists_coefs (hA : DiscsInCharts A) {ξ₀ : Section E2 sphere3}
    (hc : IsContSection ncMU ξ₀) {l₀ : Fin d → ℝ} (h0 : l₀ ≠ 0)
    (hsm : ∀ᶠ l in 𝓝 l₀, π.SmAt l) {η₀ : Section E2 twoSpheres}
    (H₀ : P1Bu1Base (π.a l₀) s η₀ (π.N l₀) ξ₀)
    (hxc : ∀ i, ∀ p ∈ closedDisc, (p1bvPl (A.center i) (A.ε i) p, p1bvRd A ξ₀ i p) ∈
      s2Good jStd (A.center i)) :
    ∃ (g₁ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E3))
      (g₂ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E2))
      (h₁ : P1Bu1Coef A d (Module.finrank ℝ E3) (Module.finrank ℝ E2))
      (h₂ : P1Bu1Coef A d (Module.finrank ℝ E2) (Module.finrank ℝ E2)) (ε : ℝ), 0 < ε ∧
      ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3) (η : Section E2 twoSpheres),
        P1Bu1Base (π.a l) s η (π.N l) ξ → ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1bvRd A ξ i p - p1bvRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc,
          (∀ k m, g₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (p1bvL1 π s l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
                (Module.finBasis ℝ E3 m)))) ∧
          (∀ k m, g₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (A.center i) (sphere3.discPt (A.center i) (A.ε i) p : S2)
              (p1bvL2 π s l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
                (Module.finBasis ℝ E2 m)))) ∧
          (∀ k m, h₁.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1bvK1 π s l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
              (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
                (sphere3.discPt (A.center i) (A.ε i) p : S2)
                (sphere3.discPt (A.center i) (A.ε i) p : S2) (Module.finBasis ℝ E2 m)))) ∧
          (∀ k m, h₂.g i k m (p1bvCoord p l (p1bvRd A ξ i p)) =
            crd k (p1bvK2 π s l η ξ (sphere3.discPt (A.center i) (A.ε i) p)
              (tangentCoordChange 𝓘(ℝ, E2) (A.center i)
                (sphere3.discPt (A.center i) (A.ε i) p : S2)
                (sphere3.discPt (A.center i) (A.ε i) p : S2) (Module.finBasis ℝ E2 m)))) := by
  have hgood : ∀ i, ∀ p ∈ closedDisc, P1BvGood π s (A.center i) (A.ε i)
      (p1bvPt l₀ ξ₀ (A.center i) (A.ε i) p) := fun i p hp =>
    p1bvGood_pt H₀ _ _ p hsm.self_of_nhds (hxc i p hp)
  obtain ⟨g₁, e₁, he₁, H₁⟩ := p1bv_exists_coef1 hA hc h0 hsm (p1bvG1 π s)
    (fun _ _ _ h => p1bvG1_smooth h) hgood
  obtain ⟨g₂, e₂, he₂, H₂⟩ := p1bv_exists_coef1 hA hc h0 hsm (p1bvG2 π s)
    (fun _ _ _ h => p1bvG2_smooth h) hgood
  obtain ⟨g₃, e₃, he₃, H₃⟩ := p1bv_exists_coef1 hA hc h0 hsm (p1bvH1 π s)
    (fun _ _ _ h => p1bvH1_smooth h) hgood
  obtain ⟨g₄, e₄, he₄, H₄⟩ := p1bv_exists_coef1 hA hc h0 hsm (p1bvH2 π s)
    (fun _ _ _ h => p1bvH2_smooth h) hgood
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
  exact ⟨fun k m => (k₁.2 k m).trans (congrArg (crd k) (p1bvG1_pt H _ _ p hdom _)),
    fun k m => (k₂.2 k m).trans (congrArg (crd k) (p1bvG2_pt H _ _ p hdom _)),
    fun k m => (k₃.2 k m).trans (congrArg (crd k) (p1bvH1_pt H _ _ p hdom _)),
    fun k m => (k₄.2 k m).trans (congrArg (crd k) (p1bvH2_pt H _ _ p hdom _))⟩

end Coefs

/-! ## 4. The two decompositions -/

section Dec

variable {d : ℕ} {π : P1BvPar d} {s : Fin 3} {l : Fin d → ℝ} {η : Section E2 twoSpheres}
  {ξ : Section E2 sphere3}

/-- `L · ζ` for `L(y) : E' → E''`. -/
def p1bvMl {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup E'']
    [InnerProductSpace ℝ E''] (L : S2 → E' →L[ℝ] E'') (ζ : Form E' sphere3) : Form E'' sphere3 :=
  fun y : S2 => (L y).comp (ζ y)

/-- **`NA F = L₁ · Θ_a^*(T ι (1 - χ) F₁) + L₂ · Hat(Q F)`.** -/
theorem p1bvNA_eq (H : P1Bu1Base (π.a l) s η (π.N l) ξ) (F : Form E2 twoSpheres) :
    p1bu1NA H F = p1bvMl (p1bvL1 π s l η ξ) (zwPull (p1nsTh s (π.a l))
        (p1bvMl incD (zwM (fun z => 1 - p1bu1Chi z) (zwSide Sum.inl F)))) +
      p1bvMl (p1bvL2 π s l η ξ) (p1bu1Hat s (π.a l) ((p1bu1TrN H.ha η H.hU).Q F)) := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  set z := p1bvz π s l y with hz
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s (π.a l)) y v
  have h1 := p1bvL1_incD H y (F (Sum.inl z) v')
  have e1 : p1bu1NA H F y v = p1bu1NL (π.a l) s η (π.N l) ξ y
      (p1bu1FA (p1bu1TrN H.ha η H.hU) s F y v) := rfl
  rw [e1, p1bu1FA_eq]
  change p1bu1NL (π.a l) s η (π.N l) ξ y ((1 - p1bu1Chi z ^ 2) • p1bu1M η z (F (Sum.inl z) v') +
      p1bu1Chi z • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bvw π s l η y) (p1bvw π s l η y)
        (p1bu1Hat s (π.a l) ((p1bu1TrN H.ha η H.hU).Q F) y v)) =
    p1bvL1 π s l η ξ y (incD z ((1 - p1bu1Chi z) • F (Sum.inl z) v')) +
      p1bu1Chi z • p1bu1NL (π.a l) s η (π.N l) ξ y (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (p1bvw π s l η y) (p1bvw π s l η y)
          (p1bu1Hat s (π.a l) ((p1bu1TrN H.ha η H.hU).Q F) y v))
  rw [map_add, map_smul, map_smul, map_smul, map_smul, ← h1]

/-- **`NB ϖ = U Spl(K₂ ϖ) + ((1 - χ²) T retr (Θ_a⁻¹)^*(K₁ ϖ), 0)`.** -/
theorem p1bvNB_eq (H : P1Bu1Base (π.a l) s η (π.N l) ξ) (ϖ : Form E2 sphere3) :
    p1bu1NB H ϖ = (p1bu1TrN H.ha η H.hU).U
        (p1bu1Spl s (π.a l) (p1bvMl (p1bvK2 π s l η ξ) ϖ)) +
      p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1bvMl retrD
        (zwPull (p1nseThi s (π.a l)) (p1bvMl (p1bvK1 π s l η ξ) ϖ)))) := by
  have hT : ∀ z : S2, p1nsTh s (π.a l) (p1nseThi s (π.a l) z) = z := p1nsTh_p1nseThi s (π.a l)
  have e2 : (p1bu1TrN H.ha η H.hU).R₂ (zwPull (p1nseThi s (π.a l))
      (p1bu1Mz (p1bu1NLi (π.a l) s η (π.N l) ξ) ϖ)) =
      zwPull (p1nseThi s (π.a l)) (p1bvMl (p1bvK2 π s l η ξ) ϖ) := by
    refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
    set y : S2 := p1nseThi s (π.a l) z with hy
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nseThi s (π.a l)) z v
    change (1 - (1 - p1bu1Chi z ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
      (p1bu1G (π.a l) η z) (pt 2 : S2) (p1bu1G (π.a l) η z)
        (p1bu1NLi (π.a l) s η (π.N l) ξ y (ϖ y v')) =
      (1 - (1 - p1bu1Chi (p1nsTh s (π.a l) y) ^ 2) ^ 2) • tangentCoordChange 𝓘(ℝ, E2)
        (p1bu1G (π.a l) η (p1nsTh s (π.a l) y)) (pt 2 : S2)
          (p1bu1G (π.a l) η (p1nsTh s (π.a l) y)) (p1bu1NLi (π.a l) s η (π.N l) ξ y (ϖ y v'))
    rw [hy, hT z]
  have e1 : (p1bu1TrN H.ha η H.hU).R₁ (zwPull (p1nseThi s (π.a l))
      (p1bu1Mz (p1bu1NLi (π.a l) s η (π.N l) ξ) ϖ)) =
      p1bvMl retrD (zwPull (p1nseThi s (π.a l)) (p1bvMl (p1bvK1 π s l η ξ) ϖ)) := by
    refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
    set y : S2 := p1nseThi s (π.a l) z with hy
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nseThi s (π.a l)) z v
    change (1 - p1bu1Chi z ^ 2) • Ring.inverse (p1bu1M η z)
        (p1bu1NLi (π.a l) s η (π.N l) ξ y (ϖ y v')) =
      retrD z ((1 - p1bu1Chi (p1nsTh s (π.a l) y) ^ 2) • incD (p1nsTh s (π.a l) y)
        (Ring.inverse (p1bu1M η (p1nsTh s (π.a l) y))
          (p1bu1NLi (π.a l) s η (π.N l) ξ y (ϖ y v'))))
    rw [hy, hT z, map_smul, retrD_incD]
  change (p1bu1TrN H.ha η H.hU).U (p1bu1Cut (π.a l) ((p1bu1TrN H.ha η H.hU).R₂ _)) +
    p1bu1Ext true (zwM (fun z => 1 - p1bu1Chi z ^ 2) ((p1bu1TrN H.ha η H.hU).R₁ _)) = _
  rw [e1, e2, ← p1bu1Spl_eq_cut]

end Dec

end GWMemoir
