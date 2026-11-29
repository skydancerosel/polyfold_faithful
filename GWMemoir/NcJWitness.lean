import GWMemoir.NcJProps

/-!
# Witnesses for the class `NcJData`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for the section of `GWMemoir.NcJProps`.

## A hyperbolic witness on `ℝ²`

`ncJ_hyp`: `E = ℝ²`, `J₀(x, y) = (-y, x)`, `Φ(t) = diag(eᵗ, e⁻ᵗ)`, `λ(x, y) = x`, so

  `J(x, y) = Φ(x) J₀ Φ(x)⁻¹`,  `J(x, y)(a, b) = (-e^{2x} b, e^{-2x} a)`,

and `Γ(t) = ½ diag(1 + e^{2t}, 1 + e^{-2t})` is invertible for every `t`.  `J` is not constant
(`ncJ_hyp_J_ne`), and it is not constant along the centre `u(y) = y₀ e₀` (`ncJ_witU`), which is
smooth and not constant (`ncJ_hyp_J_witU_ne`).

**`ncJ_witness`**: for this `J` and this centre there are an atlas and gluing data, and for them
and `δ_n = n + 1` the linearization of `f_u` at every smooth point is sc-Fredholm of index `2`,
and Propositions 4.7, 4.23, 4.25 and 4.8 hold in memoir form for the block representative of
`f_u` on the sc-spaces at `u`.

## The structure `jR4` is in the class

`ncJ_jR4`: `E = ℝ⁴`, `J₀ = J(0)`, `Φ(a) = 1 + aN`, `λ = e₂*`; `ncJ_jR4_acs`: its almost complex
structure is `jR4` of `GWMemoir.ComplexTransport`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Diagonal maps and the rotation of `ℝ²` -/

/-- The plane `ℝ²`, the target of the witness. -/
abbrev NcJR2 := EuclideanSpace ℝ (Fin 2)

/-- `diag(a, b)` on `ℝ²`. -/
def ncJ_diag (a b : ℝ) : NcJR2 →L[ℝ] NcJR2 :=
  a • (EuclideanSpace.proj (0 : Fin 2) : NcJR2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    b • (EuclideanSpace.proj (1 : Fin 2) : NcJR2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

lemma ncJ_diag_apply (a b : ℝ) (x : NcJR2) (i : Fin 2) :
    ncJ_diag a b x i = (if i = 0 then a else b) * x i := by
  fin_cases i <;> simp [ncJ_diag]

/-- The rotation `(x, y) ↦ (-y, x)`. -/
def ncJ_rot : NcJR2 →L[ℝ] NcJR2 :=
  (EuclideanSpace.proj (0 : Fin 2) : NcJR2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (1 : Fin 2) : NcJR2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

lemma ncJ_rot_apply (x : NcJR2) (i : Fin 2) : ncJ_rot x i = if i = 0 then -x 1 else x 0 := by
  fin_cases i <;> simp [ncJ_rot]

lemma ncJ_diag_comp (a b c d : ℝ) :
    ncJ_diag a b ∘L ncJ_diag c d = ncJ_diag (a * c) (b * d) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, ncJ_diag_apply]
  split_ifs <;> ring

lemma ncJ_diag_one : ncJ_diag 1 1 = ContinuousLinearMap.id ℝ NcJR2 := by
  ext x i
  simp [ncJ_diag_apply]

lemma ncJ_isUnit_diag {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : IsUnit (ncJ_diag a b) :=
  ⟨⟨ncJ_diag a b, ncJ_diag a⁻¹ b⁻¹,
    by rw [ContinuousLinearMap.mul_def, ncJ_diag_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb,
      ncJ_diag_one, ContinuousLinearMap.one_def],
    by rw [ContinuousLinearMap.mul_def, ncJ_diag_comp, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
      ncJ_diag_one, ContinuousLinearMap.one_def]⟩, rfl⟩

lemma contDiff_ncJ_diag {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun t => ncJ_diag (a t) (b t) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)

lemma ncJ_exp_neg_mul (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma ncJ_exp_mul_neg (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-! ## 2. The hyperbolic witness -/

/-- **The witness on `ℝ²`**: `J₀` the rotation, `Φ(t) = diag(eᵗ, e⁻ᵗ)`, `λ = e₀*`. -/
def ncJ_hyp : NcJData NcJR2 where
  J0 := ncJ_rot
  J0_sq := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, PiLp.neg_apply, ncJ_rot_apply]
    fin_cases i <;> simp
  Phi t := ncJ_diag (Real.exp t) (Real.exp (-t))
  PhiInv t := ncJ_diag (Real.exp (-t)) (Real.exp t)
  contDiff_Phi := contDiff_ncJ_diag Real.contDiff_exp (Real.contDiff_exp.comp contDiff_neg)
  contDiff_PhiInv := contDiff_ncJ_diag (Real.contDiff_exp.comp contDiff_neg) Real.contDiff_exp
  PhiInv_Phi a := by
    rw [ncJ_diag_comp, ncJ_exp_neg_mul, ncJ_exp_mul_neg, ncJ_diag_one]
  Phi_PhiInv a := by
    rw [ncJ_diag_comp, ncJ_exp_neg_mul, ncJ_exp_mul_neg, ncJ_diag_one]
  Phi_add a t := by
    rw [ncJ_diag_comp, ← Real.exp_add, ← Real.exp_add, neg_add]
  lam := EuclideanSpace.proj (0 : Fin 2)
  isUnit_gam t := by
    have e : (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ NcJR2 -
        (ncJ_diag (Real.exp t) (Real.exp (-t)) ∘L ncJ_rot ∘L
          ncJ_diag (Real.exp (-t)) (Real.exp t)) ∘L ncJ_rot) =
        ncJ_diag ((1 + Real.exp t * Real.exp t) / 2)
          ((1 + Real.exp (-t) * Real.exp (-t)) / 2) := by
      ext x i
      simp only [smul_apply, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, ncJ_diag_apply, ncJ_rot_apply]
      fin_cases i <;> simp <;> ring
    rw [e]
    exact ncJ_isUnit_diag (by positivity) (by positivity)

lemma ncJ_hyp_lam (w : NcJR2) : ncJ_hyp.lam w = w 0 := rfl

/-- `J_a e₁ = -e^{2a} e₀`, read in the coordinate `0`. -/
lemma ncJ_hyp_Jt_apply (a : ℝ) :
    ncJ_hyp.Jt a (EuclideanSpace.single 1 1) 0 = -(Real.exp a * Real.exp a) := by
  change ncJ_diag (Real.exp a) (Real.exp (-a)) (ncJ_rot (ncJ_diag (Real.exp (-a)) (Real.exp a)
    (EuclideanSpace.single 1 1))) 0 = _
  simp [ncJ_diag_apply, ncJ_rot_apply]

lemma ncJ_hyp_Jt_ne {a b : ℝ} (h : a ≠ b) : ncJ_hyp.Jt a ≠ ncJ_hyp.Jt b := by
  intro e
  have h1 := congrArg (fun L : NcJR2 →L[ℝ] NcJR2 => L (EuclideanSpace.single 1 1) 0) e
  simp only [ncJ_hyp_Jt_apply, neg_inj, ← Real.exp_add] at h1
  exact h (by linarith [Real.exp_injective h1])

/-- **The almost complex structure of the witness is not constant.** -/
theorem ncJ_hyp_J_ne : ncJ_hyp.acs.J 0 ≠ ncJ_hyp.acs.J (EuclideanSpace.single 0 1) := by
  rw [NcJData.acs_J, NcJData.acs_J, ncJ_hyp_lam, ncJ_hyp_lam]
  exact ncJ_hyp_Jt_ne (by simp)

/-- **The witness centre** `u(y) = y₀ e₀`. -/
def ncJ_witU (y : sphere3.S) : NcJR2 := vcG y • EuclideanSpace.single 0 1

theorem contMDiff_ncJ_witU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ ncJ_witU :=
  contMDiff_vcG.smul contMDiff_const

lemma ncJ_witU_lam (y : sphere3.S) : ncJ_hyp.lam (ncJ_witU y) = vcG y := by
  simp [ncJ_hyp_lam, ncJ_witU]

lemma ncJ_vcG_pt0 : vcG (show sphere3.S from pt 0) = 1 := by
  change (pt 0 : E3) 0 = 1
  simp [pt]

lemma ncJ_vcG_pt1 : vcG (show sphere3.S from pt 1) = 0 := by
  change (pt 1 : E3) 0 = 0
  simp [pt]

/-- **The centre is not constant.** -/
theorem ncJ_witU_ne : ncJ_witU (show sphere3.S from pt 0) ≠ ncJ_witU (show sphere3.S from pt 1)
    := by
  intro e
  have := congrArg ncJ_hyp.lam e
  rw [ncJ_witU_lam, ncJ_witU_lam, ncJ_vcG_pt0, ncJ_vcG_pt1] at this
  exact one_ne_zero this

/-- **`J` is not constant along the centre**: `J(u(p₀)) ≠ J(u(p₁))`. -/
theorem ncJ_hyp_J_witU_ne :
    ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
      ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 1)) := by
  rw [NcJData.acs_J, NcJData.acs_J, ncJ_witU_lam, ncJ_witU_lam, ncJ_vcG_pt0, ncJ_vcG_pt1]
  exact ncJ_hyp_Jt_ne one_ne_zero

lemma ncJ_finrank_R2 : Module.finrank ℝ NcJR2 = 2 := finrank_euclideanSpace_fin

/-- **Witness**: for the hyperbolic `J` on `ℝ²` and the centre `u(y) = y₀ e₀` (along which `J`
is not constant), an atlas and gluing data exist, and for them and `δ_n = n + 1` the section
`f_u` is sc-smooth, its linearization at every smooth point is sc-Fredholm of index `2`, and
Propositions 4.7, 4.23, 4.25 and 4.8 hold in memoir form on the sc-spaces at `u`. -/
theorem ncJ_witness :
    ∃ (A : SectionAtlas (E := NcJR2) sphere3 (fun _ => (0 : NcJR2))) (G : GlueData A),
      ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
        ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 1)) ∧
      (∀ (x : (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
        (hx : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1)
        (hs : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
        IsScFredholm (derivOpAt (ncJ_hyp.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) ∧
          scIndex (derivOpAt (ncJ_hyp.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) = 2) ∧
      Prop_4_7 univ (ncJ_hyp.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) ∧
      Prop_4_23 univ (ncJ_hyp.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ (ncJ_hyp.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) ∧
      Prop_4_25 univ (ncJ_hyp.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ ∧
      Prop_4_8 univ (ncJ_hyp.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := NcJR2) (0 : NcJR2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, ncJ_hyp_J_witU_ne, fun x hx hs => ?_, ncJ_hyp.prop_4_7_uFu G _ _ _ _,
    ncJ_hyp.prop_4_23_uFu G _ _ _ _ ncFull_δ_pos, ncJ_hyp.prop_4_25_uFu G _ _ _ _,
    ncJ_hyp.prop_4_8_uFu G _ _ _ _ ncFull_δ_pos⟩
  obtain ⟨h1, h2, -⟩ :=
    ncJ_hyp.derivOpAt_uFu_isScFredholm G _ _ _ contMDiff_ncJ_witU ncFull_δ_pos hx hs
  rw [ncJ_finrank_R2] at h2
  exact ⟨h1, by exact_mod_cast h2⟩

/-! ## 3. `jR4` is in the class -/

/-- **`jR4` as a member of the class**: `J₀ = J(0)`, `Φ(a) = 1 + aN`, `λ = e₂*`. -/
def ncJ_jR4 : NcJData Euc4 where
  J0 := jmat 0
  J0_sq := by
    have h := jR4.sq 0
    rwa [jR4_J_zero] at h
  Phi := ncMap_Phi
  PhiInv := ncMap_PhiInv
  contDiff_Phi := contDiff_const.add (contDiff_id.smul contDiff_const)
  contDiff_PhiInv := contDiff_const.sub (contDiff_id.smul contDiff_const)
  PhiInv_Phi := ncMap_PhiInv_Phi
  Phi_PhiInv := ncMap_Phi_PhiInv
  Phi_add a t := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ncMap_Phi_apply]
    fin_cases i <;> simp <;> ring
  lam := pr4 2
  isUnit_gam t := by
    have e : (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Euc4 -
        (ncMap_Phi t ∘L jmat 0 ∘L ncMap_PhiInv t) ∘L jmat 0) =
        gammaFlat jR4 (EuclideanSpace.single 2 t) 0 := by
      have h := ncMap_jmat_conj t 0
      rw [add_zero] at h
      rw [← h]
      simp only [gammaFlat, complexPart, jR4_J_apply, ContinuousLinearMap.id_comp,
        PiLp.zero_apply, PiLp.single_apply, if_true]
    rw [e]
    exact ncMap_isUnit_gammaFlat _ _

/-- **The almost complex structure of `ncJ_jR4` is `jR4`.** -/
theorem ncJ_jR4_acs (w : Euc4) : ncJ_jR4.acs.J w = jR4.J w := by
  rw [NcJData.acs_J, jR4_J_apply]
  have h := ncMap_jmat_conj (w 2) 0
  rw [add_zero] at h
  exact h.symm

end GWMemoir
