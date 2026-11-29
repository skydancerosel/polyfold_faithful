import GWMemoir.NcAnyProps
import GWMemoir.NcJWitness

/-!
# Witnesses for `NcAnyData` outside the class `NcJData`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.8 (p. 104),
4.23 (p. 118) and 4.25 (p. 121), for the section of `GWMemoir.NcAnyProps`.

## A family

For `D : NcJData E` and any smooth `ρ : E → ℝ` (not necessarily linear),
`J(w) = Φ(ρ w) J₀ Φ(ρ w)⁻¹` is a smooth almost complex structure (`NcJData.acsOf`) whose transport
`Γ(w, u) = Φ(ρ u) Γ(ρ w − ρ u) Φ(ρ u)⁻¹` is invertible for all `w, u`
(`NcJData.isUnit_gammaFlat_acsOf`), so it gives `NcJData.ncAnyOf D hρ : NcAnyData E`.  The class
`NcJData` is the case `ρ = λ` linear.

## The witness on `ℝ²`

`ncAnyWit`: `D = ncJ_hyp` (`Φ(t) = diag(eᵗ, e⁻ᵗ)`, `J₀` the rotation) and `ρ(w) = ‖w‖²`:

  `J(w)(a, b) = (−e^{2‖w‖²} b, e^{−2‖w‖²} a)`.

* **`ncAnyWit_not_class`**: `J` is not the almost complex structure of any `D : NcJData ℝ²`
  (such a `J` is constant on the kernel of `λ`, a line; here `J(d) ≠ J(0)` for every `d ≠ 0`);
* `ncAnyWit_J_single_ne`: `J` varies along both coordinate axes;
* **`ncAny_witness`**: for the centre `u(y) = y₀ e₀` (along which `J` is not constant) there are
  an atlas and gluing data, and for them and `δ_n = n + 1` the section `f_u` is sc-smooth, its
  linearization at every smooth point is sc-Fredholm of index `2`, and Propositions 4.23, 4.25
  and 4.8 hold in memoir form on the sc-spaces at `u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)

/-- **`J(w) = Φ(ρ w) J₀ Φ(ρ w)⁻¹` for a smooth `ρ : E → ℝ`.** -/
def acsOf : AlmostComplexStructure E E where
  J w := D.Jt (ρ w)
  sq w := D.Jt_sq _
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact (D.contDiff_Jt.comp hρ).contMDiff.contMDiffAt

lemma acsOf_J (w : E) : (D.acsOf hρ).J w = D.Jt (ρ w) := rfl

/-- `Γ(w, u) = Φ(ρ u) Γ(ρ w − ρ u) Φ(ρ u)⁻¹`. -/
theorem gammaFlat_acsOf (w u : E) :
    gammaFlat (D.acsOf hρ) w u = D.Phi (ρ u) ∘L D.gam (ρ w - ρ u) ∘L D.PhiInv (ρ u) := by
  rw [← D.gam_add, show ρ u + (ρ w - ρ u) = ρ w by ring]
  simp only [gammaFlat, complexPart, acsOf_J, ContinuousLinearMap.id_comp]

/-- **`Γ(w, u)` is invertible for all `w, u`.** -/
theorem isUnit_gammaFlat_acsOf (w u : E) : IsUnit (gammaFlat (D.acsOf hρ) w u) := by
  rw [D.gammaFlat_acsOf hρ]
  refine ⟨⟨D.Phi (ρ u) ∘L D.gam (ρ w - ρ u) ∘L D.PhiInv (ρ u),
    D.Phi (ρ u) ∘L D.C (ρ w - ρ u) ∘L D.PhiInv (ρ u), ?_, ?_⟩, rfl⟩ <;>
  · ext1 x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply,
      C_gam_apply, gam_C_apply, Phi_PhiInv_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]

/-- **The member of `NcAnyData` with `J(w) = Φ(ρ w) J₀ Φ(ρ w)⁻¹`.** -/
def ncAnyOf : NcAnyData E := ⟨D.acsOf hρ, D.isUnit_gammaFlat_acsOf hρ⟩

end NcJData

/-! ## The witness on `ℝ²` -/

/-- **The witness**: `J(w) = Φ(‖w‖²) J₀ Φ(‖w‖²)⁻¹` on `ℝ²`, `Φ(t) = diag(eᵗ, e⁻ᵗ)`. -/
def ncAnyWit : NcAnyData NcJR2 := ncJ_hyp.ncAnyOf (contDiff_norm_sq ℝ)

lemma ncAnyWit_J (w : NcJR2) : ncAnyWit.acs.J w = ncJ_hyp.Jt (‖w‖ ^ 2) := rfl

lemma ncAnyWit_J_ne_zero {d : NcJR2} (hd : d ≠ 0) : ncAnyWit.acs.J d ≠ ncAnyWit.acs.J 0 := by
  rw [ncAnyWit_J, ncAnyWit_J, norm_zero]
  have h : 0 < ‖d‖ ^ 2 := by positivity
  exact ncJ_hyp_Jt_ne (by simpa using h.ne')

/-- **`J` varies along both coordinate axes**: `J(e_i) ≠ J(0)` for `i = 0, 1`. -/
theorem ncAnyWit_J_single_ne (i : Fin 2) :
    ncAnyWit.acs.J (EuclideanSpace.single i 1) ≠ ncAnyWit.acs.J 0 :=
  ncAnyWit_J_ne_zero (by simp)

/-- **The witness is not in the class `NcJData`**: no `D : NcJData ℝ²` has `D.acs.J = J`.  For
such `D`, `J(d) = Φ(0) J₀ Φ(0)⁻¹ = J(0)` for `d ≠ 0` in the kernel of `λ`. -/
theorem ncAnyWit_not_class (D : NcJData NcJR2) : D.acs.J ≠ ncAnyWit.acs.J := by
  intro h
  have hker : LinearMap.ker (D.lam : NcJR2 →ₗ[ℝ] ℝ) ≠ ⊥ := by
    intro hb
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hb)
    rw [ncJ_finrank_R2, Module.finrank_self] at this
    omega
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hl : D.lam d = 0 := hd
  have h1 : D.acs.J d = D.acs.J 0 := by
    rw [NcJData.acs_J, NcJData.acs_J, hl, map_zero]
  rw [h] at h1
  exact ncAnyWit_J_ne_zero hd0 h1

/-- `J` is not constant along the centre `u(y) = y₀ e₀`. -/
theorem ncAnyWit_J_witU_ne :
    ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
      ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 1)) := by
  have e1 : ncJ_witU (show sphere3.S from pt 1) = 0 := by
    simp [ncJ_witU, ncJ_vcG_pt1]
  have e0 : ncJ_witU (show sphere3.S from pt 0) ≠ 0 := by
    simp [ncJ_witU, ncJ_vcG_pt0]
  rw [e1]
  exact ncAnyWit_J_ne_zero e0

/-- **Witness**: for the `J` of `ncAnyWit` (outside the class `NcJData`) and the centre
`u(y) = y₀ e₀` (along which `J` is not constant), an atlas and gluing data exist, and for them
and `δ_n = n + 1` the section `f_u` is sc-smooth, its linearization at every smooth point is
sc-Fredholm of index `2`, and Propositions 4.23, 4.25 and 4.8 hold in memoir form on the
sc-spaces at `u`. -/
theorem ncAny_witness :
    ∃ (A : SectionAtlas (E := NcJR2) sphere3 (fun _ => (0 : NcJR2))) (G : GlueData A),
      (∀ D : NcJData NcJR2, D.acs.J ≠ ncAnyWit.acs.J) ∧
      ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
        ncAnyWit.acs.J (ncJ_witU (show sphere3.S from pt 1)) ∧
      IsScSmooth univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) ∧
      (∀ (x : (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
        (hx : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1)
        (hs : x ∈ (ncJ_secSc ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
        IsScFredholm (derivOpAt (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) ∧
          scIndex (derivOpAt (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) hx hs) = 2) ∧
      Prop_4_23 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ (ncAnyWit.isScSmooth_uFu G _ _ _ contMDiff_ncJ_witU) ∧
      Prop_4_25 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)
        ⊥ ⊤ ∧
      Prop_4_8 univ (ncAnyWit.uFu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := NcJR2) (0 : NcJR2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, ncAnyWit_not_class, ncAnyWit_J_witU_ne,
    ncAnyWit.isScSmooth_uFu G _ _ _ _, fun x hx hs => ?_,
    ncAnyWit.prop_4_23_uFu G _ _ _ _ ncFull_δ_pos, ncAnyWit.prop_4_25_uFu G _ _ _ _,
    ncAnyWit.prop_4_8_uFu G _ _ _ _ ncFull_δ_pos⟩
  obtain ⟨h1, h2, -⟩ :=
    ncAnyWit.derivOpAt_uFu_isScFredholm G _ _ _ contMDiff_ncJ_witU ncFull_δ_pos hx hs
  rw [ncJ_finrank_R2] at h2
  exact ⟨h1, by exact_mod_cast h2⟩

end GWMemoir
