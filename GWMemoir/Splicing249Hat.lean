import GWMemoir.Splicing249
import GWMemoir.ScSmoothHatAll

/-!
# Theorem 2.50: the hat splicing `Ŝ = (π̂, F, B_{1/2})`, its retraction and its splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.

> (2) The map `π̂ : B_{1/2} ⊕ F → F`, `(a, (ξ⁺, ξ⁻)) ↦ π̂_a(ξ⁺, ξ⁻)` is sc-smooth. Consequently,
> the triple `Ŝ = (π̂, F, B_{1/2})` is an sc-smooth splicing.

The memoir spells out the retraction and the splicing core only for `S = (π, E, B_{1/2})`
(p. 50); for `Ŝ` they are given by the general construction of p. 31, as for `S`
(`GWMemoir.Splicing249`).  Here `F_m = H^{2+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{2+m,δ_m}(ℝ⁻ × S¹)`
(`scFHat 2`) and `π̂_a` is the projection onto `ker ⊖̂_a` along `ker ⊕̂_a` (`piHatLvl` at level
`0`), with `π̂_0 = id`.  Theorem 2.50 (2) (`memoir_theorem_2_50_two`) holds for `0 ≤ δ_0`, so no
positivity of `δ_0` is assumed here.

* `spl249_hatSplicing`: `Ŝ = (π̂, F, B_{1/2})` as an `ScSplicing`.
* `memoir_splicing_2_50`: `Ŝ` is an sc-smooth splicing whose projections are the `π̂_a`.
* `memoir_retraction_2_50`: `r̂(a, ξ) = (a, π̂_a ξ)` is an sc-smooth retraction on
  `B_{1/2} ⊕ F`, and `r̂(B_{1/2} ⊕ F) = K^Ŝ`.
* `memoir_splicing_core_2_50`: `K^Ŝ = {(a, ξ) ∈ B_{1/2} × F | π̂_a ξ = ξ}` is an sc-smooth
  retract.
* `memoir_splicing_core_2_50_iff`: for `0 < |a| < 1/2`, `(a, ξ) ∈ K^Ŝ` iff `⊖̂_a ξ = 0`; the fibre
  over `a = 0` is all of `F` (`spl249_hat_zero_mem_core`).
* `memoir_splicing_2_50_witness`: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard
  cut-off.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

section Splicing250

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The family `a ↦ π̂_a` of bounded linear projections of `F₀`: `π̂_a` for `0 < |a| < 1/2`,
the identity otherwise. -/
def spl249_hatProj (a : ℂ) : (scFHat 2 δ h0 hmono) 0 →L[ℝ] (scFHat 2 δ h0 hmono) 0 :=
  if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
    piHatLvl 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) 0
  else ContinuousLinearMap.id ℝ _

lemma spl249_hatProj_apply (a : ℂ) (ξ : (scFHat 2 δ h0 hmono) 0) :
    spl249_hatProj δ h0 hmono hβ a ξ = piHatSc 2 δ h0 hmono hβ (a, ξ) := by
  simp only [spl249_hatProj, piHatSc]
  split_ifs <;> rfl

lemma spl249_hatProj_idem (a : ℂ) :
    (spl249_hatProj δ h0 hmono hβ a).comp (spl249_hatProj δ h0 hmono hβ a) =
      spl249_hatProj δ h0 hmono hβ a := by
  unfold spl249_hatProj
  split_ifs with hc
  · refine ContinuousLinearMap.ext fun ξ => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact piHatLvl_idem 2 δ h0 hmono hβ (two_le_glLength hc.1 hc.2) (glTwist a) 0 ξ
  · exact ContinuousLinearMap.id_comp _

/-- **Theorem 2.50 (2), second sentence** (Memoir p. 52): `Ŝ = (π̂, F, B_{1/2})` is an
sc-smooth splicing (Memoir p. 31). -/
def spl249_hatSplicing : ScSplicing (ScBanach.const ℂ) (scFHat 2 δ h0 hmono) univ where
  V := spl249_ball
  proj := spl249_hatProj δ h0 hmono hβ
  relOpen := spl249_relOpen_ball
  idem v _ := spl249_hatProj_idem δ h0 hmono hβ v
  isScSmooth := by
    have h := memoir_theorem_2_50_two δ h0 hmono hβ
    unfold MemoirTheorem250Two at h
    rw [spl249_ball_prod] at h
    have e : (fun p : ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) 0 =>
        spl249_hatProj δ h0 hmono hβ p.1 p.2) = piHatSc 2 δ h0 hmono hβ :=
      funext fun p => spl249_hatProj_apply δ h0 hmono hβ p.1 p.2
    rw [e]; exact h

/-- **Theorem 2.50 (2): `Ŝ = (π̂, F, B_{1/2})` is an sc-smooth splicing** (Memoir p. 52), whose
parameter set is `B_{1/2}` and whose projections are the `π̂_a`. -/
theorem memoir_splicing_2_50 :
    ∃ S : ScSplicing (ScBanach.const ℂ) (scFHat 2 δ h0 hmono) univ,
      S.V = {a | ‖a‖ < 1 / 2} ∧ ∀ a ξ, S.proj a ξ = piHatSc 2 δ h0 hmono hβ (a, ξ) :=
  ⟨spl249_hatSplicing δ h0 hmono hβ, rfl, spl249_hatProj_apply δ h0 hmono hβ⟩

/-- The splicing core `K^Ŝ = {(a, ξ) ∈ B_{1/2} × F | π̂_a ξ = ξ}`. -/
def spl249_hatCore : Set (((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) 0) :=
  {p | ‖p.1‖ < 1 / 2 ∧ piHatSc 2 δ h0 hmono hβ p = p.2}

lemma spl249_hatCore_eq :
    (spl249_hatSplicing δ h0 hmono hβ).core = spl249_hatCore δ h0 hmono hβ := by
  ext p
  change ‖p.1‖ < 1 / 2 ∧ spl249_hatProj δ h0 hmono hβ p.1 p.2 = p.2 ↔ _
  rw [spl249_hatProj_apply]
  rfl

/-- The retraction `r̂(a, ξ) = (a, π̂_a ξ)` of `B_{1/2} ⊕ F`. -/
def spl249_hatRetraction : ScRetraction ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) univ :=
  spl249_toUniv (spl249_hatSplicing δ h0 hmono hβ).retraction univ_prod_univ

/-- **The retraction of Theorem 2.50**: `r̂ : B_{1/2} ⊕ F → B_{1/2} ⊕ F`,
`r̂(a, ξ) = (a, π̂_a ξ)`, is an sc-smooth retraction (Definition 2.1.1 of the book), and
`r̂(B_{1/2} ⊕ F) = K^Ŝ`. -/
theorem memoir_retraction_2_50 :
    ∃ R : ScRetraction ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) univ,
      R.U = {p | ‖p.1‖ < 1 / 2} ∧ (∀ p, R p = (p.1, piHatSc 2 δ h0 hmono hβ p)) ∧
      (∀ p ∈ R.U, R (R p) = R p) ∧ R.retract = spl249_hatCore δ h0 hmono hβ := by
  refine ⟨spl249_hatRetraction δ h0 hmono hβ, spl249_ball_prod.symm,
    fun p => Prod.ext rfl (spl249_hatProj_apply δ h0 hmono hβ p.1 p.2),
    (spl249_hatRetraction δ h0 hmono hβ).idem, ?_⟩
  rw [spl249_hatRetraction, spl249_toUniv_retract, ScSplicing.retraction_retract,
    spl249_hatCore_eq]

/-- **The splicing core of Theorem 2.50 is an sc-smooth retract**: `K^Ŝ = r̂(B_{1/2} ⊕ F)` is an
sc-smooth retract of `ℂ ⊕ F` (Definition 2.1.3 of the book). -/
theorem memoir_splicing_core_2_50 :
    IsScRetract ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) univ
      (spl249_hatCore δ h0 hmono hβ) := by
  obtain ⟨R, -, -, -, hR⟩ := memoir_retraction_2_50 δ h0 hmono hβ
  exact ⟨R, hR⟩

/-- The fibre of `K^Ŝ` over `a = 0` is all of `F` (`π̂_0 = id`). -/
lemma spl249_hat_zero_mem_core (ξ : (scFHat 2 δ h0 hmono) 0) :
    ((0 : ℂ), ξ) ∈ spl249_hatCore δ h0 hmono hβ :=
  ⟨by simp, piHatSc_zero 2 δ h0 hmono hβ ξ⟩

/-- For `0 < |a| < 1/2`, `(a, ξ) ∈ K^Ŝ` iff `⊖̂_a ξ = 0`: the fibre of `K^Ŝ` over `a` is
`ker ⊖̂_a`. -/
theorem memoir_splicing_core_2_50_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (ξ : (scFHat 2 δ h0 hmono) 0) :
    (a, ξ) ∈ spl249_hatCore δ h0 hmono hβ ↔
      (PhiHat 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 ξ).2 = 0 := by
  have e : piHatSc 2 δ h0 hmono hβ (a, ξ) =
      piHatLvl 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 ξ := by
    simp only [piHatSc, dif_pos (And.intro ha0 ha)]
  change ‖a‖ < 1 / 2 ∧ piHatSc 2 δ h0 hmono hβ (a, ξ) = ξ ↔ _
  rw [e, ← piHatLvl_eq_self_iff 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 ξ]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

end Splicing250

/-- **Witness**: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard cut-off,
`Ŝ = (π̂, F, B_{1/2})` is an sc-smooth splicing, `r̂(a, ξ) = (a, π̂_a ξ)` an sc-smooth retraction
onto `K^Ŝ`, and `K^Ŝ` an sc-smooth retract containing `{0} × F`. -/
theorem memoir_splicing_2_50_witness {c : ℝ} (hc : 0 < c) :
    ∃ (h0 : 0 ≤ spl249_δ c 0) (hmono : StrictMono (spl249_δ c)),
      (∃ S : ScSplicing (ScBanach.const ℂ) (scFHat 2 (spl249_δ c) h0 hmono) univ,
        S.V = {a | ‖a‖ < 1 / 2} ∧
          ∀ a ξ, S.proj a ξ = piHatSc 2 (spl249_δ c) h0 hmono isCutoff_stdCutoff (a, ξ)) ∧
      (∃ R : ScRetraction ((ScBanach.const ℂ).prod (scFHat 2 (spl249_δ c) h0 hmono)) univ,
        R.U = {p | ‖p.1‖ < 1 / 2} ∧
          (∀ p, R p = (p.1, piHatSc 2 (spl249_δ c) h0 hmono isCutoff_stdCutoff p)) ∧
          R.retract = spl249_hatCore (spl249_δ c) h0 hmono isCutoff_stdCutoff) ∧
      IsScRetract ((ScBanach.const ℂ).prod (scFHat 2 (spl249_δ c) h0 hmono)) univ
        (spl249_hatCore (spl249_δ c) h0 hmono isCutoff_stdCutoff) ∧
      ∀ ξ, ((0 : ℂ), ξ) ∈ spl249_hatCore (spl249_δ c) h0 hmono isCutoff_stdCutoff := by
  have hδ := spl249_δ_pos hc
  have hmono := spl249_δ_mono hc
  refine ⟨hδ.le, hmono, memoir_splicing_2_50 _ _ _ _, ?_,
    memoir_splicing_core_2_50 _ _ _ _, spl249_hat_zero_mem_core _ _ _ _⟩
  obtain ⟨R, h1, h2, -, h4⟩ := memoir_retraction_2_50 _ hδ.le hmono isCutoff_stdCutoff
  exact ⟨R, h1, h2, h4⟩

end GWMemoir.Neck
