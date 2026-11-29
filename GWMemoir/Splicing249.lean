import GWMemoir.Splicing249Def
import GWMemoir.ScSmoothGlue249

/-!
# Theorem 2.49: the splicing `S = (π, E, B_{1/2})`, its retraction and its splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, p. 50.

> (2) The map `π : B_{1/2} ⊕ E → E`, `(a, (h⁺, h⁻)) ↦ π_a(h⁺, h⁻)` is sc-smooth. Consequently,
> the triple `S = (π, E, B_{1/2})` is an sc-smooth splicing.
>
> The splicing `S = (π, E, B_{1/2})` defines the splicing core `K^S` which is the set
> `K^S = {(a, (h⁺, h⁻)) ∈ B_{1/2} × E | π_a(h⁺, h⁻) = (h⁺, h⁻)}`. In view of Theorem 2.49, the
> map `r : B_{1/2} ⊕ E → B_{1/2} ⊕ E`, defined by `r(a, (h⁺, h⁻)) = (a, π_a(h⁺, h⁻))`, is an
> sc-retraction and the splicing core `K^S = r(B_{1/2} ⊕ E)` is the associated sc-smooth retract.

Here `E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` (`scPair`), `B_{1/2} ⊂ ℂ` the open
disk of radius `1/2` (a relatively open subset of the partial quadrant `ℂ` of `W = ℂ`), and `π_a`
the projection onto `ker ⊖_a` along `ker ⊕_a` (`piLvl` at level `0`), with `π_0 = id`.  The
splicing is the memoir's (`GWMemoir.ScSplicing`, p. 31); retraction and retract are the book's
(`Polyfold.ScRetraction`, `Polyfold.IsScRetract`, Definitions 2.1.1 and 2.1.3).

* `spl249_splicing`: `S = (π, E, B_{1/2})` as an `ScSplicing`, from `memoir_theorem_2_49_two`.
* `memoir_splicing_2_49`: `S` is an sc-smooth splicing whose projections are the `π_a`.
* `memoir_retraction_2_49`: `r(a, h) = (a, π_a h)` is an sc-smooth retraction on `B_{1/2} ⊕ E`,
  and `r(B_{1/2} ⊕ E) = K^S`.
* `memoir_splicing_core_2_49`: `K^S = r(B_{1/2} ⊕ E)` is an sc-smooth retract.
* `memoir_splicing_core_2_49_iff`: for `0 < |a| < 1/2`, `(a, h) ∈ K^S` iff `⊖_a h = 0`; the
  fibre over `a = 0` is all of `E` (`spl249_zero_mem_core`).
* `memoir_splicing_2_49_witness`: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard
  cut-off, all of this holds.

As in `memoir_theorem_2_49_two`, we assume `0 < δ_0` (the memoir does, p. 49).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

section Splicing249

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The disk `B_{1/2} ⊂ ℂ` of splicing parameters. -/
def spl249_ball : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < 1 / 2}

lemma spl249_relOpen_ball : IsRelOpenInQuadrant (ScBanach.const ℂ) univ spl249_ball :=
  ⟨isPartialQuadrant_univ _, spl249_ball, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma spl249_ball_prod {F : ScBanach} :
    {p : ((ScBanach.const ℂ).prod F) 0 | ‖p.1‖ < 1 / 2} = spl249_ball ×ˢ univ := by
  ext p; simp [spl249_ball]

/-- The family `a ↦ π_a` of bounded linear projections of `E₀`: `π_a` for `0 < |a| < 1/2`,
the identity otherwise. -/
def spl249_proj (a : ℂ) : (scPair δ h0 hmono) 0 →L[ℝ] (scPair δ h0 hmono) 0 :=
  if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
    piLvl δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) 0
  else ContinuousLinearMap.id ℝ _

lemma spl249_proj_apply (a : ℂ) (h : (scPair δ h0 hmono) 0) :
    spl249_proj δ h0 hmono hβ a h = piSc δ h0 hmono hβ (a, h) := by
  simp only [spl249_proj, piSc]
  split_ifs <;> rfl

lemma spl249_proj_idem (a : ℂ) :
    (spl249_proj δ h0 hmono hβ a).comp (spl249_proj δ h0 hmono hβ a) =
      spl249_proj δ h0 hmono hβ a := by
  unfold spl249_proj
  split_ifs with hc
  · refine ContinuousLinearMap.ext fun h => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact piLvl_idem δ h0 hmono hβ (two_le_glLength hc.1 hc.2) (glTwist a) 0 h
  · exact ContinuousLinearMap.id_comp _

/-- **Theorem 2.49 (2), second sentence** (Memoir p. 50): `S = (π, E, B_{1/2})` is an sc-smooth
splicing (Memoir p. 31), when `δ_0 > 0`. -/
def spl249_splicing (hδ : 0 < δ 0) : ScSplicing (ScBanach.const ℂ) (scPair δ h0 hmono) univ where
  V := spl249_ball
  proj := spl249_proj δ h0 hmono hβ
  relOpen := spl249_relOpen_ball
  idem v _ := spl249_proj_idem δ h0 hmono hβ v
  isScSmooth := by
    have h := memoir_theorem_2_49_two δ h0 hmono hβ hδ
    unfold MemoirTheorem249Two at h
    rw [spl249_ball_prod] at h
    have e : (fun p : ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0 =>
        spl249_proj δ h0 hmono hβ p.1 p.2) = piSc δ h0 hmono hβ :=
      funext fun p => spl249_proj_apply δ h0 hmono hβ p.1 p.2
    rw [e]; exact h

/-- **Theorem 2.49 (2): `S = (π, E, B_{1/2})` is an sc-smooth splicing** (Memoir p. 50), whose
parameter set is `B_{1/2}` and whose projections are the `π_a`. -/
theorem memoir_splicing_2_49 (hδ : 0 < δ 0) :
    ∃ S : ScSplicing (ScBanach.const ℂ) (scPair δ h0 hmono) univ,
      S.V = {a | ‖a‖ < 1 / 2} ∧ ∀ a h, S.proj a h = piSc δ h0 hmono hβ (a, h) :=
  ⟨spl249_splicing δ h0 hmono hβ hδ, rfl, spl249_proj_apply δ h0 hmono hβ⟩

/-- The splicing core `K^S = {(a, h) ∈ B_{1/2} × E | π_a h = h}` (Memoir p. 50). -/
def spl249_core : Set (((ScBanach.const ℂ).prod (scPair δ h0 hmono)) 0) :=
  {p | ‖p.1‖ < 1 / 2 ∧ piSc δ h0 hmono hβ p = p.2}

lemma spl249_core_eq (hδ : 0 < δ 0) :
    (spl249_splicing δ h0 hmono hβ hδ).core = spl249_core δ h0 hmono hβ := by
  ext p
  change ‖p.1‖ < 1 / 2 ∧ spl249_proj δ h0 hmono hβ p.1 p.2 = p.2 ↔ _
  rw [spl249_proj_apply]
  rfl

/-- A retraction for the partial quadrant `C ⊕ E` with `C = univ` is one for `univ`. -/
def spl249_toUniv {E : ScBanach} {C : Set (E 0)} (R : ScRetraction E C) (hC : C = univ) :
    ScRetraction E univ where
  U := R.U
  toFun := R.toFun
  relOpen := hC ▸ R.relOpen
  mapsTo := R.mapsTo
  isScSmooth := R.isScSmooth
  idem := R.idem

lemma spl249_toUniv_retract {E : ScBanach} {C : Set (E 0)} (R : ScRetraction E C)
    (hC : C = univ) : (spl249_toUniv R hC).retract = R.retract := rfl

/-- The retraction `r(a, h) = (a, π_a h)` of `B_{1/2} ⊕ E`. -/
def spl249_retraction (hδ : 0 < δ 0) :
    ScRetraction ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) univ :=
  spl249_toUniv (spl249_splicing δ h0 hmono hβ hδ).retraction univ_prod_univ

/-- **The retraction of Theorem 2.49** (Memoir p. 50): `r : B_{1/2} ⊕ E → B_{1/2} ⊕ E`,
`r(a, h) = (a, π_a h)`, is an sc-smooth retraction (sc-smooth with `r ∘ r = r`, Definition
2.1.1 of the book), and `r(B_{1/2} ⊕ E) = K^S`. -/
theorem memoir_retraction_2_49 (hδ : 0 < δ 0) :
    ∃ R : ScRetraction ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) univ,
      R.U = {p | ‖p.1‖ < 1 / 2} ∧ (∀ p, R p = (p.1, piSc δ h0 hmono hβ p)) ∧
      (∀ p ∈ R.U, R (R p) = R p) ∧ R.retract = spl249_core δ h0 hmono hβ := by
  refine ⟨spl249_retraction δ h0 hmono hβ hδ, spl249_ball_prod.symm,
    fun p => Prod.ext rfl (spl249_proj_apply δ h0 hmono hβ p.1 p.2),
    (spl249_retraction δ h0 hmono hβ hδ).idem, ?_⟩
  rw [spl249_retraction, spl249_toUniv_retract, ScSplicing.retraction_retract, spl249_core_eq]

/-- **The splicing core of Theorem 2.49 is an sc-smooth retract** (Memoir p. 50):
`K^S = r(B_{1/2} ⊕ E)` is an sc-smooth retract of `ℂ ⊕ E` (Definition 2.1.3 of the book). -/
theorem memoir_splicing_core_2_49 (hδ : 0 < δ 0) :
    IsScRetract ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) univ (spl249_core δ h0 hmono hβ) := by
  obtain ⟨R, -, -, -, hR⟩ := memoir_retraction_2_49 δ h0 hmono hβ hδ
  exact ⟨R, hR⟩

/-- The fibre of `K^S` over `a = 0` is all of `E` (`π_0 = id`). -/
lemma spl249_zero_mem_core (h : (scPair δ h0 hmono) 0) :
    ((0 : ℂ), h) ∈ spl249_core δ h0 hmono hβ :=
  ⟨by simp, piSc_zero δ h0 hmono hβ h⟩

/-- For `0 < |a| < 1/2`, `(a, h) ∈ K^S` iff `⊖_a h = 0`: the fibre of `K^S` over `a` is
`ker ⊖_a`. -/
theorem memoir_splicing_core_2_49_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (h : (scPair δ h0 hmono) 0) :
    (a, h) ∈ spl249_core δ h0 hmono hβ ↔
      (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 h).2 = 0 := by
  have e : piSc δ h0 hmono hβ (a, h) =
      piLvl δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 h := by
    simp only [piSc, dif_pos (And.intro ha0 ha)]
  change ‖a‖ < 1 / 2 ∧ piSc δ h0 hmono hβ (a, h) = h ↔ _
  rw [e, ← piLvl_eq_self_iff δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 h]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

end Splicing249

/-! ## Witness: the weights `δ_m = (m + 1) c` -/

/-- The weights `δ_m = (m + 1) c`. -/
def spl249_δ (c : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c

lemma spl249_δ_pos {c : ℝ} (hc : 0 < c) : 0 < spl249_δ c 0 := by
  simp [spl249_δ, hc]

lemma spl249_δ_mono {c : ℝ} (hc : 0 < c) : StrictMono (spl249_δ c) := fun a b h => by
  unfold spl249_δ
  have : (a : ℝ) < b := by exact_mod_cast h
  nlinarith

/-- **Witness**: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard cut-off, the
hypotheses hold and `S = (π, E, B_{1/2})` is an sc-smooth splicing, `r(a, h) = (a, π_a h)` an
sc-smooth retraction onto `K^S`, and `K^S` an sc-smooth retract containing `{0} × E`. -/
theorem memoir_splicing_2_49_witness {c : ℝ} (hc : 0 < c) :
    ∃ (h0 : 0 ≤ spl249_δ c 0) (hmono : StrictMono (spl249_δ c)),
      (∃ S : ScSplicing (ScBanach.const ℂ) (scPair (spl249_δ c) h0 hmono) univ,
        S.V = {a | ‖a‖ < 1 / 2} ∧
          ∀ a h, S.proj a h = piSc (spl249_δ c) h0 hmono isCutoff_stdCutoff (a, h)) ∧
      (∃ R : ScRetraction ((ScBanach.const ℂ).prod (scPair (spl249_δ c) h0 hmono)) univ,
        R.U = {p | ‖p.1‖ < 1 / 2} ∧
          (∀ p, R p = (p.1, piSc (spl249_δ c) h0 hmono isCutoff_stdCutoff p)) ∧
          R.retract = spl249_core (spl249_δ c) h0 hmono isCutoff_stdCutoff) ∧
      IsScRetract ((ScBanach.const ℂ).prod (scPair (spl249_δ c) h0 hmono)) univ
        (spl249_core (spl249_δ c) h0 hmono isCutoff_stdCutoff) ∧
      ∀ h, ((0 : ℂ), h) ∈ spl249_core (spl249_δ c) h0 hmono isCutoff_stdCutoff := by
  have hδ := spl249_δ_pos hc
  have hmono := spl249_δ_mono hc
  refine ⟨hδ.le, hmono, memoir_splicing_2_49 _ _ _ _ hδ, ?_,
    memoir_splicing_core_2_49 _ _ _ _ hδ, spl249_zero_mem_core _ _ _ _⟩
  obtain ⟨R, h1, h2, -, h4⟩ := memoir_retraction_2_49 _ hδ.le hmono isCutoff_stdCutoff hδ
  exact ⟨R, h1, h2, h4⟩

end GWMemoir.Neck
