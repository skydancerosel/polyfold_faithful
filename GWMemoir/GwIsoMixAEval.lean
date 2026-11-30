import GWMemoir.GwIsoMixAJoint

/-!
# The values of `⊕_{a₀} η_{w(a, v)}` depend continuously on `(a, v)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 45–47) and
Theorem 3.13 (pp. 69–70), for the mixed pair `(Ψ, Ψ')` at the self-node of `sphereNode`
(`GWMemoir.GwIsoMixCont`).

At every point `y ∈ S_{a₀}` the value `(⊕_{a₀} η_{w(a, v)})(y) = (⊕_a η_v)(φ_a⁻¹ y)` is jointly
continuous in `(a, v) ∈ W × H^{3,δ₀}_c` (level `0`).  Over a lift `ζ` of `y` with
`0 ≤ Re ζ < L₀` the point `φ_a⁻¹ y` has the lift `ξ_a = C_a ζ` (`gwIsoO_C`), which stays in the
strip `0 ≤ Re ξ_a < L_a` on which the lift of `⊕_a η_v` is the explicit expression
`gwIsoG_Gl`; in it the period `λ_a = L_a + iϑ(a)` enters only through `e^{-2πλ_a}`, so it can be
replaced by `λ̃_a = L_a + iθ(a)` with the branch `θ` of the twist that is smooth on `W`.  The
dependence on `v` is through the bounded linear maps `v ↦ η_v(p)`, `‖η_v(p)‖ ≤ K ‖v‖`
(`gwIsoMix_eta_bound`), uniformly in `p`.

So `a ↦ w(a, v)` is continuous for the topology on `K_{a₀}` given by the point evaluations of
the glued maps on `S_{a₀}`; these are bounded linear functionals on level `0`
(`gwIsoMix_continuous_glued`) and separate the points of `K_{a₀}` (`⊕_{a₀}` is injective on
`K_{a₀}`).

* `gwIsoMixA_lam`, `gwIsoMixA_xi`, `gwIsoMixA_G`: `λ̃_a`, `ξ_a`, and the explicit expression.
* `gwIsoMixA_exists_rep`: a lift `ζ` of `y` with `0 ≤ Re ζ < L₀`.
* `gwIsoMixA_glued_eq`: `(⊕_{a₀} η_{w(a, v)})(y) = G(a, v)` for `a ∈ W`.
* **`gwIsoMixA_glued_w_continuousOn`**: `(a, v) ↦ (⊕_{a₀} η_{w(a, v)})(y)` is continuous on
  `W × H^{3,δ₀}_c`.
* **`gwIsoMixA_cont_partial`**, `gwIsoMixA_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The explicit expression and its continuity in `a` -/

section Expr

/-- **`λ̃_a = (R(a) + 2) + iθ(a)`**, the period of `T_a` with the smooth branch `θ` of the
twist. -/
def gwIsoMixA_lam (a₀ a : ℂ) : ℂ := ⟨glLength a + 2, gwIsoPa_theta a₀ a⟩

/-- **`ξ_a = C_a ζ`**: the lift of `φ_a⁻¹ y` for the lift `ζ` of `y`. -/
def gwIsoMixA_xi (a₀ a ζ : ℂ) : ℂ :=
  gwIsoO_C (gwIsoT_P a₀) (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)) ζ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The explicit expression** `β(Re ξ_a - 1 - R(a)/2) η(χ⁻¹(e^{-2πξ_a})) +
(1 - β(Re ξ_a - 1 - R(a)/2)) η(σ⁻¹(e^{-2π(λ̃_a - ξ_a)}))`. -/
def gwIsoMixA_G (β : ℝ → ℝ) (a₀ : ℂ) (η : S2 → E) (ζ a : ℂ) : E :=
  β ((gwIsoMixA_xi a₀ a ζ).re - 1 - glLength a / 2) •
      η (nodeU_chart.symm (Complex.exp (-2 * Real.pi * gwIsoMixA_xi a₀ a ζ))) +
    (1 - β ((gwIsoMixA_xi a₀ a ζ).re - 1 - glLength a / 2)) •
      η (sig.symm (Complex.exp (-2 * Real.pi * (gwIsoMixA_lam a₀ a - gwIsoMixA_xi a₀ a ζ))))

lemma gwIsoMixA_continuousOn_mk {s : Set ℂ} {f g : ℂ → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun a => (⟨f a, g a⟩ : ℂ)) s := by
  have e : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * Complex.I :=
    funext fun a => Complex.ext (by simp) (by simp)
  rw [e]
  exact (Complex.continuous_ofReal.comp_continuousOn hf).add
    ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)

lemma gwIsoMixA_continuousOn_len (a₀ : ℂ) : ContinuousOn glLength (gwIsoPa_V a₀) :=
  fun _ ha => (gwIsoPa_contDiffAt_len (gwIsoPa_ne_zero_of_mem ha)).continuousAt.continuousWithinAt

lemma gwIsoMixA_continuousOn_lam (a₀ : ℂ) : ContinuousOn (gwIsoMixA_lam a₀) (gwIsoPa_V a₀) :=
  gwIsoMixA_continuousOn_mk ((gwIsoMixA_continuousOn_len a₀).add continuousOn_const)
    (gwIsoPa_theta_contDiffOn a₀).continuousOn

lemma gwIsoMixA_continuousOn_xi (a₀ ζ : ℂ) :
    ContinuousOn (fun a => gwIsoMixA_xi a₀ a ζ) (gwIsoPa_V a₀) := by
  have hs := gwIsoPa_shape_continuousOn a₀
  have hre : ContinuousOn (fun a => (gwIsoPa_shape a₀ a).re) (gwIsoPa_V a₀) :=
    Complex.continuous_re.comp_continuousOn hs
  have him : ContinuousOn (fun a => (gwIsoPa_shape a₀ a).im) (gwIsoPa_V a₀) :=
    Complex.continuous_im.comp_continuousOn hs
  change ContinuousOn (fun a => ζ + (ζ.re : ℂ) *
    ⟨(max ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ a).re) 1 - (gwIsoT_P a₀).L) / (gwIsoT_P a₀).L,
      ((gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ a).im - (gwIsoT_P a₀).ϑ) / (gwIsoT_P a₀).L⟩) _
  refine continuousOn_const.add (continuousOn_const.mul (gwIsoMixA_continuousOn_mk ?_ ?_))
  · exact ((ContinuousOn.sup (hre.const_add ((gwIsoT_P a₀).L)) continuousOn_const).sub
      continuousOn_const).div_const _
  · exact ((him.const_add _).sub continuousOn_const).div_const _

end Expr

/-! ## 2. The value of `⊕_{a₀} η_{w(a, v)}` at a point is the explicit expression -/

section Value

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

/-- **A lift `ζ` of `y ∈ S_{a₀}` with `0 ≤ Re ζ < L₀`.** -/
lemma gwIsoMixA_exists_rep (y : (gwIsoT_surf ha0 ha).S) : ∃ ζ : ℂ,
    (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ) = y ∧ 0 ≤ ζ.re ∧
      ζ.re < (gwIsoT_P a₀).L := by
  have hL0 : 0 < (gwIsoT_P a₀).L := gwIsoT_L_pos _
  obtain ⟨ζ₀, hζ₀⟩ := gwIsoT_pi_surjective (gwIsoT_P a₀) (gwIsoT_e ha0 ha y)
  set n : ℤ := ⌊ζ₀.re / (gwIsoT_P a₀).L⌋
  have h1 : (n : ℝ) * (gwIsoT_P a₀).L ≤ ζ₀.re := by
    have := Int.floor_le (ζ₀.re / (gwIsoT_P a₀).L)
    rwa [le_div_iff₀ hL0] at this
  have h2 : ζ₀.re < ((n : ℝ) + 1) * (gwIsoT_P a₀).L := by
    have := Int.lt_floor_add_one (ζ₀.re / (gwIsoT_P a₀).L)
    rwa [div_lt_iff₀ hL0] at this
  have hre : (ζ₀ - n * gwIsoG_lam a₀).re = ζ₀.re - n * (gwIsoT_P a₀).L := by
    simp [gwIsoG_lam]
  refine ⟨ζ₀ - n * gwIsoG_lam a₀, ?_, ?_, ?_⟩
  · rw [gwIsoG_pi_sub_zsmul, hζ₀]
    exact (gwIsoT_e ha0 ha).symm_apply_apply y
  · rw [hre]; linarith
  · rw [hre]; linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "hh" => gwIsoKP_a1_half hF ha1

include ha0 in
/-- `λ_a = λ̃_a + ji` for an integer `j`. -/
lemma gwIsoMixA_lam_int {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    ∃ m : ℤ, gwIsoG_lam a = gwIsoMixA_lam a₀ a + (m : ℂ) * Complex.I := by
  obtain ⟨m, hm⟩ := gwIsoPa_theta_int ha0 ha0'
  refine ⟨m, Complex.ext ?_ ?_⟩
  · simp [gwIsoG_lam, gwIsoMixA_lam, gwIsoT_P_L ha0' ha']
  · simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    exact hm

include hS hδ0 hβ in
/-- **`(⊕_{a₀} η_{w(a, v)})(y) = G(a, v)`** for `a ∈ W`, at the point `y` over a lift `ζ` with
`0 ≤ Re ζ < L₀`. -/
theorem gwIsoMixA_glued_eq {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) {ζ : ℂ}
    (hζ0 : 0 ≤ ζ.re) (hζ1 : ζ.re < (gwIsoT_P a₀).L) :
    gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)))
        ((gwIsoT_e ha0 (hh)).symm (gwIsoT_pi (gwIsoT_P a₀) ζ)) =
      gwIsoMixA_G β a₀ (gwIsoU_eta hD v) ζ a := by
  set ha0' := gwIsoPa_W_ne hW
  set ha' := hW.2.1
  set y := (gwIsoT_e ha0 (hh)).symm (gwIsoT_pi (gwIsoT_P a₀) ζ)
  have hrel := ((gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl).2
    ((gwIsoPa_isoShape ha0 (hh) ha0' ha').φ.symm y)
  have hy : (gwIsoPa_isoShape ha0 (hh) ha0' ha').φ
      ((gwIsoPa_isoShape ha0 (hh) ha0' ha').φ.symm y) = y := Diffeomorph.apply_symm_apply _ _
  rw [hy] at hrel
  rw [hrel]
  change gwIsoMix_pull (β := β) ha0 (hh) ha0' ha' (gwIsoU_eta hD v) y = _
  refine (gwIsoMix_lift_pull ha0 (hh) ha0' ha' (gwIsoU_eta hD v) ζ).trans ?_
  have hL0 : 0 < (gwIsoT_P a₀).L := gwIsoT_L_pos _
  have hLa : (gwIsoT_P a).L = glLength a + 2 := gwIsoT_P_L ha0' ha'
  have hLQ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L = glLength a + 2 := by
    rw [gwIsoO_P_L ha0 (hh) hW.2.2, gwIsoPa_shape_re]; ring
  have hLpos : 0 < glLength a + 2 := by linarith [four_lt_glLength ha0' ha']
  have hre : (gwIsoMixA_xi a₀ a ζ).re = ζ.re * (glLength a + 2) / (gwIsoT_P a₀).L := by
    rw [gwIsoMixA_xi, gwIsoO_C_re, hLQ]
  have hlo : -1 < (gwIsoMixA_xi a₀ a ζ).re := by
    rw [hre]
    have : 0 ≤ ζ.re * (glLength a + 2) / (gwIsoT_P a₀).L := by positivity
    linarith
  have hhi : (gwIsoMixA_xi a₀ a ζ).re < (gwIsoT_P a).L := by
    rw [hre, hLa, div_lt_iff₀ hL0]
    nlinarith
  change gwIsoG_lift β ha0' ha' (gwIsoU_eta hD v) (gwIsoMixA_xi a₀ a ζ) = _
  refine (gwIsoG_lift_eq (η := gwIsoU_eta hD v) hβ ha0' ha' hlo hhi).trans ?_
  obtain ⟨m, hm⟩ := gwIsoMixA_lam_int ha0 ha0' ha'
  have hexp : Complex.exp (-2 * Real.pi * (gwIsoG_lam a - gwIsoMixA_xi a₀ a ζ)) =
      Complex.exp (-2 * Real.pi * (gwIsoMixA_lam a₀ a - gwIsoMixA_xi a₀ a ζ)) := by
    rw [hm]
    have e : -2 * (Real.pi : ℂ) * (gwIsoMixA_lam a₀ a + (m : ℂ) * Complex.I -
        gwIsoMixA_xi a₀ a ζ) = -2 * Real.pi * (gwIsoMixA_lam a₀ a - gwIsoMixA_xi a₀ a ζ) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change gwIsoG_Gl β a (gwIsoU_eta hD v) (gwIsoMixA_xi a₀ a ζ) = _
  unfold gwIsoG_Gl gwIsoMixA_G
  rw [hexp]

end Value

/-! ## 3. Joint continuity of the values -/

section Cont

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "hh" => gwIsoKP_a1_half hF ha1

include hS in
/-- **`(a, v) ↦ η_v(g(a))` is continuous on `W × H^{3,δ₀}_c`** for `g` continuous on `W`. -/
lemma gwIsoMixA_eval_continuousOn {g : ℂ → S2} (hg : ContinuousOn g (gwIsoPa_W a₀)) :
    ContinuousOn (fun p : ℂ × SE 0 => gwIsoU_eta hD p.2 (g p.1)) (gwIsoPa_W a₀ ×ˢ univ) :=
  gwIsoMixA_continuousOn_of_bound (f := fun a (v : SE 0) => gwIsoU_eta hD v (g a))
    (gwIsoPa_isOpen_W a₀) (fun a _ => ⟨gwIsoMix_evalCLM hD (g a), fun _ => rfl⟩)
    (fun _ _ => ⟨saQK E, Eventually.of_forall fun b v => gwIsoMix_eta_bound hD v (g b)⟩)
    (fun v => (gwIsoG_sec_eta hD hS v).1.comp_continuousOn hg)

include hS hβ in
/-- **`(a, v) ↦ G(a, v)` is continuous on `W × H^{3,δ₀}_c`.** -/
theorem gwIsoMixA_G_continuousOn (ζ : ℂ) :
    ContinuousOn (fun p : ℂ × SE 0 => gwIsoMixA_G β a₀ (gwIsoU_eta hD p.2) ζ p.1)
      (gwIsoPa_W a₀ ×ˢ univ) := by
  have hWV : gwIsoPa_W a₀ ⊆ gwIsoPa_V a₀ := fun _ h => h.1
  have hxi := (gwIsoMixA_continuousOn_xi a₀ ζ).mono hWV
  have hlam := (gwIsoMixA_continuousOn_lam a₀).mono hWV
  have hlen := (gwIsoMixA_continuousOn_len a₀).mono hWV
  have hχ : Continuous (nodeU_chart.symm : ℂ → S2) :=
    continuousOn_univ.1 nodeU_chart.continuousOn_symm
  have hσ : Continuous (sig.symm : ℂ → S2) := continuousOn_univ.1 sig.continuousOn_symm
  have hr : ContinuousOn (fun a => (gwIsoMixA_xi a₀ a ζ).re - 1 - glLength a / 2)
      (gwIsoPa_W a₀) :=
    ((Complex.continuous_re.comp_continuousOn hxi).sub continuousOn_const).sub
      (hlen.div_const _)
  have hb : ContinuousOn (fun p : ℂ × SE 0 =>
      β ((gwIsoMixA_xi a₀ p.1 ζ).re - 1 - glLength p.1 / 2)) (gwIsoPa_W a₀ ×ˢ univ) :=
    hβ.smooth.continuous.comp_continuousOn (hr.comp continuousOn_fst fun _ hp => hp.1)
  have g1 : ContinuousOn
      (fun a => nodeU_chart.symm (Complex.exp (-2 * Real.pi * gwIsoMixA_xi a₀ a ζ)))
      (gwIsoPa_W a₀) :=
    (hχ.comp Complex.continuous_exp).comp_continuousOn (continuousOn_const.mul hxi)
  have g2 : ContinuousOn (fun a => sig.symm
      (Complex.exp (-2 * Real.pi * (gwIsoMixA_lam a₀ a - gwIsoMixA_xi a₀ a ζ))))
      (gwIsoPa_W a₀) :=
    (hσ.comp Complex.continuous_exp).comp_continuousOn (continuousOn_const.mul (hlam.sub hxi))
  exact (hb.smul (gwIsoMixA_eval_continuousOn hD hS g1)).add
    ((continuousOn_const.sub hb).smul (gwIsoMixA_eval_continuousOn hD hS g2))

include hS hδ0 hβ in
/-- **The value of `⊕_{a₀} η_{w(a, v)}` at every point `y ∈ S_{a₀}` is jointly continuous in
`(a, v) ∈ W × H^{3,δ₀}_c` on level `0`.** -/
theorem gwIsoMixA_glued_w_continuousOn (y : (gwIsoT_surf ha0 (hh)).S) :
    ContinuousOn (fun p : ℂ × SE 0 =>
        gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoPb_w S j hD hF hβ ha0 ha1 p)) y)
      (gwIsoPa_W a₀ ×ˢ univ) := by
  obtain ⟨ζ, rfl, hζ0, hζ1⟩ := gwIsoMixA_exists_rep ha0 (hh) y
  refine (gwIsoMixA_G_continuousOn hD hS hβ ζ).congr ?_
  rintro ⟨a, v⟩ ⟨hW, -⟩
  exact gwIsoMixA_glued_eq ha0 S j hD hS hF hδ0 hβ ha1 hW v hζ0 hζ1

include hS hδ0 in
/-- **The transition map `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` is continuous on `W × H^{3,δ₀}_c`
(level `0`) iff `a ↦ w(a, v)` is continuous on `W` for every `v`.** -/
theorem gwIsoMixA_tmap_continuousOn_iff :
    ContinuousOn (gwIsoPb_tmap S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      ∀ v : SE 0, ContinuousOn (fun a => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v))
        (gwIsoPa_W a₀) := by
  rw [← gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1]
  constructor
  · intro h
    exact continuous_snd.comp_continuousOn h
  · intro h
    have h1 : ContinuousOn (fun p : ℂ × SE 0 => gwIsoPa_shape a₀ p.1) (gwIsoPa_W a₀ ×ˢ univ) :=
      (gwIsoPa_shape_continuousOn a₀).comp continuousOn_fst fun _ hp => hp.1.1
    exact h1.prodMk h

include hS hδ0 hβ in
/-- **Continuity of the transition map from `Ψ` to `Ψ'` on level `0`, the part that is
proved**: at every point `y ∈ S_{a₀}` the value `(⊕_{a₀} η_{w(a, v)})(y)` is jointly continuous
on `W × H^{3,δ₀}_c`; the joint continuity of `w`, and of the transition map, on
`W × H^{3,δ₀}_c` is equivalent to the continuity of `a ↦ w(a, v)` on `W` for every `v`, and to
that continuity for the `v` of a dense set together with a locally uniform bound. -/
theorem gwIsoMixA_cont_partial :
    (∀ y : (gwIsoT_surf ha0 (hh)).S, ContinuousOn (fun p : ℂ × SE 0 =>
        gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoPb_w S j hD hF hβ ha0 ha1 p)) y)
      (gwIsoPa_W a₀ ×ˢ univ)) ∧
    (ContinuousOn (gwIsoPb_tmap S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      ContinuousOn (gwIsoPb_w S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ)) ∧
    (ContinuousOn (gwIsoPb_w S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      ∀ v : SE 0, ContinuousOn (fun a => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v))
        (gwIsoPa_W a₀)) ∧
    (ContinuousOn (gwIsoPb_w S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      (∀ a ∈ gwIsoPa_W a₀, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0,
          ‖gwIsoPb_w S j hD hF hβ ha0 ha1 (b, v)‖ ≤ C * ‖v‖) ∧
        ∃ D : Set (SE 0), Dense D ∧ ∀ v ∈ D,
          ContinuousOn (fun a => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)) (gwIsoPa_W a₀)) :=
  ⟨gwIsoMixA_glued_w_continuousOn S j hD hS hF hδ0 hβ ha0 ha1,
    (gwIsoMixA_tmap_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1).trans
      (gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1).symm,
    gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoMixA_w_continuousOn_iff_dense S j hD hS hF hδ0 hβ ha0 ha1⟩

end Cont

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, involution, neck, weights `nodeWeights`,
cut-off `stdCutoff` and `a₀ ≠ 0`, `|a₀| < a₁`, of `gwIsoMix_witness`, the value of
`⊕_{a₀} η_{w(a, v)}` at every point of `S_{a₀}` is jointly continuous on `W × H^{3,δ₀}_c`, and
the transition map is continuous there iff `a ↦ w(a, v)` is continuous on `W` for every `v`. -/
theorem gwIsoMixA_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∀ y : (gwIsoT_surf ha0 (gwIsoKP_a1_half hF ha1)).S, ContinuousOn
        (fun p : ℂ × sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0 =>
          gwIsoG_u stdCutoff a₀
            (gwIsoU_eta hD (gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1 p)) y)
        (gwIsoPa_W a₀ ×ˢ univ)) ∧
      (ContinuousOn (gwIsoPb_tmap S j hD hF isCutoff_stdCutoff ha0 ha1)
          (gwIsoPa_W a₀ ×ˢ univ) ↔
        ∀ v, ContinuousOn (fun a => gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1 (a, v))
          (gwIsoPa_W a₀)) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1,
    gwIsoMixA_glued_w_continuousOn S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1,
    gwIsoMixA_tmap_continuousOn_iff S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1⟩

end Witness

end GWMemoir
