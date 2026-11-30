import GWMemoir.SaQFredJVNeck
import GWMemoir.SaQFredSNeckV

/-!
# The glued neck equation with `J` varying: the whole neck, `Ψ_a`, and a nonzero `P`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.17), (4.19)
(pp. 115–116) and §2.1 (`S_a`, pp. 13, 20), at `a ≠ 0`, for the constant map `u ≡ q`, the standard
neck charts with all `s₀ⱼ = 1`, and `J` read in the chart at `q`.

## Reading

`saQSNV_V a g = g ∘ Ψ_a⁻¹` (`GWMemoir.SaQFredSNeckV`) takes values in a normed space; the map
into `Q` is `exp_q ∘ saQSNV_V a g` (`saQJV_V`), equal to `exp_q ∘ g` on `Ψ_a` of the neck and
differentiable there.  It discharges the hypothesis on `V` of `saQJV_section_Sa_partial`.

On the end strips `(0, 1) × S¹` and `(R - 1, R) × S¹` the frozen glued equation carries the
factor `β⁺(s) β⁺(R - s)` (`saQX_section_neck_full`); the decomposition of `GWMemoir.SaQFredJV`
applies inside that factor, so on the whole open neck
`⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) (Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s) - P(⊕_a η))`.
The second equation of (4.19) is `⊖̂_a ξ = ∂̄₀(⊖_a(h))` with `∂̄₀ = ∂_s + J(0) ∂_t` (p. 116):
it is the frozen operator in the memoir as well, so `saQZ_anti_full` is already that equation
and carries no `J`-perturbation.

For the section `c η` of `GWMemoir.SaQFredX` and `J = ncAnyWit`, `⊕_a η = φ e₀` with a real `φ`
that changes sign along `s = 3/2`; at a point where `φ > 0` and `∂_t φ < 0` (first zero and the
mean value theorem, `saQJV_mvt`), the term `P(⊕_a η)` is not zero: the second coordinate of
`(J_τ - J₀)(∂_t G + J₀ ∂_s G)` is `(e^{-2τ} - 1) ∂_t φ`, `τ = ‖G‖²` (`saQJV_hyp_ne`).

## Main results

* **`saQJV_section_Sa`**: for every `η` with the hypotheses of `saQJV_section_neck`, a.e. on
  `(1, R - 1) × S¹`, `⊕̂_a f̃(a, η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a ∘ Ψ_a⁻¹)(Ψ_a) TΨ_a(∂_s)
  - P(⊕_a η)`, and `(∂_s + J^q(⊕_a η) ∂_t) ⊕_a η` vanishes exactly where
  `∂̄_J(w_a ∘ Ψ_a⁻¹)` does.
* **`saQJV_section_full`**, **`saQJV_section_Sa_full`**: the same on the whole open neck
  `(0, R) × S¹`, with the factor `β⁺(s) β⁺(R - s)`, for smooth `η`.
* **`saQJV_witness_corr`**: a point of `O_q` with `a ≠ 0` and a nonzero smooth section meeting
  all these hypotheses, for `J = ncAnyWit`, with `P(⊕_a η) ≠ 0` at a point of `(1, R - 1) × S¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `w_a ∘ Ψ_a⁻¹` into `Q` -/

section V

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `(exp_q ∘ g) ∘ Ψ_a⁻¹ = exp_q ∘ saQSNV_V a g`. -/
def saQJV_V (a : ℂ) (q : Q) (g : ℝ × ℝ → E) (y : S2) : Q := nodeQ_exp q (saQSNV_V a g y)

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include ha0 ha in
lemma saQJV_V_P (q : Q) {g : ℝ × ℝ → E} (hper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    (z : ℝ × ℝ) : saQJV_V a q g (saQSN_P a z) = nodeQ_exp q (g z) := by
  rw [saQJV_V, saQSNV_V_P ha0 ha hper]

include ha0 ha in
lemma saQJV_V_mdiff (q : Q) {g : ℝ × ℝ → E} (hper : ∀ s t : ℝ, g (s, t + 1) = g (s, t))
    {z : ℝ × ℝ} (hg : DifferentiableAt ℝ g z) (hs : ‖g z‖ < nodeQ_r E q) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (saQJV_V a q g) (saQSN_P a z) := by
  have h1 := saQSNV_V_mdiff ha0 ha hper hg
  have hexp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (nodeQ_exp q) (saQSNV_V a g (saQSN_P a z)) := by
    rw [saQSNV_V_P ha0 ha hper]
    exact (nodeQ_contMDiffAt_exp hs).mdifferentiableAt (by simp)
  exact hexp.comp _ h1

end V

/-! ## 2. The glued equation on the neck -/

section Section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (J : AlmostComplexStructure E Q) (q : Q)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OQ" => saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG (saQRadJ J q)
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- **The glued equation through `Ψ_a` with `J` varying**: in the setting of
`saQJV_section_neck`, with `w_a ∘ Ψ_a⁻¹ = saQJV_V a q (⊕_a η)`, almost everywhere on
`(1, R - 1) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a ∘ Ψ_a⁻¹)(Ψ_a(s, t)) TΨ_a(∂_s) - P(⊕_a η)`; and
on the open neck `(∂_s + J^q(⊕_a η) ∂_t) ⊕_a η` vanishes exactly where `∂̄_J(w_a ∘ Ψ_a⁻¹)`
does. -/
theorem saQJV_section_Sa (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (Ring.inverse (complexPart (qJMat J q q)
            (qJMat J q (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)))
            (ContinuousLinearMap.id ℝ E))
          (tangentCoordChange 𝓘(ℝ, E)
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
            ((nodeSa_surf a ha (saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa)).dbar
              J (saQJV_V a q (saQW_gv stdCutoff (glLength a) (glTwist a) η)) (saQSN_P a y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) -
          saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η)
            y)) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (saQJV_op (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η) y = 0 ↔
        (nodeSa_surf a ha (saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa)).dbar
          J (saQJV_V a q (saQW_gv stdCutoff (glLength a) (glTwist a) η)) (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  exact saQJV_section_Sa_partial N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hc hr
    hm hX hY k (fun z _ => saQJV_V_P ha hah q (saQW_gv_periodic _ _ _ η) z)
    (fun z hz => saQJV_V_mdiff ha hah q (saQW_gv_periodic _ _ _ η) (hd z hz)
      ((hn z).trans (saQExtRad_lt J q)))

/-- **The glued equation on the whole neck with `J` varying**: for `η` smooth, with the other
hypotheses of `saQJV_section_neck`, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) (Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s) - P(⊕_a η))`. -/
theorem saQJV_section_full (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 * Real.smoothTransition (glLength a - y.1) *
          crd k (Ring.inverse (complexPart (qJMat J q q)
              (qJMat J q (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)))
              (ContinuousLinearMap.id ℝ E))
            (tangentCoordChange 𝓘(ℝ, E)
              (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
              (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
              (saQW_dbarS J
                (fun z => nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z)) y)) -
            saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η)
              y) := by
  have hc : IsContSection (fun _ => (0 : E)) η := isContSection_of_const (fun _ => rfl)
    hs.continuous
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  filter_upwards [saQX_section_neck_full N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv
    hs hr hm hX hY k] with y hy hyO
  rw [hy hyO, saQJV_dbar_memoir J (hd y hyO) (hn y), add_sub_cancel_right]

/-- **The glued equation through `Ψ_a` on the whole neck with `J` varying**: in the setting of
`saQJV_section_full`, almost everywhere on `(0, R) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = β⁺(s) β⁺(R - s) (Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a ∘ Ψ_a⁻¹)(Ψ_a(s, t)) TΨ_a(∂_s)
- P(⊕_a η))`. -/
theorem saQJV_section_Sa_full (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        Real.smoothTransition y.1 * Real.smoothTransition (glLength a - y.1) *
          crd k (Ring.inverse (complexPart (qJMat J q q)
              (qJMat J q (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)))
              (ContinuousLinearMap.id ℝ E))
            (tangentCoordChange 𝓘(ℝ, E)
              (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
              (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
              ((nodeSa_surf a ha (saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa)).dbar
                J (saQJV_V a q (saQW_gv stdCutoff (glLength a) (glTwist a) η)) (saQSN_P a y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) -
            saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η)
              y) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  have hc : IsContSection (fun _ => (0 : E)) η := isContSection_of_const (fun _ => rfl)
    hs.continuous
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  filter_upwards [saQJV_section_full N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv
    hs hr hm hX hY k] with y hy hyO
  rw [hy hyO, saQJV_dbarS_eq ha hah J
    (saQJV_ev (fun z _ => saQJV_V_P ha hah q (saQW_gv_periodic _ _ _ η) z) hyO)
    (saQJV_V_mdiff ha hah q (saQW_gv_periodic _ _ _ η) (hd y hyO)
      ((hn y).trans (saQExtRad_lt J q)))]

end Section

/-! ## 3. A point where `P(⊕_a η) ≠ 0` -/

section Witness

/-- **First zero and the mean value theorem**: if `g` is differentiable, `g(a) > 0 ≥ g(b)` and
`a < b`, then `g(ξ) > 0` and `g′(ξ) < 0` for some `ξ ∈ (a, b)`. -/
lemma saQJV_mvt {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} (hab : a < b) (ha : 0 < g a)
    (hb : g b ≤ 0) : ∃ ξ ∈ Ioo a b, 0 < g ξ ∧ deriv g ξ < 0 := by
  set S := Icc a b ∩ {t | g t ≤ 0}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le hg.continuous continuous_const)
  have hne : S.Nonempty := ⟨b, ⟨le_of_lt hab, le_rfl⟩, hb⟩
  have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set t1 := sInf S
  have ht1 : t1 ∈ S := hS.csInf_mem hne hbdd
  have hat1 : a < t1 := by
    refine lt_of_le_of_ne ht1.1.1 fun h => ?_
    have := ht1.2
    rw [← h] at this
    exact absurd ha (not_lt.2 this)
  have hpos : ∀ t ∈ Ico a t1, 0 < g t := fun t ht => by
    by_contra h
    have hm : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht1.1.2⟩, not_lt.1 h⟩
    exact absurd (csInf_le hbdd hm) (not_le.2 ht.2)
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope g hat1 hg.continuous.continuousOn
    hg.differentiableOn
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans_le ht1.1.2⟩, hpos ξ ⟨hξ.1.le, hξ.2⟩, ?_⟩
  have hgt1 : g t1 ≤ 0 := ht1.2
  rw [hd]
  exact div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hat1)

/-- The second coordinate of `J_τ x` is `e^{-2τ} x₀`. -/
lemma saQJV_Jt_one (τ : ℝ) (x : NcJR2) :
    ncJ_hyp.Jt τ x 1 = Real.exp (-τ) * Real.exp (-τ) * x 0 := by
  change ncJ_diag (Real.exp τ) (Real.exp (-τ))
    (ncJ_rot (ncJ_diag (Real.exp (-τ)) (Real.exp τ) x)) 1 = _
  simp [ncJ_diag_apply, ncJ_rot_apply]
  ring

/-- **`J_τ - J₀` on `∂_t G + J₀ ∂_s G`**: if `τ > 0`, `(∂_s G)₁ = 0` and `(∂_t G)₀ ≠ 0`, then
`(J_τ - J₀)(∂_t G + J₀ ∂_s G) ≠ 0`. -/
lemma saQJV_hyp_ne {τ : ℝ} (hτ : 0 < τ) (u w : NcJR2) (hu : u 1 = 0) (hw : w 0 ≠ 0) :
    (ncJ_hyp.Jt τ - ncJ_hyp.Jt 0) (w + ncJ_hyp.Jt 0 u) ≠ 0 := by
  intro h
  have e := congrArg (fun z : NcJR2 => z 1) h
  have hJ0 : ∀ z : NcJR2, ncJ_hyp.Jt 0 z = ncJ_rot z := fun z => by rw [ncJ_hyp.Jt_zero]; rfl
  simp only [sub_apply, PiLp.sub_apply, saQJV_Jt_one, hJ0,
    PiLp.zero_apply] at e
  simp only [PiLp.add_apply, ncJ_rot_apply, hu] at e
  norm_num at e
  have h1 : Real.exp (-τ) * Real.exp (-τ) < 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : (Real.exp (-τ) * Real.exp (-τ) - 1) * w 0 = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact hw h3

/-- `P ≠ 0` when its argument of `Γ⁻¹` is nonzero and `Γ` is invertible. -/
lemma saQJV_corr_ne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J0 : E →L[ℝ] E}
    {Jq : E → E →L[ℝ] E} {G : ℝ × ℝ → E} {y : ℝ × ℝ}
    (hu : IsUnit (complexPart J0 (Jq (G y)) (ContinuousLinearMap.id ℝ E)))
    (h : (Jq (G y) - J0) (fderiv ℝ G y (0, 1) + J0 (fderiv ℝ G y (1, 0))) ≠ 0) :
    saQJV_corr J0 Jq G y ≠ 0 := by
  set Γ := complexPart J0 (Jq (G y)) (ContinuousLinearMap.id ℝ E)
  intro h0
  apply h
  have h1 : Ring.inverse Γ ((Jq (G y) - J0) (fderiv ℝ G y (0, 1) + J0 (fderiv ℝ G y (1, 0))))
      = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
  have h2 := congrArg Γ h1
  rw [map_zero] at h2
  rw [← h2]
  change _ = (Γ * Ring.inverse Γ) _
  rw [Ring.mul_inverse_cancel Γ hu]
  rfl

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- The glued function of `c η` has second coordinate `0`. -/
lemma saQJV_gv_one (R ϑ c : ℝ) (z : ℝ × ℝ) :
    saQW_gv stdCutoff R ϑ (c • saQX_sec) z 1 = 0 := by
  simp [saQW_gv, saQX_sec_polar_inl, saQX_sec_polar_inr, saQV_e0]

/-- Along `s = 3/2`, for `R ≥ 6`, the first coordinate of the glued function of `c η` is
`c ψ(σ(5/2, t))`. -/
lemma saQJV_gv_zero {R : ℝ} (hR : 6 ≤ R) (ϑ c t : ℝ) :
    saQW_gv stdCutoff R ϑ (c • saQX_sec) (3 / 2, t) 0 =
      c * saQX_psi (stereoCInv (-1) (expPolar (5 / 2, t))) := by
  have hb : βa stdCutoff R (3 / 2) = 1 := βa_one isCutoff_stdCutoff (by linarith)
  simp only [saQW_gv, hb, sub_self, zero_smul, add_zero, one_smul, Pi.smul_apply]
  rw [show ((3 : ℝ) / 2 + 1, t) = ((5 : ℝ) / 2, t) by norm_num, saQX_sec_polar_inl]
  simp [saQV_e0]

/-- **A point with `P(⊕_a η) ≠ 0`**: for the glued function `G` of `c η`, `c > 0`, `R ≥ 6`,
if `G` is differentiable along `s = 3/2` and `Γ` is invertible there, then for `J = ncAnyWit`
at `q = 0`, `P(G)(3/2, ξ) ≠ 0` for some `ξ ∈ (0, 1/2)`. -/
lemma saQJV_corr_ne_witness {R : ℝ} (hR : 6 ≤ R) (ϑ : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ t : ℝ, DifferentiableAt ℝ (saQW_gv stdCutoff R ϑ (c • saQX_sec)) (3 / 2, t))
    (hu : ∀ t : ℝ, IsUnit (complexPart (qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2))
      (saQJq ncAnyWit.acs (0 : NcJR2) (saQW_gv stdCutoff R ϑ (c • saQX_sec) (3 / 2, t)))
      (ContinuousLinearMap.id ℝ NcJR2))) :
    ∃ ξ ∈ Ioo (0 : ℝ) (1 / 2),
      saQJV_corr (qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2)) (saQJq ncAnyWit.acs (0 : NcJR2))
        (saQW_gv stdCutoff R ϑ (c • saQX_sec)) (3 / 2, ξ) ≠ 0 := by
  set G := saQW_gv stdCutoff R ϑ (c • saQX_sec)
  set g : ℝ → ℝ := fun t => G (3 / 2, t) 0
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((3 / 2 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) t :=
    fun t => (hasDerivAt_const t (3 / 2 : ℝ)).prodMk (hasDerivAt_id t)
  have hg : ∀ t, HasDerivAt g (fderiv ℝ G (3 / 2, t) (0, 1) 0) t := fun t =>
    ((EuclideanSpace.proj (0 : Fin 2) : NcJR2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hd t).hasFDerivAt.comp_hasDerivAt t (hline t)))
  have hg0 : 0 < g 0 := by
    change 0 < G (3 / 2, 0) 0
    rw [saQJV_gv_zero hR]; exact mul_pos hc saQX_psi_mid_pos
  have hg1 : g (1 / 2) ≤ 0 := by
    change G (3 / 2, 1 / 2) 0 ≤ 0
    rw [saQJV_gv_zero hR]; exact (mul_neg_of_pos_of_neg hc saQX_psi_mid_neg).le
  obtain ⟨ξ, hξ, hpos, hneg⟩ :=
    saQJV_mvt (fun t => (hg t).differentiableAt) (by norm_num) hg0 hg1
  refine ⟨ξ, hξ, saQJV_corr_ne (hu ξ) ?_⟩
  set y : ℝ × ℝ := (3 / 2, ξ)
  have hs1 : fderiv ℝ G y (1, 0) 1 = 0 := by
    have h1 : HasFDerivAt (fun z => G z 1)
        ((EuclideanSpace.proj (1 : Fin 2) : NcJR2 →L[ℝ] ℝ).comp (fderiv ℝ G y)) y :=
      (EuclideanSpace.proj (1 : Fin 2) : NcJR2 →L[ℝ] ℝ).hasFDerivAt.comp y (hd ξ).hasFDerivAt
    have e : (fun z => G z 1) = fun _ => (0 : ℝ) := funext fun z => saQJV_gv_one R ϑ c z
    rw [e] at h1
    have := DFunLike.congr_fun ((hasFDerivAt_const (0 : ℝ) y).unique h1) (1, 0)
    simpa using this.symm
  have ht0 : fderiv ℝ G y (0, 1) 0 ≠ 0 := by
    rw [← (hg ξ).deriv]; exact hneg.ne
  have hGy : 0 < ‖G y‖ ^ 2 := by
    have : G y ≠ 0 := fun h => by
      have : g ξ = 0 := by change G y 0 = 0; rw [h]; rfl
      linarith
    positivity
  have eq : saQJq ncAnyWit.acs (0 : NcJR2) (G y) = ncJ_hyp.Jt (‖G y‖ ^ 2) := by
    rw [saQJq_model, ncAnyWit_J]
  have e0 : qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2) = ncJ_hyp.Jt 0 := by
    have e1 : qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2) = saQJq ncAnyWit.acs (0 : NcJR2) 0 := by
      rw [saQJq, nodeQ_exp_zero]
    rw [e1, saQJq_model, ncAnyWit_J, norm_zero]
    norm_num
  rw [eq, e0]
  exact saQJV_hyp_ne hGy _ _ hs1 ht0

/-- **Witness with `P(⊕_a η) ≠ 0`**: on `Q = ℝ²` with `J = ncAnyWit` at `q = 0`, there are an
atlas with the standard neck charts and all `s₀ⱼ = 1`, gluing data, data `N` with `N.D = J̃` and
`u = 0`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a nonzero smooth section `η` represented by
`v`, meeting the hypotheses of `saQJV_section_Sa`, `saQJV_section_full` and
`saQJV_section_Sa_full`, and a point of `(1, R - 1) × S¹` at which `P(⊕_a η) ≠ 0`: there the
equation with `J` along the glued map and the frozen one differ. -/
theorem saQJV_witness_corr :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG
        (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres) (a : ℂ),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).1 = a ∧ a ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).2.1 = v ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧
      IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧
      ∃ y : ℝ × ℝ, y.1 ∈ Ioo 1 (glLength a - 1) ∧
        saQJV_corr (qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2)) (saQJq ncAnyWit.acs (0 : NcJR2))
          (saQW_gv stdCutoff (glLength a) (glTwist a) η) y ≠ 0 := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, v, c, hND, hu, ha, hR, hv, hc, -, hr⟩ :=
    saQX_exists_point (saQExt ncAnyWit.acs (0 : NcJR2)) (saQRadJ_pos ncAnyWit.acs (0 : NcJR2))
  obtain ⟨hne, hs, hcs, hm, hX, hY⟩ := saQX_props hc.ne'
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG
    ncAnyWit.acs (0 : NcJR2) x rfl ha hv hcs hr hX hY
  obtain ⟨ξ, hξ, hP⟩ := saQJV_corr_ne_witness hR _ hc
    (fun t => hd (3 / 2, t) ⟨by norm_num, by simp only; linarith⟩)
    (fun t => saQJV_isUnit ncAnyWit.acs (0 : NcJR2) (hn (3 / 2, t)))
  exact ⟨A, hsm, G, hA, hG, h1, N, x, v, c • saQX_sec, _, hND, hu, rfl, ha, hv, hs, hcs, hr, hm,
    hX, hY, hne, (3 / 2, ξ), ⟨by norm_num, by simp only; linarith⟩, hP⟩

end Witness

end GWMemoir
