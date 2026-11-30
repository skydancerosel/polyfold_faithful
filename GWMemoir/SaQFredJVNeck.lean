import GWMemoir.SaQFredJV

/-!
# The first equation (4.18) on the neck with `J` varying along the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.17), (4.19)
(pp. 115–116) at a ≠ 0, on `(1, R - 1) × S¹` of the neck `Z_a`, for the constant map `u ≡ q`, the
standard neck charts with all `s₀ⱼ = 1`, and `J` read in the chart at `q`.

## Reading

The memoir's first equation (4.19) at `v_a = 0` is
`⊕̂_a ξ = Γ(h_a, 0)⁻¹ ½ (∂_s h_a + J(h_a) ∂_t h_a)`, with `J` varying along `h_a = ⊕_a η`.  The
formalized section uses `J(q)` on the neck (`saQW_section_neck`).  With
`GWMemoir.SaQFredJV`, on `(1, R - 1) × S¹` the formalized `⊕̂_a f̃(a, η)` is the memoir's
expression `Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s)` for the glued map `w_a = exp_q(⊕_a η)` minus the
quadratic term `P(⊕_a η)` of `saQJV_corr` (`saQJV_section_neck`), and it is
`Γ_{w_a→q} ∂̄_J(w_a)(∂_s) - ½ (J^q(⊕_a η) - J(q)) ∂_t ⊕_a η` (`saQJV_section_neck_op`).

Through `Ψ_a`, `saQSN_dbar_cyl` holds for any `J` on `Q`; read in the chart at `q` it gives
`Γ_{w→q} ∂̄_J(V)(Ψ_a(s, t)) TΨ_a(∂_s) = ½ (∂_s + J^q(G) ∂_t) G` for `V ∘ Ψ_a = exp_q ∘ G` near
`(s, t)`, and the two vanish together (`saQJV_dbar_Sa`).

## Main results

* **`saQJV_section_neck`**, **`saQJV_section_neck_op`**: the frozen neck section as the
  memoir's varying-`J` expression minus a perturbation, a.e. on `(1, R - 1) × S¹`.
* **`saQJV_dbar_Sa`**: `∂̄_J(V) ∘ TΨ_a` on `Z_a` with `J` varying, read in the chart at `q`.
* **`saQJV_section_Sa_partial`**: for any `V` with `V ∘ Ψ_a = exp_q(⊕_a η)` on the open neck
  and differentiable there, `⊕̂_a f̃(a, η) = Γ⁻¹ Γ_{w→q} ∂̄_J(V)(Ψ_a) TΨ_a(∂_s) - P(⊕_a η)` a.e.
  on `(1, R - 1) × S¹`, and `(∂_s + J^q(⊕_a η) ∂_t) ⊕_a η` vanishes exactly where `∂̄_J(V)` does.
* **`saQJV_witness_nonconst`**: the hypotheses of `saQJV_section_neck` hold on `Q = ℝ²` with
  `J = ncAnyWit` at `q = 0`, a point of `O_q` with `a ≠ 0` and a nonzero smooth section, and
  `J^q(⊕_a η) ≠ J(q)` at a point of `(1, R - 1) × S¹`.

## What this file leaves open

* The end strips `(0, 1) × S¹` and `(R - 1, R) × S¹`, with the cut-off factor of
  `saQX_section_neck_full`.
* The sc-smallness of `η ↦ P(⊕_a η)` as a map of the neck blocks; here only the pointwise
  quadratic bound `saQJV_corr_bound` is proved.
* A map `V` as in `saQJV_section_Sa_partial` for a nonzero `η`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `∂̄_J` along `Ψ_a` on the neck, with `J` varying, in the chart at `q` -/

section Psi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- For `w = exp_q ∘ G = V ∘ Ψ_a` near `(s, t)`, `∂̄_J(w)(∂_s) = ∂̄_J(V)(Ψ_a(s, t)) TΨ_a(∂_s)`. -/
lemma saQJV_dbarS_eq {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (J : AlmostComplexStructure E Q)
    {q : Q} {G : ℝ × ℝ → E} {V : S2 → Q} {y : ℝ × ℝ}
    (hg : (fun z => nodeQ_exp q (G z)) =ᶠ[𝓝 y] V ∘ saQSN_P a)
    (hV : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a y)) :
    saQW_dbarS J (fun z => nodeQ_exp q (G z)) y =
      (nodeSa_surf a ha0 ha).dbar J V (saQSN_P a y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)) := by
  have k := (saQSN_dbar_cyl ha0 ha J hg hV).1
  change (1 / 2 : ℝ) • saQSN_cr (J.J (nodeQ_exp q (G y)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => nodeQ_exp q (G z)) y) = _
  rw [k, smul_smul]
  norm_num

lemma saQJV_ev {a : ℂ} {g : ℝ × ℝ → Q} {V : S2 → Q}
    (hV : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) → V (saQSN_P a z) = g z) {y : ℝ × ℝ}
    (hy : y.1 ∈ Ioo 0 (glLength a)) : g =ᶠ[𝓝 y] V ∘ saQSN_P a := by
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hy] with z hz
  exact (hV z hz).symm

/-- **`∂̄_J` along `Ψ_a` on the neck with `J` varying, in the chart at `q`**: if
`V ∘ Ψ_a = exp_q ∘ G` near `(s, t)`, `V` is differentiable at `Ψ_a(s, t)`, `G` at `(s, t)`, and
`‖G‖ < r_q`, then `Γ_{w→q} ∂̄_J(V)(Ψ_a(s, t)) TΨ_a(∂_s) = ½ (∂_s G + J^q(G) ∂_t G)`, and
`∂_s G + J^q(G) ∂_t G = 0` exactly when `∂̄_J(V)(Ψ_a(s, t)) = 0`. -/
theorem saQJV_dbar_Sa {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (J : AlmostComplexStructure E Q)
    {q : Q} {G : ℝ × ℝ → E} {V : S2 → Q} {y : ℝ × ℝ}
    (hg : (fun z => nodeQ_exp q (G z)) =ᶠ[𝓝 y] V ∘ saQSN_P a)
    (hV : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a y))
    (hd : DifferentiableAt ℝ G y) (hs : ‖G y‖ < nodeQ_r E q) :
    tangentCoordChange 𝓘(ℝ, E) (nodeQ_exp q (G y)) q (nodeQ_exp q (G y))
        ((nodeSa_surf a ha0 ha).dbar J V (saQSN_P a y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0))) =
        (1 / 2 : ℝ) • saQJV_op (saQJq J q) G y ∧
      (saQJV_op (saQJq J q) G y = 0 ↔ (nodeSa_surf a ha0 ha).dbar J V (saQSN_P a y) = 0) := by
  have e1 := saQJV_dbar_chart J hd hs
  rw [saQJV_dbarS_eq ha0 ha J hg hV] at e1
  refine ⟨e1, ?_⟩
  set w := nodeQ_exp q (G y)
  have hp : w ∈ (extChartAt 𝓘(ℝ, E) q).source := nodeQ_exp_mem_source hs
  have hpp : w ∈ (extChartAt 𝓘(ℝ, E) w).source := mem_extChartAt_source _
  have hinj : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) w q w x = 0 → x = 0 := fun x hx => by
    have h := congrArg (tangentCoordChange 𝓘(ℝ, E) q w w) hx
    rwa [tangentCoordChange_comp ⟨⟨hpp, hp⟩, hpp⟩, tangentCoordChange_self hpp, map_zero] at h
  have k := saQSN_dbar_cyl ha0 ha J hg hV
  rw [← k.2]
  constructor
  · intro h0
    rw [h0, smul_zero] at e1
    rw [k.1, hinj _ e1, smul_zero]
  · intro h0
    rw [k.1] at h0
    have h1 : (nodeSa_surf a ha0 ha).dbar J V (saQSN_P a y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)) = 0 :=
      (smul_eq_zero.1 h0).resolve_left (by norm_num)
    rw [h1, map_zero] at e1
    exact (smul_eq_zero.1 e1.symm).resolve_left (by norm_num)

end Psi

/-! ## 2. The first equation (4.18) on `(1, R - 1) × S¹` -/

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

/-- The common setting: `R > 2`, `‖⊕_a η‖ < ρ`, and `⊕_a η` differentiable on the open neck. -/
lemma saQJV_setting (x : OQ) {a : ℂ}
    (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) :
    2 < glLength a ∧
      (∀ y, ‖saQW_gv stdCutoff (glLength a) (glTwist a) η y‖ < saQExtRad J q) ∧
      ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
        DifferentiableAt ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y := by
  have hsmall : ∀ y, ‖η y‖ < saQExtRad J q := by
    subst hxv
    exact fun y => saQ_norm_lt hc hr x.2 y
  have hR : 2 < glLength a := by
    have ha0 := (mem_saBU_of_mem_saO N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG x.1.2).trans_le
      (saA2_le_a0 hG)
    rw [hxa] at ha0
    have := four_lt_glLength ha (ha0.trans_le (glA0_le_half hG)); linarith
  have hgv := saQW_gv_contDiffOn isCutoff_stdCutoff (glLength a) (glTwist a) hX hY
  refine ⟨hR, saQW_gv_norm_lt isCutoff_stdCutoff _ _ hsmall, fun y hyO => ?_⟩
  exact (hgv.contDiffAt (((isOpen_Ioo).preimage continuous_fst).mem_nhds hyO)).differentiableAt
    (by simp)

/-- **The neck section as the memoir's expression with `J` varying, minus `P`**: in the setting
of `saQW_section_neck`, with `η` continuous, almost everywhere on `(1, R - 1) × S¹`, in every
coordinate, `⊕̂_a f̃(a, η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(w_a)(∂_s) - P(⊕_a η)` for the glued map
`w_a = exp_q(⊕_a η)`, read in the chart at `q`, with `P` the quadratic term `saQJV_corr`. -/
theorem saQJV_section_neck (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (Ring.inverse (complexPart (qJMat J q q)
            (qJMat J q (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)))
            (ContinuousLinearMap.id ℝ E))
          (tangentCoordChange 𝓘(ℝ, E)
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
            (saQW_dbarS J (fun z => nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z))
              y)) -
          saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η)
            y) := by
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  filter_upwards [saQW_section_neck N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm
    hX hY k] with y hy hyI
  have hyO : y.1 ∈ Ioo 0 (glLength a) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  rw [hy hyI, saQJV_dbar_memoir J (hd y hyO) (hn y), add_sub_cancel_right]

/-- **The neck section as `Γ_{w→q} ∂̄_J(w_a)(∂_s)` minus the `J`-difference**: in the setting of
`saQJV_section_neck`, almost everywhere on `(1, R - 1) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = Γ_{w_a→q} ∂̄_J(w_a)(∂_s) - ½ (J^q(⊕_a η) - J(q)) ∂_t ⊕_a η`. -/
theorem saQJV_section_neck_op (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 1 (glLength a - 1) →
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
          (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
            k (FN ((x.1 : OO) : (linFamDom SE) 0)).1) y =
        crd k (tangentCoordChange 𝓘(ℝ, E)
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y)) q
            (nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η y))
            (saQW_dbarS J (fun z => nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z))
              y) -
          (1 / 2 : ℝ) • (saQJq J q (saQW_gv stdCutoff (glLength a) (glTwist a) η y) - qJMat J q q)
            (fderiv ℝ (saQW_gv stdCutoff (glLength a) (glTwist a) η) y (0, 1))) := by
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  filter_upwards [saQW_section_neck N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hr hm
    hX hY k] with y hy hyI
  have hyO : y.1 ∈ Ioo 0 (glLength a) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  rw [hy hyI, saQJV_dbar_chart J (hd y hyO) ((hn y).trans (saQExtRad_lt J q)),
    saQJV_op_eq (saQJq J q) (qJMat J q q)]
  congr 1
  unfold saQSN_cr
  module

/-- **The neck section through `Ψ_a` with `J` varying**: in the setting of `saQJV_section_neck`,
for any `V : S² → Q` with `V ∘ Ψ_a = exp_q(⊕_a η)` on the open neck and differentiable there,
almost everywhere on `(1, R - 1) × S¹`, in every coordinate,
`⊕̂_a f̃(a, η) = Γ(w_a, q)⁻¹ Γ_{w_a→q} ∂̄_J(V)(Ψ_a(s, t)) TΨ_a(∂_s) - P(⊕_a η)`; and on the open
neck `(∂_s + J^q(⊕_a η) ∂_t) ⊕_a η` vanishes exactly where `∂̄_J(V)` does.  Such a `V` for a
nonzero `η` is a hypothesis here. -/
theorem saQJV_section_Sa_partial (h1 : ∀ j, A.s0 j = 1) (hND : N.D = saQExt J q) (x : OQ)
    {a : ℂ} (hxa : ((x.1 : OO) : (linFamDom SE) 0).1 = a) (ha : a ≠ 0)
    {v : (blocks A δ h0 hmono) 0} (hxv : ((x.1 : OO) : (linFamDom SE) 0).2.1 = v)
    {η : Section E twoSpheres} (hc : IsContSection (fun _ => (0 : E)) η) (hr : IsRep η v)
    (hm : IsMatchingSection twoSpheres η)
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (k : Fin (Module.finrank ℝ E))
    {V : S2 → Q} (hV : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      V (saQSN_P a z) = nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z))
    (hVd : ∀ z : ℝ × ℝ, z.1 ∈ Ioo 0 (glLength a) →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (saQSN_P a z)) :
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
              J V (saQSN_P a y) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (saQSN_P a) y (1, 0)))) -
          saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η)
            y)) ∧
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength a) →
      (saQJV_op (saQJq J q) (saQW_gv stdCutoff (glLength a) (glTwist a) η) y = 0 ↔
        (nodeSa_surf a ha (saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa)).dbar
          J V (saQSN_P a y) = 0) := by
  have hah := saQSN_norm_half N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa
  obtain ⟨-, hn, hd⟩ := saQJV_setting N hsm G δ h0 hmono hA hδ hδ0 hG J q x hxa ha hxv hc hr
    hX hY
  have hev := fun (y : ℝ × ℝ) (hy : y.1 ∈ Ioo 0 (glLength a)) =>
    saQJV_ev (g := fun z => nodeQ_exp q (saQW_gv stdCutoff (glLength a) (glTwist a) η z)) hV hy
  refine ⟨?_, fun y hy => (saQJV_dbar_Sa ha hah J (hev y hy) (hVd y hy) (hd y hy)
    ((hn y).trans (saQExtRad_lt J q))).2⟩
  filter_upwards [saQJV_section_neck N hsm G δ h0 hmono hA hδ hδ0 hG J q h1 hND x hxa ha hxv hc
    hr hm hX hY k] with y hy hyI
  have hyO : y.1 ∈ Ioo 0 (glLength a) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  rw [hy hyI, saQJV_dbarS_eq ha hah J (hev y hyO) (hVd y hyO)]

end Section

/-! ## 3. The witness -/

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-- **Witness, with `J` varying along the glued map**: on `Q = ℝ²` with `J = ncAnyWit` at
`q = 0`, there are an atlas with the standard neck charts and all `s₀ⱼ = 1`, gluing data, data
`N` with `N.D = J̃` and `u = 0`, a point `(a, v)` of `O_q` with `a ≠ 0`, and a nonzero smooth
section `η` represented by `v`, so that `saQJV_section_neck`, `saQJV_section_neck_op` apply; and
at a point of `(1, R - 1) × S¹`, `J^q(⊕_a η) ≠ J(q)`: the structure along the glued map is not
the frozen one there. -/
theorem saQJV_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG
        (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
          0).2.1 = v ∧
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧
      ∃ y : ℝ × ℝ,
        y.1 ∈ Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb
          saQX_wp hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb
            saQX_wp hG)) 0).1 - 1) ∧
        saQJq ncAnyWit.acs (0 : NcJR2) (saQW_gv stdCutoff
            (glLength ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp
              hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb
                saQX_wp hG)) 0).1)
            (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp
              hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb
                saQX_wp hG)) 0).1) η y) ≠
          qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2) := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, v, η, hND, hu, ha, hv, hc, hr, hm, hX, hY, hne, -,
    ⟨y, y', hy, hy', hyy⟩, -⟩ := saQX_witness_nonconst
  refine ⟨A, hsm, G, hA, hG, h1, N, x, v, η, hND, hu, ha, hv, hc, hr, hm, hX, hY, hne, ?_⟩
  have e0 : qJMat ncAnyWit.acs (0 : NcJR2) (0 : NcJR2) = ncAnyWit.acs.J 0 := by
    rw [← saQJq_model, saQJq, nodeQ_exp_zero]
  rw [e0]
  set R := glLength ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp
    hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
      0).1
  set ϑ := glTwist ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp
    hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
      0).1
  by_cases h : saQW_gv stdCutoff R ϑ η y = 0
  · have h' : saQW_gv stdCutoff R ϑ η y' ≠ 0 := fun h' => hyy (h.trans h'.symm)
    exact ⟨y', hy', by rw [saQJq_model]; exact ncAnyWit_J_ne_zero h'⟩
  · exact ⟨y, hy, by rw [saQJq_model]; exact ncAnyWit_J_ne_zero h⟩

end GWMemoir
