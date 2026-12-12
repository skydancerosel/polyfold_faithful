import GWMemoir.P1NodeGlue
import GWMemoir.P1SmReg
import GWMemoir.NodeSaMfdMob
import GWMemoir.AreaHReg

/-!
# Regularity of the glued maps of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`, over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4), Theorem 2.49 (p. 50) and §3.1 (Definition 3.9, p. 70), for Theorem 1.12 with genus
`0`, three marked points and `Q = ℙ¹ = S²`, at the centres `u_c = M_c ∘ u₀` of the strata
`D_{ij}`.  The map of the chart over `a ≠ 0` is

  `p1NMapSa L c β a η = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹ : S_a → S²`

(`GWMemoir.P1NodeGlue`).  This file proves the field `P1NRegSa` of the object `p1NObjSa`: the
map is continuous and of class `H³_loc` at every point of `S_a`; it is also of class `C¹`.

## The two regions

Let `φ` be the chart of `S²` at `e₂`, `χ = σ₋₁` the holomorphic chart there (`‖φ‖ = 2 |χ|`,
`p1ng_norm_phi`), `R = glLength a` and `L` a local addition which is the addition of `φ` on the
disc `‖φ‖ < ρ` (`P1NAffine L ρ`).

* On `‖φ(y)‖ < ρ` the map `exp_{u₀}(η)` reads `φ ∘ u₀ + ζ`, `ζ` the section along the constant
  map `e₂` with `ζ = Γ η` near the node on the main sphere and `ζ = η` on the ghost sphere
  (`P1NGluNeck`), and
  `⊕_a exp_{u₀}(η)(y) = φ⁻¹(b(χ(y)) φ(y) + nodeSec_G ζ(y))` (`p1NGl_eq_neck`):
  a smooth term plus the convex combination of Theorem 2.49 on `ζ`, which is of class `H³_loc`
  by `sobInv_u_hloc` (the content of `memoir_glued_regular_node_sob`).
* On `‖φ(y)‖ > 2 e^{-πR}` and at `-e₂` the cut-off is `1` and `⊕_a exp_{u₀}(η) = exp_{u₀}(η)` on
  the main sphere (`p1NGl_of_far`), which is of class `H³_loc` away from the node
  (`P1NGluMain`).

For `2 e^{-πR} < ρ` the two regions cover `S²`.  The class `H³_loc` is carried through the
holomorphic diffeomorphism `Ψ_a⁻¹ = M_{c(a)}⁻¹` (`p1ngMobInv`, `p1ng_sobInvHloc_comp_diffeo`) and
through the smooth maps `φ⁻¹`, `M_c` on the target (`nodeQH_sobInvAt_comp`).

## Main statements

* `P1NGluNeck ρ d η ζ`, `P1NGluMain L η`: the two hypotheses on the section `η`; they hold for
  `η = 0` (`p1NGluNeck_zero`, `p1NGluMain_zero`).
* `P1NGluLocal u x`: near `x`, `u = T ∘ g` with `g` continuous, of class `H³_loc` at `x`, and
  `T` smooth; `P1NGluLocal.isHlocNear`, `P1NGluLocal.contMDiffAt`.
* **`p1NGlu_local`**: the map `p1NMapSa L c β a η` has this form at every point.
* **`p1NGlu_regSa`**: `P1NRegSa a (p1NMapSa L c β a η)`.
* **`p1NGlu_contMDiff`**: `p1NMapSa L c β a η` is of class `C¹`.
* `p1NGluMain.contMDiffAt`: `exp_{u₀}(η)` is `C¹` on the main sphere away from the node.

## The hypotheses

`P1NGluNeck` and `P1NGluMain` are statements on the regularity of the section `η` and are not
proved here for the sections `p1NEta x` of the points of `E_{u₀}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The chart of `S²` at `e₂` -/

/-- **`‖φ(y)‖ = 2 |χ(y)|`** for the chart `φ` of `S²` at `e₂` and the holomorphic chart
`χ = σ₋₁`. -/
lemma p1ng_norm_phi {y : S2} (hy : y ≠ -pt 2) :
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ = 2 * ‖nodeU_chart y‖ := by
  have hsq := S2_sq y
  have hy2 : 0 < 1 + (y : E3) 2 := by
    have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have h1 : (-1 : ℝ) * (y : E3) 2 ≠ 1 := hs
    have h2 : (y : E3) 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    have h3 : -1 ≤ (y : E3) 2 := by nlinarith
    rcases h3.lt_or_eq with h | h
    · linarith
    · exact absurd (by rw [← h]; norm_num) h1
  have hin : inner ℝ ((-(pt 2 : S2) : S2) : E3) (y : E3) = -(y : E3) 2 := by
    simp [pt, inner_E3]
  have hv : ‖((-(pt 2 : S2) : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  rw [extChartAt_coe]
  change ‖(OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-(pt 2 : S2)))).repr (stereographic hv y)‖ = _
  rw [LinearIsometryEquiv.norm_map, stereographic_apply, hin, norm_smul]
  have hp := Submodule.norm_sq_eq_add_norm_sq_projection (y : E3)
    (Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)})
  have hpr : ‖(Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)}).orthogonalProjectionOnto (y : E3)‖
      = |(y : E3) 2| := by
    have h := Submodule.starProjection_unit_singleton ℝ hv (y : E3)
    rw [Submodule.starProjection_apply] at h
    rw [show ‖(Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)}).orthogonalProjectionOnto (y : E3)‖ =
      ‖(((Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)}).orthogonalProjectionOnto (y : E3) : _) :
        E3)‖ from rfl, h, hin, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_neg]
  rw [hpr, norm_eq_of_mem_sphere y, sq_abs] at hp
  have hP : ‖(Submodule.span ℝ {((-(pt 2 : S2) : S2) : E3)})ᗮ.orthogonalProjectionOnto (y : E3)‖
      = Real.sqrt ((y : E3) 0 ^ 2 + (y : E3) 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    linarith
  rw [hP]
  change _ = 2 * ‖stereoC (-1) (y : E3)‖
  have hC : ‖stereoC (-1) (y : E3)‖ =
      Real.sqrt ((y : E3) 0 ^ 2 + (y : E3) 1 ^ 2) * (1 + (y : E3) 2)⁻¹ := by
    unfold stereoC
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      rw [inv_pos]; linarith)]
    have e : ((y : E3) 0 : ℂ) - (-1 : ℝ) * Complex.I * ((y : E3) 1 : ℂ) =
        ⟨(y : E3) 0, (y : E3) 1⟩ := by
      apply Complex.ext <;> simp
    rw [e, Complex.norm_def, Complex.normSq_mk]
    congr 2
    · ring_nf
    · ring_nf
  rw [hC, sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- The source of the chart at `e₂` is `S² ∖ {-e₂}`. -/
lemma p1ng_source : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source = {-(pt 2 : S2)}ᶜ := by
  rw [extChartAt_source]
  change (stereographic' 2 (-(pt 2 : S2))).source = _
  rw [stereographic'_source]

lemma p1ng_mem_source {y : S2} (hy : y ≠ -pt 2) :
    y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  rw [p1ng_source]; exact hy

lemma p1ng_symm_ne (v : E2) : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm v ≠ -pt 2 := by
  have h := (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).map_target (x := v) (by rw [S2_target]; trivial)
  rw [p1ng_source] at h
  exact h

lemma p1ng_phi_pt2 : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) = 0 := by
  have h := p1ng_norm_phi (pt_ne_neg 2)
  rw [show nodeU_chart (pt 2 : S2) = 0 from holChart_neg_pt2, norm_zero, mul_zero] at h
  exact norm_eq_zero.1 h

lemma p1ng_symm_phi {y : S2} (hy : y ≠ -pt 2) :
    (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y) = y :=
  (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv (p1ng_mem_source hy)

lemma p1ng_phi_symm (v : E2) :
    extChartAt 𝓘(ℝ, E2) (pt 2 : S2) ((extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm v) = v :=
  (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).right_inv (by rw [S2_target]; trivial)

lemma p1ng_continuous_symm : Continuous (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm := by
  have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (pt 2 : S2)
  rw [S2_target] at this
  exact continuousOn_univ.1 this

/-- The disc `{y ≠ -e₂, ‖φ(y)‖ < ρ}` is open. -/
lemma p1ng_isOpen_disc (ρ : ℝ) :
    IsOpen {y : S2 | y ≠ -pt 2 ∧ ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < ρ} := by
  have h := (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).isOpen_inter_preimage
    (isOpen_extChartAt_source (pt 2 : S2)) (isOpen_ball (x := (0 : E2)) (ε := ρ))
  convert h using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff, p1ng_source,
    mem_compl_iff, mem_singleton_iff]

/-- The closed disc `{y ≠ -e₂, ‖φ(y)‖ ≤ r}` is closed in `S²`. -/
lemma p1ng_isClosed_disc (r : ℝ) :
    IsClosed {y : S2 | y ≠ -pt 2 ∧ ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ ≤ r} := by
  have h : {y : S2 | y ≠ -pt 2 ∧ ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ ≤ r} =
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm '' closedBall (0 : E2) r := by
    ext y
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨_, mem_closedBall_zero_iff.2 hr, p1ng_symm_phi hy⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨p1ng_symm_ne v, by rw [p1ng_phi_symm]; exact mem_closedBall_zero_iff.1 hv⟩
  rw [h]
  exact ((isCompact_closedBall _ _).image p1ng_continuous_symm).isClosed

/-! ## 2. The hypotheses on the section -/

/-- **The reading of `η` near the node**: `ζ` is a section of class `(3, d)` along the constant
map `e₂` (`SobInvSec`), with values in `‖v‖ < ρ`, which is `Γ η` on the disc `‖φ‖ < ρ` of the
main sphere (`Γ` the change of the charts of `S²` from `u₀(y) = y` to `e₂`) and `η` on the ghost
sphere. -/
structure P1NGluNeck (ρ d : ℝ) (η : Section E2 twoSpheres) (ζ : twoSpheres.S → E2) : Prop where
  sob : SobInvSec 3 d ζ
  small : ∀ z, ‖ζ z‖ < ρ
  main : ∀ y : S2, y ≠ -pt 2 → ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < ρ →
    ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y))
  ghost : ∀ y : S2, ζ (Sum.inr y) = η (Sum.inr y)

/-- **The regularity of `exp_{u₀}(η)` on the main sphere away from the node**: it is continuous
there, and its reading in the chart of `S²` at its value is of class `H³_loc`. -/
structure P1NGluMain (L : LocalAddition E2 S2) (η : Section E2 twoSpheres) : Prop where
  cont : ∀ y : S2, y ≠ pt 2 → ContinuousAt (fun y' : S2 => p1NPre L η (Sum.inl y')) y
  hloc : ∀ y : S2, y ≠ pt 2 → SobInvHloc 3 (fun y' : S2 =>
    extChartAt 𝓘(ℝ, E2) (p1NPre L η (Sum.inl y)) (p1NPre L η (Sum.inl y'))) y

/-! ## 3. Local `H³` of smooth maps and under diffeomorphisms -/

section Tools

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map which is smooth on an open set is of class `H³_loc` at its points. -/
theorem p1ng_sobInvHloc_of_smooth {f : S2 → F} {O : Set S2} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f O) {x : S2} (hx : x ∈ O) : SobInvHloc 3 f x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have hκc : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [S2_target] at this
    exact continuousOn_univ.1 this
  have hU : IsOpen (κ.symm ⁻¹' O) := hO.preimage hκc
  have hT : ∀ v ∈ κ.symm ⁻¹' O, ContDiffAt ℝ ∞ (f ∘ κ.symm) v := fun v hv => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ.symm v :=
      (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (by rw [S2_target]; trivial))
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f (κ.symm v) := (hf _ hv).contMDiffAt (hO.mem_nhds hv)
    exact (h2.comp v h1).contDiffAt
  have hxU : (fun v : E2 => v) (κ x) ∈ κ.symm ⁻¹' O := by
    change κ.symm (κ x) ∈ O
    rw [κ.left_inv (mem_extChartAt_source x)]; exact hx
  exact nodeQH_sobInvAt_comp (le_refl 3) (p1sr_sobInvAt_id (κ x)) hU hxU hT

/-- **Local `H^k` is invariant under diffeomorphisms of `S²`.** -/
theorem p1ng_sobInvHloc_comp_diffeo {k : ℕ} (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    {f : S2 → F} {x : S2} (h : SobInvHloc k f (Φ x)) : SobInvHloc k (f ∘ Φ) x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set κ' := extChartAt 𝓘(ℝ, E2) (Φ x) with hκ'
  have hκc : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [S2_target] at this
    exact continuousOn_univ.1 this
  have hκt : ∀ v : E2, v ∈ κ.target := fun v => by rw [hκ, S2_target]; trivial
  have hκ't : ∀ v : E2, v ∈ κ'.target := fun v => by rw [hκ', S2_target]; trivial
  have hN : ∀ᶠ v in 𝓝 (κ x), Φ (κ.symm v) ∈ κ'.source := by
    have hc : ContinuousAt (fun v => Φ (κ.symm v)) (κ x) :=
      (Φ.continuous.comp hκc).continuousAt
    refine hc.preimage_mem_nhds ((isOpen_extChartAt_source (Φ x)).mem_nhds ?_)
    change Φ (κ.symm (κ x)) ∈ κ'.source
    rw [κ.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source _
  have hsymm : ∀ v : E2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ.symm v := fun v =>
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hκt v))
  have hsymm' : ∀ v : E2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ'.symm v := fun v =>
    (contMDiffOn_extChartAt_symm (n := ∞) (Φ x)).contMDiffAt
      ((isOpen_extChartAt_target (Φ x)).mem_nhds (hκ't v))
  have hz : (fun v => κ' (Φ (κ.symm v))) (κ x) = κ' (Φ x) := by
    change κ' (Φ (κ.symm (κ x))) = _
    rw [κ.left_inv (mem_extChartAt_source x)]
  have hcomp := SobInvAt.comp (L₁ := sobInv_LE2) (ψ := fun v => κ' (Φ (κ.symm v)))
    (φ := fun v => κ (Φ.symm (κ'.symm v))) h hz (by
      filter_upwards [hN] with v hv
      have hinv : Φ.symm (κ'.symm (κ' (Φ (κ.symm v)))) = κ.symm v := by
        rw [κ'.left_inv hv, Φ.symm_apply_apply]
      refine ⟨?_, ?_, ?_⟩
      · have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ' (Φ (κ.symm v)) :=
          contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
        exact ((h3.comp _ (Φ.contMDiff.contMDiffAt)).comp v (hsymm v)).contDiffAt
      · rw [hinv, κ.right_inv (hκt v)]
      · have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ
            (Φ.symm (κ'.symm (κ' (Φ (κ.symm v))))) := by
          rw [hinv]
          exact contMDiffAt_extChartAt' (by
            rw [← extChartAt_source 𝓘(ℝ, E2)]; exact κ.map_target (hκt v))
        have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun w => κ (Φ.symm (κ'.symm w)))
            (κ' (Φ (κ.symm v))) :=
          (h3.comp _ (Φ.symm.contMDiff.contMDiffAt)).comp _ (hsymm' _)
        exact h4.contDiffAt.differentiableAt (by simp))
  refine hcomp.congr ?_
  filter_upwards [hN] with v hv
  simp only [Function.comp_apply]
  rw [κ'.left_inv hv]

end Tools

/-! ## 4. The local form `u = T ∘ g` -/

/-- **The local form of a map `u : S² → S²` at `x`**: on an open set `O ∋ x`, `u = T ∘ g` with
`g : S² → ℝ²` continuous on `O` and of class `H³_loc` at `x`, and `T` smooth on an open set
containing `g(x)`. -/
def P1NGluLocal (u : S2 → S2) (x : S2) : Prop :=
  ∃ (g : S2 → E2) (T : E2 → S2) (U : Set E2) (O : Set S2), IsOpen U ∧ g x ∈ U ∧
    ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ T U ∧ IsOpen O ∧ x ∈ O ∧ ContinuousOn g O ∧
    SobInvHloc 3 g x ∧ ∀ x' ∈ O, u x' = T (g x')

namespace P1NGluLocal

variable {u : S2 → S2} {x : S2}

theorem continuousAt (h : P1NGluLocal u x) : ContinuousAt u x := by
  obtain ⟨g, T, U, O, hU, hgU, hT, hO, hxO, hgc, -, he⟩ := h
  have h1 : ContinuousAt (fun x' => T (g x')) x :=
    ContinuousAt.comp (g := T) ((hT.continuousOn).continuousAt (hU.mem_nhds hgU))
      (hgc.continuousAt (hO.mem_nhds hxO))
  refine h1.congr ?_
  filter_upwards [hO.mem_nhds hxO] with x' hx'
  exact (he x' hx').symm

/-- **The local form gives the library's class `H³_loc`** on the glued surface `S_a`. -/
theorem isHlocNear (h : P1NGluLocal u x) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (nodeSa_surf a ha0 ha).IsHlocNear (E := E2) 3 u x := by
  have hcont := h.continuousAt
  have hmain : SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) (u x) (u y)) x := by
    obtain ⟨g, T, U, O, hU, hgU, hT, hO, hxO, hgc, hs, he⟩ := h
    set κ := extChartAt 𝓘(ℝ, E2) x with hκ
    set ψ := extChartAt 𝓘(ℝ, E2) (u x) with hψ
    have hκc : Continuous κ.symm := by
      have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
      rw [S2_target] at this
      exact continuousOn_univ.1 this
    have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
    have hU' : IsOpen (U ∩ T ⁻¹' ψ.source) :=
      hT.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
    have hgz : (g ∘ κ.symm) (κ x) ∈ U ∩ T ⁻¹' ψ.source := by
      simp only [Function.comp_apply, hκx]
      refine ⟨hgU, ?_⟩
      change T (g x) ∈ ψ.source
      rw [← he x hxO]
      exact mem_extChartAt_source _
    have hT' : ∀ v ∈ U ∩ T ⁻¹' ψ.source, ContDiffAt ℝ ∞ (fun v => ψ (T v)) v := fun v hv => by
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ (T v) :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv.2)
      exact (h1.comp v ((hT v hv.1).contMDiffAt (hU.mem_nhds hv.1))).contDiffAt
    have hc := nodeQH_sobInvAt_comp (le_refl 3) hs hU' hgz hT'
    refine hc.congr ?_
    have hev : ∀ᶠ v in 𝓝 (κ x), κ.symm v ∈ O :=
      hκc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hκx]; exact hxO))
    filter_upwards [hev] with v hv
    simp only [Function.comp_apply]
    rw [he _ hv]
  exact p1sr_isHlocNear_of (nodeSa_surf a ha0 ha) S2_target hcont hmain

/-- **The local form gives the class `C¹`.** -/
theorem contMDiffAt (h : P1NGluLocal u x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u x := by
  obtain ⟨g, T, U, O, hU, hgU, hT, hO, hxO, hgc, hs, he⟩ := h
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have hκc : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [S2_target] at this
    exact continuousOn_univ.1 this
  have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hO' : κ.symm ⁻¹' O ∈ 𝓝 (κ x) :=
    hκc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hκx]; exact hxO))
  have h1 : ContDiffAt ℝ 1 (g ∘ κ.symm) (κ x) :=
    areaH_contDiffAt_of_sobInvAt sobInv_LE2 (le_refl 3) hO'
      (hgc.comp hκc.continuousOn fun _ h => h) hs
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 g x := by
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => (g ∘ κ.symm) (κ y)) x :=
      h1.contMDiffAt.comp x (contMDiffAt_extChartAt (n := 1))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
    simp only [Function.comp_apply, κ.left_inv hy]
  have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 T (g x) :=
    ((hT _ hgU).contMDiffAt (hU.mem_nhds hgU)).of_le (by simp)
  refine (h4.comp x h2).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hxO] with x' hx'
  exact he x' hx'

end P1NGluLocal

/-! ## 5. The Möbius map `Ψ_a⁻¹` -/

section Mob

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **`M_{c(a)}⁻¹` as a diffeomorphism of `S²`.** -/
def p1ngMobInv : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm

lemma p1ngMobInv_apply (y : S2) : p1ngMobInv ha0 ha y = nodeSa_mobInv (nodeSa_c a) y := by
  change (nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).toEquiv.symm y = _
  rw [Equiv.symm_apply_eq]
  change y = nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) _
  rw [nodeSaMfd_mobC_apply, nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)]

lemma p1ngMobInv_symm_apply (y : S2) :
    (p1ngMobInv ha0 ha).symm y = nodeSa_mob (nodeSa_c a) y :=
  nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y

end Mob

/-! ## 6. The glued map in the two regions -/

section Glue

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}

/-- On the disc `‖φ‖ < ρ` of the main sphere, `φ ∘ exp_{u₀}(η) = φ + ζ`. -/
lemma p1ng_pre_inl (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ) {y : S2} (hy : y ≠ -pt 2)
    (hρ : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < ρ) :
    p1NPre L η (Sum.inl y) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∧
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre L η (Sum.inl y)) =
        extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y + ζ (Sum.inl y) := by
  obtain ⟨-, h1, h2⟩ := hL.2 y (η (Sum.inl y)) (p1ng_mem_source hy) hρ
    (by rw [← hN.main y hy hρ]; exact hN.small _)
  rw [hN.main y hy hρ]
  exact ⟨h1, h2⟩

/-- On the ghost sphere, `φ ∘ exp_{u₀}(η) = ζ`. -/
lemma p1ng_pre_inr (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ) (y : S2) :
    p1NPre L η (Sum.inr y) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∧
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre L η (Sum.inr y)) = ζ (Sum.inr y) := by
  have hv : tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (η (Sum.inr y)) =
      η (Sum.inr y) := tangentCoordChange_self (mem_extChartAt_source _)
  obtain ⟨-, h1, h2⟩ := hL.2 (pt 2) (η (Sum.inr y)) (mem_extChartAt_source _)
    (by rw [p1ng_phi_pt2, norm_zero]; exact hL.1)
    (by rw [hv, ← hN.ghost y]; exact hN.small _)
  rw [hv, p1ng_phi_pt2, zero_add] at h2
  exact ⟨h1, h2.trans (hN.ghost y).symm⟩

/-- **The glued map on the disc `‖φ‖ < ρ`**:
`⊕_a exp_{u₀}(η)(y) = φ⁻¹(b(χ(y)) φ(y) + nodeSec_G ζ(y))`. -/
theorem p1NGl_eq_neck (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ) (β : ℝ → ℝ) (a : ℂ)
    {y : S2} (hy : y ≠ -pt 2) (hρ : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < ρ) :
    p1NGl β a (p1NPre L η) y = (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (nodeSec_b β (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y +
        nodeSec_G β a ζ y) := by
  obtain ⟨hl1, hl2⟩ := p1ng_pre_inl hL hN hy hρ
  by_cases hb : nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · have h0 : nodeU_chart y ≠ 0 := by
      intro h
      rw [h, nodeSec_b, if_pos rfl] at hb
      exact zero_ne_one hb
    rw [p1NGl_of_one _ hb]
    simp only [nodeSec_G, if_neg hy, if_neg h0, hb, one_smul, sub_self, zero_smul, add_zero]
    rw [← hl2, (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hl1]
  · rw [p1NGl, if_neg (not_or.2 ⟨hy, hb⟩)]
    congr 1
    simp only [nodeSec_G, if_neg hy]
    split_ifs with h0
    · rw [(p1ng_pre_inr hL hN _).2, h0, nodeSec_b, if_pos rfl, zero_smul, zero_add]
    · rw [hl2, (p1ng_pre_inr hL hN _).2, smul_add, add_assoc]

/-- **The glued map away from the neck**: at `-e₂` and on `‖φ‖ > 2 e^{-πR}` it is
`exp_{u₀}(η)` on the main sphere. -/
theorem p1NGl_of_far {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (W : twoSpheres.S → S2) {y : S2}
    (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) <
      ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖) : p1NGl β a W y = W (Sum.inl y) := by
  by_cases hy : y = -pt 2
  · exact if_pos (Or.inl hy)
  · have h' := h.resolve_left hy
    rw [p1ng_norm_phi hy] at h'
    have hpos : 0 < ‖nodeU_chart y‖ := lt_of_le_of_lt (Real.exp_pos _).le (by linarith)
    exact p1NGl_of_one W (nodeSec_b_eq_one hβ (norm_pos_iff.1 hpos) (by linarith))

/-- `y ↦ b(χ(y)) φ(y)` is smooth on `S² ∖ {-e₂}`. -/
lemma p1ng_contMDiffAt_bphi {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) {y : S2} (hy : y ≠ -pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : S2 =>
      nodeSec_b β R (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y) y := by
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hb : ContDiffAt ℝ ∞ (nodeSec_b β R) (nodeU_chart y) := by
    by_cases h0 : nodeU_chart y = 0
    · rw [h0]
      have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) 0 := contDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
        (Real.exp_pos (-2 * Real.pi * (R / 2 + 2)))] with w hw
      exact nodeSec_b_eq_zero hβ (mem_ball_zero_iff.1 hw).le
    · exact nodeSec_contDiffAt_b hβ h0
  have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) y :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ng_mem_source hy)
  exact (hb.contMDiffAt.comp y hχ).smul hφ

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hL : P1NAffine L ρ) (c : p1Conf3) {a : ℂ} (ha0 : a ≠ 0)
  (ha : ‖a‖ < 1 / 2) (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ)
  (hN : P1NGluNeck ρ d η ζ) (hM : P1NGluMain L η)

include hβ hL hρ hN hM ha0 ha in
/-- **The local form of the glued map**: at every point of `S_a` the map
`M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` is `T ∘ g` with `g` of class `H³_loc` and `T` smooth, for
`2 e^{-πR} < ρ`, `R = glLength a`. -/
theorem p1NGlu_local (x : S2) : P1NGluLocal (p1NMapSa L c β a η) x := by
  set Φ := p1ngMobInv ha0 ha with hΦdef
  have hΦ : ∀ y, nodeSa_mobInv (nodeSa_c a) y = Φ y := fun y => (p1ngMobInv_apply ha0 ha y).symm
  have hu : ∀ x', p1NMapSa L c β a η x' = p1Mob c (p1NGl β a (p1NPre L η) (Φ x')) := fun x' => by
    simp only [p1NMapSa, Function.comp_apply, hΦ]
  set φ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hφ
  by_cases hA : Φ x ≠ -pt 2 ∧ ‖φ (Φ x)‖ < ρ
  · -- the neck and the ghost part
    set V₂ : Set S2 := {y | y ≠ -pt 2 ∧ ‖φ y‖ < ρ} with hV₂
    have hV₂o : IsOpen V₂ := p1ng_isOpen_disc ρ
    have hO : IsOpen (Φ ⁻¹' V₂) := hV₂o.preimage Φ.continuous
    set B : S2 → E2 := fun y => nodeSec_b β (glLength a) (nodeU_chart y) • φ y with hB
    have hBs : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ B V₂ := fun y hy =>
      (p1ng_contMDiffAt_bphi hβ (glLength a) hy.1).contMDiffWithinAt
    have hBΦ : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (B ∘ Φ) (Φ ⁻¹' V₂) :=
      hBs.comp Φ.contMDiff.contMDiffOn fun _ h => h
    have hT : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v : E2 => p1Mob c (φ.symm v)) univ := by
      have h1 := contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E2)) (pt 2 : S2)
      rw [S2_target] at h1
      exact (contMDiff_p1Mob_left c).comp_contMDiffOn h1
    have hsu := sobInv_u_hloc hβ ha0 ha (0 : E2) hN.sob x
    have hcu : Continuous (nodeSec_u β a (0 : E2) ζ) :=
      ((memoir_glued_regular_node_sob hβ (0 : E2) hN.sob).2 a ha0 ha).2.2.1
    refine ⟨fun x' => B (Φ x') + nodeSec_u β a (0 : E2) ζ x', fun v => p1Mob c (φ.symm v), univ,
      Φ ⁻¹' V₂, isOpen_univ, trivial, hT, hO, hA, hBΦ.continuousOn.add hcu.continuousOn,
      (p1ng_sobInvHloc_of_smooth hO hBΦ hA).add hsu, fun x' hx' => ?_⟩
    rw [hu, p1NGl_eq_neck hL hN β a hx'.1 hx'.2]
    simp only [nodeSec_u, zero_add, hΦ, hB, hφ]
  · -- the main part
    set Kd : Set S2 := {y | y ≠ -pt 2 ∧ ‖φ y‖ ≤ 2 * Real.exp (-Real.pi * glLength a)} with hKd
    have hKc : IsClosed Kd := p1ng_isClosed_disc _
    have hfar : ∀ y, y ∉ Kd → y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φ y‖ :=
      fun y hy => by
        by_cases h : y = -pt 2
        · exact Or.inl h
        · exact Or.inr (not_le.1 fun h' => hy ⟨h, h'⟩)
    have hx : Φ x ∉ Kd := fun h => hA ⟨h.1, lt_of_le_of_lt h.2 hρ⟩
    have h2K : (pt 2 : S2) ∈ Kd :=
      ⟨pt_ne_neg 2, by rw [hφ, p1ng_phi_pt2, norm_zero]; positivity⟩
    have hne : ∀ y, y ∉ Kd → y ≠ pt 2 := fun y hy h => hy (h ▸ h2K)
    set Wm : S2 → S2 := fun y => p1NPre L η (Sum.inl y) with hWm
    set ψ := extChartAt 𝓘(ℝ, E2) (Wm (Φ x)) with hψ
    have hWc : ContinuousOn Wm Kdᶜ := fun y hy => (hM.cont y (hne y hy)).continuousWithinAt
    have hO₂ : IsOpen (Kdᶜ ∩ Wm ⁻¹' ψ.source) :=
      hWc.isOpen_inter_preimage hKc.isOpen_compl (isOpen_extChartAt_source _)
    have hO : IsOpen (Φ ⁻¹' (Kdᶜ ∩ Wm ⁻¹' ψ.source)) := hO₂.preimage Φ.continuous
    have hT : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v : E2 => p1Mob c (ψ.symm v)) univ := by
      have h1 := contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E2)) (Wm (Φ x))
      rw [S2_target] at h1
      exact (contMDiff_p1Mob_left c).comp_contMDiffOn h1
    have hgc : ContinuousOn (fun x' => ψ (Wm (Φ x'))) (Φ ⁻¹' (Kdᶜ ∩ Wm ⁻¹' ψ.source)) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (Wm (Φ x))).comp
        ((hWc.comp Φ.continuous.continuousOn fun _ h => h.1)) fun _ h => h.2
    refine ⟨fun x' => ψ (Wm (Φ x')), fun v => p1Mob c (ψ.symm v), univ,
      Φ ⁻¹' (Kdᶜ ∩ Wm ⁻¹' ψ.source), isOpen_univ, trivial, hT, hO,
      ⟨hx, mem_extChartAt_source _⟩, hgc,
      p1ng_sobInvHloc_comp_diffeo Φ (hM.hloc (Φ x) (hne _ hx)), fun x' hx' => ?_⟩
    rw [hu, p1NGl_of_far hβ a _ (hfar _ hx'.1)]
    change _ = p1Mob c (ψ.symm (ψ (Wm (Φ x'))))
    rw [ψ.left_inv hx'.2]

include hβ hL hρ hN hM ha0 ha in
/-- **The glued map over `a ≠ 0` has the regularity of the objects**: `M_c ∘ ⊕_a exp_{u₀}(η) ∘
Ψ_a⁻¹` is continuous and of class `H³_loc` at every point of `S_a`, for `2 e^{-πR} < ρ`. -/
theorem p1NGlu_regSa : P1NRegSa a ha0 ha (p1NMapSa L c β a η) where
  continuous := continuous_iff_continuousAt.2 fun x =>
    (p1NGlu_local hβ hL c ha0 ha hρ hN hM x).continuousAt
  regular x := (p1NGlu_local hβ hL c ha0 ha hρ hN hM x).isHlocNear ha0 ha

include hβ hL hρ hN hM ha0 ha in
/-- **The glued map over `a ≠ 0` is of class `C¹`.** -/
theorem p1NGlu_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1NMapSa L c β a η) := fun x =>
  (p1NGlu_local hβ hL c ha0 ha hρ hN hM x).contMDiffAt

/-- **`exp_{u₀}(η)` is `C¹` on the main sphere away from the node.** -/
theorem P1NGluMain.contMDiffAt (hM : P1NGluMain L η) {y : S2} (hy : y ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y' : S2 => p1NPre L η (Sum.inl y')) y := by
  set Wm : S2 → S2 := fun y => p1NPre L η (Sum.inl y) with hWm
  set ψ := extChartAt 𝓘(ℝ, E2) (Wm y) with hψ
  have hWc : ContinuousOn Wm {(pt 2 : S2)}ᶜ := fun y hy => (hM.cont y hy).continuousWithinAt
  have hO : IsOpen ({(pt 2 : S2)}ᶜ ∩ Wm ⁻¹' ψ.source) :=
    hWc.isOpen_inter_preimage isOpen_compl_singleton (isOpen_extChartAt_source _)
  have hT : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun v : E2 => ψ.symm v) univ := by
    have h1 := contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E2)) (Wm y)
    rw [S2_target] at h1
    exact h1
  have h : P1NGluLocal Wm y :=
    ⟨fun y' => ψ (Wm y'), fun v => ψ.symm v, univ, {(pt 2 : S2)}ᶜ ∩ Wm ⁻¹' ψ.source, isOpen_univ,
      trivial, hT, hO, ⟨hy, mem_extChartAt_source _⟩,
      (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (Wm y)).comp (hWc.mono inter_subset_left)
        fun _ h => h.2,
      hM.hloc y hy, fun y' hy' => (ψ.left_inv hy'.2).symm⟩
  exact h.contMDiffAt

end Glue

/-! ## 7. The hypotheses at `η = 0` -/

/-- The hypothesis `P1NGluNeck` holds for `η = 0`, `ζ = 0`. -/
theorem p1NGluNeck_zero {ρ d : ℝ} (hρ : 0 < ρ) (hd : d < 2 * Real.pi) :
    P1NGluNeck ρ d (0 : Section E2 twoSpheres) (0 : twoSpheres.S → E2) where
  sob := sobInvSec_of_smooth ⟨contMDiff_const, contMDiff_const⟩ hd
  small _ := by simpa using hρ
  main y _ _ := by
    change (0 : E2) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (0 : E2)
    rw [map_zero]
  ghost _ := rfl

/-- The hypothesis `P1NGluMain` holds for `η = 0`. -/
theorem p1NGluMain_zero (L : LocalAddition E2 S2) :
    P1NGluMain L (0 : Section E2 twoSpheres) where
  cont y _ := by
    rw [p1NPre_zero]
    exact continuousAt_id
  hloc y _ := by
    rw [p1NPre_zero]
    change SobInvHloc 3 (fun y' : S2 => extChartAt 𝓘(ℝ, E2) y y') y
    exact p1ng_sobInvHloc_of_smooth (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y)
      (fun z hz => (contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hz)).contMDiffWithinAt)
      (mem_extChartAt_source _)

end GWMemoir
