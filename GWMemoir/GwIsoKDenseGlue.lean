import GWMemoir.LinearCRNodesDenseOp

/-!
# Neck charts on one sphere: the partition and the changes of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66, the norm of
`H^{3,δ₀}_c(S, u*TQ)` from disc charts and polar coordinates at the nodal points), for a surface
whose necks need not have disjoint chart sources, as at the self-node `sphereNode`, where both
points of the nodal pair lie on one sphere.

The changes of charts between discs and necks of `GWMemoir.GlueDataNodes` and the partition
`∑ ρ_i + ∑ χ_j = 1` of `GWMemoir.LinearCRNodesDenseCoef` are stated there under `GlueCharts`,
whose neck charts have pairwise disjoint sources.  On one sphere two holomorphic charts onto `ℂ`
cannot have disjoint sources, so we record instead (`gwIsoKD_Charts`) that the support of the
neck function `χ_{j'}` misses the part `s ≥ s₀` of every other neck `j` and its nodal point.
The proofs are those of the two files above.

* `gwIsoKD_Charts A`: the neck charts are onto `ℂ`, smooth with smooth inverses, the closed
  discs avoid the nodal points, and the neck functions are separated as above.
* `gwIsoKD_exists_Dn`, `gwIsoKD_exists_Dd`: the changes of charts from the discs to the necks and
  back, cut along `t` into two pieces.
* `gwIsoKD_chiSN_polar_cross`, `gwIsoKD_chiSN_node`: on the part `s ≥ s₀` of the neck `j` the
  neck functions are `χ_j(s)` and `0`.
* **`gwIsoKD_exists_rho`**: the partition `ρ_i = (1 - ∑ χ_j) τ_i` with `ρ_i ∘ σ_j = 0` for
  `s ≥ s₀ + 1`.
* `gwIsoKD_contDiff_bNf`, `gwIsoKD_bNf_mul`, `gwIsoKD_contDiff_bDf`, `gwIsoKD_bDf_mul`: the
  coefficients `β χ_j τ_a / β(s - s₀)` and `cut(t) τ_a β(s - s₀) ρ_i(σ) / β(ψ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The conditions on the neck charts -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q}

/-- **The conditions on the neck charts**: onto `ℂ`, smooth with smooth inverses, the closed
discs `r² ≤ 1/8` off the nodal points, and the support of the neck function of `j'` off the
nodal point and the part `s ≥ s₀` of every other neck `j`. -/
structure gwIsoKD_Charts (A : SectionAtlas (E := E) X (fun _ => q)) : Prop where
  target : ∀ j, (A.hol j).target = univ
  smooth : ∀ j, ∀ y ∈ (A.hol j).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.hol j) y
  smooth_symm : ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.hol j).symm
  avoid : ∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j
  sep : ∀ j j', j' ≠ j → ∀ p : ℝ × ℝ, A.s0 j ≤ p.1 →
    X.polar (A.hol j) p ∉ zSet (A.hol j') (A.s0 j')
  sepN : ∀ j j', j' ≠ j → A.node j ∉ zSet (A.hol j') (A.s0 j')

/-- Disjoint neck sources give the separation. -/
theorem gwIsoKD_Charts.of_glueCharts {A : SectionAtlas (E := E) X (fun _ => q)}
    (H : GlueCharts A) : gwIsoKD_Charts A where
  target := H.target
  smooth := H.smooth
  smooth_symm := H.smooth_symm
  avoid := H.avoid
  sep j j' h p _ hz := Set.disjoint_left.1 (H.disjoint j' j h) (zSet_sub (H.target j') hz)
    (X.polar_mem_source (by rw [H.target j]; trivial))
  sepN j j' h hz := Set.disjoint_left.1 (H.disjoint j' j h) (zSet_sub (H.target j') hz)
    (A.isHol j).1

variable {A : SectionAtlas (E := E) X (fun _ => q)} (H : gwIsoKD_Charts A)
include H

lemma gwIsoKD_contMDiff_polarSh (j : Fin A.nn) (α β : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (polarSh A j α β) :=
  (H.smooth_symm j).comp (contDiff_expPolar_sh α β).contMDiff

lemma gwIsoKD_continuous_polarSh (j : Fin A.nn) (α β : ℝ) : Continuous (polarSh A j α β) :=
  (gwIsoKD_contMDiff_polarSh H j α β).continuous

lemma gwIsoKD_polarSh_mem_source (j : Fin A.nn) (α β : ℝ) (y : ℝ × ℝ) :
    polarSh A j α β y ∈ (A.hol j).source :=
  X.polar_mem_source (by rw [H.target j]; trivial)

lemma gwIsoKD_hol_polarSh (j : Fin A.nn) (α β : ℝ) (y : ℝ × ℝ) :
    A.hol j (polarSh A j α β y) = expPolar (y.1 + α, y.2 + β) :=
  (A.hol j).right_inv (by rw [H.target j]; trivial)

/-- The disc coordinates of the shifted polar coordinates are smooth where they are defined. -/
lemma gwIsoKD_contDiffAt_chart_polarSh (z : X.S) (ε : ℝ) (j : Fin A.nn) (α β : ℝ) {y : ℝ × ℝ}
    (hy : polarSh A j α β y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ContDiffAt ℝ ∞ (fun y => placeInv z ε (extChartAt 𝓘(ℝ, E2) z (polarSh A j α β y))) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (polarSh A j α β y) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  have h2 := contMDiffAt_iff_contDiffAt.1 (h1.comp y (gwIsoKD_contMDiff_polarSh H j α β y))
  exact (contDiff_placeInv z ε).contDiffAt.comp y h2

variable (hT : ChartsOnto X)
include hT

lemma gwIsoKD_contDiffAt_wN (i : Fin A.nd) (j : Fin A.nn) {p : ℝ × ℝ}
    (hp : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) : ContDiffAt ℝ ∞ (wN A i j) p :=
  contMDiffAt_iff_contDiffAt.1 ((H.smooth j _ hp).comp p ((contMDiff_discPt hT _ _) p))

omit H in
lemma gwIsoKD_continuousOn_wN (i : Fin A.nd) (j : Fin A.nn) :
    ContinuousOn (wN A i j) (X.discPt (A.center i) (A.ε i) ⁻¹' (A.hol j).source) :=
  (A.hol j).continuousOn.comp (continuous_discPt hT _ _).continuousOn fun _ hp => hp

lemma gwIsoKD_wN_ne_zero {i : Fin A.nd} {j : Fin A.nn} {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (hs : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) : wN A i j p ≠ 0 := by
  intro h0
  obtain ⟨hn, hn0, -⟩ := A.isHol j
  exact H.avoid i p hp j ((A.hol j).injOn hs hn (h0.trans hn0.symm))

end Charts

/-! ## 2. From the discs to the necks -/

section DiscNeck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))

variable {A} (H : gwIsoKD_Charts A) (hT : ChartsOnto X)
include H

lemma gwIsoKD_polarSh_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hs : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) (hw : wN A i j p ≠ 0) :
    polarSh A j (A.s0 j) (-thetaN a) (fDn A i j a p) = X.discPt (A.center i) (A.ε i) p := by
  set ζ := cSgn a * wN A i j p
  have hζ : ζ ≠ 0 := mul_ne_zero (cSgn_ne_zero a) hw
  have e : ((fDn A i j a p).1 + A.s0 j, (fDn A i j a p).2 + -thetaN a) =
      ((logE ζ).1, (logE ζ).2 + 1 / 2 - thetaN a) := by
    simp only [fDn, Prod.fst_add, Prod.snd_add]; ext <;> simp <;> ring
  rw [polarSh, NodalSurface.polar_eq, e, expPolar_theta, expPolar_logE hζ, ← mul_assoc,
    cSgn_mul_self, one_mul, wN, (A.hol j).left_inv hs]

lemma gwIsoKD_fDn_fst (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) (p : ℝ × ℝ) :
    (fDn A i j a p).1 = lamN (A.s0 j) (wN A i j p) := by
  simp only [fDn, Prod.fst_add, logE, Complex.log_re, norm_cSgn_mul, lamN]
  ring

include hT

lemma gwIsoKD_isOpen_UDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : IsOpen (UDn A i j a) :=
  ((A.hol j).isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage
    (continuous_const.mul continuous_id))).preimage (continuous_discPt hT _ _)

lemma gwIsoKD_isClosed_KDn_aux (j : Fin A.nn) (a : Fin 2) :
    IsClosed (tsupport (chiSN (A.hol j) (A.s0 j)) ∩ A.hol j ⁻¹' secT a) :=
  ContinuousOn.preimage_isClosed_of_isClosed ((A.hol j).continuousOn.mono
    ((tsupport_chiSN_sub (H.smooth_symm j).continuous).trans (zSet_sub (H.target j))))
    (isClosed_tsupport _) (isClosed_secT a)

lemma gwIsoKD_isCompact_KDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : IsCompact (KDn A i j a) :=
  isCompact_closedDisc.inter_right
    ((gwIsoKD_isClosed_KDn_aux H hT j a).preimage (continuous_discPt hT _ _))

lemma gwIsoKD_mem_source_of_tsupport {j : Fin A.nn} {y : X.S}
    (hy : y ∈ tsupport (chiSN (A.hol j) (A.s0 j))) : y ∈ (A.hol j).source :=
  zSet_sub (H.target j) (tsupport_chiSN_sub (H.smooth_symm j).continuous hy)

lemma gwIsoKD_KDn_sub_UDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    KDn A i j a ⊆ UDn A i j a := by
  rintro p ⟨hp, hs, ha⟩
  have hsrc := gwIsoKD_mem_source_of_tsupport H hT hs
  exact ⟨hsrc, slit_of_mem_secT ha (gwIsoKD_wN_ne_zero H hT hp hsrc)⟩

lemma gwIsoKD_contDiffAt_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ UDn A i j a) : ContDiffAt ℝ ∞ (fDn A i j a) p := by
  have hw := gwIsoKD_contDiffAt_wN H hT i j hp.1
  exact ((contDiffAt_logE hp.2).comp p (contDiffAt_const.mul hw)).add contDiffAt_const

lemma gwIsoKD_gDn_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ} (hp : p ∈ UDn A i j a) :
    gDn A i j a (fDn A i j a p) = p := by
  have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hp.2
  have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  rw [gDn, gwIsoKD_polarSh_fDn H a hp.1 hw, extChartAt_discPt hT, placeInv_place _ (A.ε_pos i).ne']

lemma gwIsoKD_differentiableAt_gDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ UDn A i j a) : DifferentiableAt ℝ (gDn A i j a) (fDn A i j a p) := by
  have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hp.2
  have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  have hs : polarSh A j (A.s0 j) (-thetaN a) (fDn A i j a p) ∈
      (extChartAt 𝓘(ℝ, E2) (A.center i)).source := by
    rw [gwIsoKD_polarSh_fDn H a hp.1 hw]; exact discPt_mem_source hT _ _ _
  exact (gwIsoKD_contDiffAt_chart_polarSh H _ _ j _ _ hs).differentiableAt (by simp)

lemma gwIsoKD_mapsTo_fDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    MapsTo (fDn A i j a) (UDn A i j a) openStrip := fun p hp => by
  refine ⟨mem_univ _, ?_⟩
  have : (logE (cSgn a * wN A i j p)).2 + 1 / 2 ∈ Ioo (0 : ℝ) 1 := logE_snd_mem hp.2
  simpa [fDn] using this

/-- **The change of charts from the disc `i` to the neck `j`, piece `a`.** -/
theorem gwIsoKD_exists_Dn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    ∃ D : ChartChange, D.K = KDn A i j a ∧ ∀ p ∈ D.K, D.ψ p = fDn A i j a p := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (gwIsoKD_isCompact_KDn H hT i j a)
    (fun p hp => closedDisc_sub hp.1) (gwIsoKD_isOpen_UDn H hT i j a)
    (gwIsoKD_KDn_sub_UDn H hT i j a)
    (fun p hp => (gwIsoKD_contDiffAt_fDn H hT a hp).contDiffWithinAt)
    (fun p hp => gwIsoKD_gDn_fDn H hT a hp) (fun p hp => gwIsoKD_differentiableAt_gDn H hT a
      (gwIsoKD_KDn_sub_UDn H hT i j a hp))
    ((gwIsoKD_mapsTo_fDn H hT i j a).mono_left (gwIsoKD_KDn_sub_UDn H hT i j a))
  exact ⟨D, hK, fun p hp => hψ p (hK ▸ hp)⟩

lemma gwIsoKD_contDiff_chiSN_discPt (i : Fin A.nd) (j : Fin A.nn) :
    ContDiff ℝ ∞ fun p => chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) :=
  contMDiff_iff_contDiff.1 ((contMDiff_chiSN (H.target j) (H.smooth_symm j).continuous
    (H.smooth j)).comp (contMDiff_discPt hT _ _))

lemma gwIsoKD_lamN_pos_of_mem' {i : Fin A.nd} {j : Fin A.nn} {p : ℝ × ℝ} (h1 : p ∈ closedDisc)
    (h2 : X.discPt (A.center i) (A.ε i) p ∈ tsupport (chiSN (A.hol j) (A.s0 j))) :
    X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source ∧ wN A i j p ≠ 0 ∧
      ‖wN A i j p‖ < Real.exp (-2 * Real.pi * A.s0 j) := by
  have hsrc := gwIsoKD_mem_source_of_tsupport H hT h2
  have hz := tsupport_chiSN_sub (H.smooth_symm j).continuous h2
  exact ⟨hsrc, gwIsoKD_wN_ne_zero H hT h1 hsrc,
    (norm_le_of_mem_zSet (H.target j) hz).trans_lt (rN_lt _)⟩

lemma gwIsoKD_contDiff_bNf (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    ContDiff ℝ ∞ (bNf A i j a) := by
  set y := X.discPt (A.center i) (A.ε i)
  set V : Set (ℝ × ℝ) := y ⁻¹' ((A.hol j).source ∩
    A.hol j ⁻¹' {ζ | ζ ≠ 0 ∧ ‖ζ‖ < Real.exp (-2 * Real.pi * A.s0 j)})
  have hVo : IsOpen V := ((A.hol j).isOpen_inter_preimage (isOpen_ne.inter
    (isOpen_lt continuous_norm continuous_const))).preimage (continuous_discPt hT _ _)
  set W : Set (ℝ × ℝ) := (closedDisc ∩ y ⁻¹' tsupport (chiSN (A.hol j) (A.s0 j)))ᶜ
  have hWo : IsOpen W := (isCompact_closedDisc.isClosed.inter
    ((isClosed_tsupport _).preimage (continuous_discPt hT _ _))).isOpen_compl
  refine contDiff_of_open_cover hVo hWo (fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ W
    · exact Or.inr hp
    · left
      rw [mem_compl_iff, not_not] at hp
      obtain ⟨h1, h2, h3⟩ := gwIsoKD_lamN_pos_of_mem' H hT hp.1 hp.2
      exact ⟨h1, h2, h3⟩
  · intro p hp
    obtain ⟨hsrc, hne, hlt⟩ := hp
    have hw := gwIsoKD_contDiffAt_wN H hT i j hsrc
    have hpos := lamN_pos hne hlt
    refine ContDiffAt.contDiffWithinAt ?_
    have hden : ContDiffAt ℝ ∞
        (fun p => Real.smoothTransition (lamN (A.s0 j) (wN A i j p))) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_lamN (A.s0 j) (ζ := wN A i j p) hne).comp p hw)
    have htau : ContDiffAt ℝ ∞ (fun p => tauAng a (wN A i j p)) p :=
      (contDiffAt_tauW a (ζ := wN A i j p) hne).comp p hw
    exact (contDiff_discCut.contDiffAt.mul (gwIsoKD_contDiff_chiSN_discPt H hT i j).contDiffAt).mul
      (htau.div hden (Real.smoothTransition.pos_of_pos hpos).ne')
  · intro p hp
    rw [mem_compl_iff, mem_inter_iff, not_and_or] at hp
    rcases hp with hp | hp
    · simp [bNf, discCut_eq_zero hp]
    · simp [bNf, y, image_eq_zero_of_notMem_tsupport hp]

lemma gwIsoKD_tsupport_bNf_sub (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    tsupport (bNf A i j a) ⊆ KDn A i j a := by
  refine closure_minimal (fun p hp => mem_KDn_of_ne' (a := a) ?_)
    (gwIsoKD_isCompact_KDn H hT i j a).isClosed
  intro h
  apply hp
  rcases mul_eq_zero.1 h with h' | h'
  · simp [bNf, h']
  · simp [bNf, h']

lemma gwIsoKD_bNf_mul {i : Fin A.nd} {j : Fin A.nn} {a : Fin 2} {D : ChartChange}
    (hDK : D.K = KDn A i j a) (hDψ : ∀ p ∈ D.K, D.ψ p = fDn A i j a p) (p : ℝ × ℝ) :
    bNf A i j a p * Real.smoothTransition (D.ψ p).1 =
      discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        tauAng a (wN A i j p) := by
  by_cases h : discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
      tauAng a (wN A i j p) = 0
  · rw [h]
    rcases mul_eq_zero.1 h with h' | h'
    · simp [bNf, h']
    · simp [bNf, h']
  · have hK := mem_KDn_of_ne' h
    obtain ⟨h12, -⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
    obtain ⟨-, hne, hlt⟩ := gwIsoKD_lamN_pos_of_mem' H hT
      (discD_sub_closedDisc (discD_of_discCut_ne h1)) (subset_tsupport _ h2)
    have hpos := Real.smoothTransition.pos_of_pos (lamN_pos hne hlt)
    rw [hDψ p (hDK ▸ hK), gwIsoKD_fDn_fst H, bNf, mul_assoc, div_mul_cancel₀ _ hpos.ne']

end DiscNeck

/-! ## 3. From the necks to the discs -/

section NeckDisc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))

variable {A} (H : gwIsoKD_Charts A) (hT : ChartsOnto X)
include H

lemma gwIsoKD_discPt_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : polarSh A j 0 (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source) :
    X.discPt (A.center i) (A.ε i) (fDd A j i a y) = polarSh A j 0 (thetaN a) y :=
  discPt_placeInv (A.ε_pos i).ne' hy

lemma gwIsoKD_cSgn_wN_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : polarSh A j 0 (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source) :
    cSgn a * wN A i j (fDd A j i a y) = expPolar (y.1 + 0, y.2 - 1 / 2) := by
  rw [wN, gwIsoKD_discPt_fDd H a hy, gwIsoKD_hol_polarSh H, cSgn_expPolar_theta]

include hT

lemma gwIsoKD_isOpen_UDd (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) : IsOpen (UDd A j i a) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_extChartAt_source _).preimage (gwIsoKD_continuous_polarSh H j 0 _))

lemma gwIsoKD_isCompact_KDd (j : Fin A.nn) (a : Fin 2) (ρ : X.S → ℝ) :
    IsCompact (KDd A j a ρ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_tsupport ρ).preimage (gwIsoKD_continuous_polarSh H j 0 _))

lemma gwIsoKD_KDd_sub_UDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) : KDd A j a ρ ⊆ UDd A j i a := by
  rintro y ⟨⟨-, h1, h2⟩, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, (hρ h3).1⟩

lemma gwIsoKD_KDd_sub_strip (j : Fin A.nn) (a : Fin 2) (ρ : X.S → ℝ) :
    KDd A j a ρ ⊆ openStrip := by
  rintro y ⟨⟨-, h1, h2⟩, -⟩
  exact ⟨mem_univ _, by linarith, by linarith⟩

lemma gwIsoKD_gDd_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ} (hy : y ∈ UDd A j i a) :
    gDd A j i a (fDd A j i a y) = y := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  rw [gDd, gwIsoKD_cSgn_wN_fDd H a hs, logE_expPolar (by linarith) (by linarith)]
  ext <;> simp

lemma gwIsoKD_differentiableAt_gDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : y ∈ UDd A j i a) : DifferentiableAt ℝ (gDd A j i a) (fDd A j i a y) := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  have hsrc : X.discPt (A.center i) (A.ε i) (fDd A j i a y) ∈ (A.hol j).source := by
    rw [gwIsoKD_discPt_fDd H a hs]; exact gwIsoKD_polarSh_mem_source H j 0 _ y
  have hw := gwIsoKD_contDiffAt_wN H hT i j hsrc
  have hsl : cSgn a * wN A i j (fDd A j i a y) ∈ Complex.slitPlane := by
    rw [gwIsoKD_cSgn_wN_fDd H a hs]; exact expPolar_mem_slitPlane (by linarith) (by linarith)
  have hm : ContDiffAt ℝ ∞ (fun p => cSgn a * wN A i j p) (fDd A j i a y) :=
    contDiffAt_const.mul hw
  exact ((ContDiffAt.comp (fDd A j i a y) (g := logE) (f := fun p => cSgn a * wN A i j p)
    (contDiffAt_logE hsl) hm).add contDiffAt_const).differentiableAt (by simp)

lemma gwIsoKD_mapsTo_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) :
    MapsTo (fDd A j i a) (KDd A j a ρ) openStrip := fun _ hy =>
  discD_sub (hρ hy.2).2

/-- **The change of charts from the neck `j` to the disc `i`, piece `a`.** -/
theorem gwIsoKD_exists_Dd (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) :
    ∃ D : ChartChange, D.K = KDd A j a ρ ∧ ∀ y ∈ D.K, D.ψ y = fDd A j i a y := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (gwIsoKD_isCompact_KDd H hT j a ρ)
    (gwIsoKD_KDd_sub_strip H hT j a ρ) (gwIsoKD_isOpen_UDd H hT j i a)
    (gwIsoKD_KDd_sub_UDd H hT a hρ)
    (fun y hy => (gwIsoKD_contDiffAt_chart_polarSh H _ _ j 0 _ hy.2).contDiffWithinAt)
    (fun y hy => gwIsoKD_gDd_fDd H hT a hy)
    (fun y hy => gwIsoKD_differentiableAt_gDd H hT a (gwIsoKD_KDd_sub_UDd H hT a hρ hy))
    (gwIsoKD_mapsTo_fDd H hT a hρ)
  exact ⟨D, hK, fun y hy => hψ y (hK ▸ hy)⟩

lemma gwIsoKD_contDiff_bDf (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2)
    (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) : ContDiff ℝ ∞ (bDf A j i a ρ) := by
  set V : Set (ℝ × ℝ) := polarSh A j 0 (thetaN a) ⁻¹' discSet (A.center i) (A.ε i)
  have hVo : IsOpen V := (isOpen_discSet _ _).preimage (gwIsoKD_continuous_polarSh H j 0 _)
  set W : Set (ℝ × ℝ) := (polarSh A j 0 (thetaN a) ⁻¹' tsupport ρ)ᶜ
  have hWo : IsOpen W :=
    ((isClosed_tsupport _).preimage (gwIsoKD_continuous_polarSh H j 0 _)).isOpen_compl
  have hN : ContDiff ℝ ∞ (nDf A j a ρ) := by
    have hρc : ContDiff ℝ ∞ fun y => ρ (polarSh A j 0 (thetaN a) y) :=
      contMDiff_iff_contDiff.1 (ρ.contMDiff.comp (gwIsoKD_contMDiff_polarSh H j 0 _))
    exact (((contDiff_cutT.comp contDiff_snd).mul
      ((contDiff_tauT a).comp (contDiff_snd.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))).mul hρc
  refine contDiff_of_open_cover hVo hWo (fun y => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_cases h : y ∈ W
    · exact Or.inr h
    · exact Or.inl (hρ (not_not.1 h))
  · have hf := gwIsoKD_contDiffAt_chart_polarSh H (A.center i) (A.ε i) j 0 (thetaN a) hy.1
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos hy.2
    exact (hN.contDiffAt.div (contDiff_discCut.contDiffAt.comp y hf) hpos.ne').contDiffWithinAt
  · simp [bDf, nDf, image_eq_zero_of_notMem_tsupport hy]

lemma gwIsoKD_tsupport_bDf_sub (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) {ρ : X.S → ℝ}
    (hρn : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → ρ (X.polar (A.hol j) p) = 0) :
    tsupport (bDf A j i a ρ) ⊆ KDd A j a ρ := by
  refine closure_minimal (fun y hy => mem_KDd_of_ne' hρn ?_)
    ((gwIsoKD_isCompact_KDd H hT j a ρ).isClosed)
  intro h
  exact hy (by simp [bDf, h])

lemma gwIsoKD_bDf_mul {j : Fin A.nn} {i : Fin A.nd} {a : Fin 2} {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i))
    (hρn : ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 → ρ (X.polar (A.hol j) p) = 0) {D : ChartChange}
    (hDK : D.K = KDd A j a ρ) (hDψ : ∀ y ∈ D.K, D.ψ y = fDd A j i a y) (y : ℝ × ℝ) :
    bDf A j i a ρ y * discCut (D.ψ y) = nDf A j a ρ y := by
  by_cases h : nDf A j a ρ y = 0
  · simp [bDf, h]
  · have hK := mem_KDd_of_ne' hρn h
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos (hρ hK.2).2
    rw [hDψ y (hDK ▸ hK), bDf, div_mul_cancel₀ _ hpos.ne']


omit hT in
lemma gwIsoKD_polarSh_shT (j : Fin A.nn) (a : Fin 2) (x : ℝ × ℝ) :
    polarSh A j 0 (thetaN a) (Neck.shT 0 (thetaN a) x) = X.polar (A.hol j) x := by
  obtain ⟨k, hk⟩ := Neck.rot_int (thetaN a) x.2
  have e : ((Neck.shT 0 (thetaN a) x).1 + 0, (Neck.shT 0 (thetaN a) x).2 + thetaN a) =
      (x.1, x.2 + k) := by
    simp only [Neck.shT, sub_zero, add_zero, hk]; ext <;> simp; ring
  rw [polarSh, e, polar_add_int]

end NeckDisc

/-! ## 4. The neck functions on the necks -/

section NeckFns

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (H : gwIsoKD_Charts A) (hT : ChartsOnto X)

/-- The neck functions as smooth functions on the surface. -/
def gwIsoKD_chiSb (j : Fin A.nn) : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯ :=
  ⟨chiSN (A.hol j) (A.s0 j),
    contMDiff_chiSN (H.target j) (H.smooth_symm j).continuous (H.smooth j)⟩

include H

/-- On the part `s ≥ s₀` of the neck `j` the neck functions are `χ_j(s)` and `0`. -/
lemma gwIsoKD_chiSN_polar_cross (j j' : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) =
      if j' = j then chiN (A.s0 j) p.1 else 0 := by
  split_ifs with h
  · subst h; exact chiSN_polar (H.target j') p
  · by_contra hc
    exact H.sep j j' h p hp (mem_zSet_of_chiSN_ne hc)

/-- At the nodal point `x_j` the neck functions are `1` and `0`. -/
lemma gwIsoKD_chiSN_node (j j' : Fin A.nn) :
    chiSN (A.hol j') (A.s0 j') (A.node j) = if j' = j then 1 else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨hn, hn0, -⟩ := A.isHol j'
    rw [chiSN_of_mem hn, hn0, norm_zero, gN_eq_one (by norm_num; positivity)]
  · by_contra hc
    exact H.sepN j j' h (mem_zSet_of_chiSN_ne hc)

lemma gwIsoKD_sum_chiSN_polar (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    ∑ j', chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) = chiN (A.s0 j) p.1 := by
  simp only [gwIsoKD_chiSN_polar_cross H j _ hp, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma gwIsoKD_sum_chiSN_node (j : Fin A.nn) :
    ∑ j', chiSN (A.hol j') (A.s0 j') (A.node j) = 1 := by
  simp only [gwIsoKD_chiSN_node H j, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma gwIsoKD_support_sub_core :
    support (fun y => 1 - ∑ j, chiSN (A.hol j) (A.s0 j) y) ⊆ coreSet A := by
  intro y hy
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, h | ⟨p, hp, rfl⟩⟩
  · exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
  · exfalso; apply hy
    rw [h]
    change 1 - ∑ j', chiSN (A.hol j') (A.s0 j') (A.node j) = 0
    rw [gwIsoKD_sum_chiSN_node H, sub_self]
  · exfalso; apply hy
    change 1 - ∑ j', chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) = 0
    rw [gwIsoKD_sum_chiSN_polar H j (by linarith), chiN_one hp, sub_self]

include hT

/-- **The partition of unity**: `ρ_i = (1 - ∑ χ_j) τ_i`, with `ρ_i ∘ σ_j = 0` for
`s ≥ s₀ + 1`. -/
theorem gwIsoKD_exists_rho : ∃ ρ : Fin A.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯,
    (∀ i, tsupport (ρ i) ⊆ discSet (A.center i) (A.ε i)) ∧
      (∀ y, ∑ i, ρ i y + ∑ j, chiSN (A.hol j) (A.s0 j) y = 1) ∧
      ∀ i j (p : ℝ × ℝ), A.s0 j + 1 ≤ p.1 → ρ i (X.polar (A.hol j) p) = 0 := by
  set S : X.S → ℝ := fun y => ∑ j, chiSN (A.hol j) (A.s0 j) y with hSdef
  have hS : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ S :=
    contMDiff_finsetSum fun j _ => (gwIsoKD_chiSb H j).contMDiff
  have hC : tsupport (fun y => 1 - S y) ⊆ ⋃ i, discSet (A.center i) (A.ε i) :=
    (closure_minimal (gwIsoKD_support_sub_core H) (isClosed_coreSet hT)).trans
      (core_sub_discSet hT)
  obtain ⟨τ, hτ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_tsupport _)
    (fun i => discSet (A.center i) (A.ε i)) (fun i => isOpen_discSet _ _) hC
  have hm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y => (1 - S y) * τ i y := fun i =>
    (contMDiff_const.sub hS).mul (τ i).contMDiff
  refine ⟨fun i => ⟨fun y => (1 - S y) * τ i y, hm i⟩, fun i => ?_, fun y => ?_,
    fun i j p hp => ?_⟩
  · exact (tsupport_mul_subset_right (f := fun y => 1 - S y) (g := τ i)).trans (hτ i)
  · change ∑ i, (1 - S y) * τ i y + S y = 1
    by_cases hy : y ∈ tsupport (fun y => 1 - S y)
    · have h := τ.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h
      rw [← Finset.mul_sum, h, mul_one, sub_add_cancel]
    · have h0 : 1 - S y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => 1 - S y) hy
      simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]
      linarith
  · change (1 - S _) * τ i _ = 0
    have hS1 : S (X.polar (A.hol j) p) = 1 := by
      change ∑ j', chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) = 1
      rw [gwIsoKD_sum_chiSN_polar H j (by linarith), chiN_one hp]
    rw [hS1, sub_self, zero_mul]

end NeckFns

end GWMemoir
