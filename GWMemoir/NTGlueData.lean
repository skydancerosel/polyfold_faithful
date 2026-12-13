import GWMemoir.GlueDataNodes

/-!
# Gluing data with necks on atlases whose neck caps are disjoint

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (Proposition 4.23,
p. 118, level `0`, `a = 0`), continuing `GWMemoir.GlueDataNodes`.

In `GWMemoir.GlueDataNodes` the condition `GlueCharts.disjoint` (pairwise disjoint sources of the
neck charts) enters the construction of `GlueDataN` only through `sum_chiSN_of_mem` (hence
`support_sub_core` and `exists_rho_neck`) and `chiSN_polar_cross` (the field `χS_polar`).  Both
only read the neck charts on the closed caps `|φ_j| ≤ e^{-2π s₀_j}`; the other lemmas
(`exists_Dn`, `exists_Dd`, the coefficients `cNf`, `cDf`) do not read `disjoint`.  Two charts
onto `ℂ` centred at the two nodal points `±e₂` of one component of a tree of spheres have
overlapping sources, so `GlueCharts` excludes every tree with a component carrying two nodal
points; the caps are disjoint as soon as `s₀ > 0`.

* `ntGlueCap A j`: the closed cap `φ_j⁻¹(|w| ≤ e^{-2π s₀_j})` of the neck `j`.
* `NTGlueCharts A`: `GlueCharts` with `disjoint` replaced by disjointness of the caps
  (`NTGlueCharts.capDisjoint`); `GlueCharts.ntGlue`: every `GlueCharts` atlas satisfies it.
* The lemmas of §§5–7 of `GWMemoir.GlueDataNodes` under `NTGlueCharts` (namespace `NTGlue`,
  same names and proofs: they read only `target`, `smooth`, `smooth_symm`, `avoid`).
* `NTGlue.sum_chiSN_of_mem_cap`, `NTGlue.chiSN_polar_cross`, `NTGlue.exists_rho_neck`, and
  **`NTGlue.exists_glueDataN_KDd`**: gluing data `G : GlueDataN A` whose changes of charts from
  the necks to the discs are the `KDd`-pieces, so `(G.Dd j i a).K ⊆ [s₀, s₀ + 1] × _`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Def

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))

/-- The closed cap `φ_j⁻¹(|w| ≤ e^{-2π s₀_j})` of the neck `j`: the nodal point and the polar
coordinates `σ_j(s, t)`, `s ≥ s₀_j`. -/
def ntGlueCap (j : Fin A.nn) : Set X.S :=
  {y | y ∈ (A.hol j).source ∧ ‖A.hol j y‖ ≤ Real.exp (-2 * Real.pi * A.s0 j)}

/-- **The conditions on an atlas under which we build gluing data, with disjoint caps**: the
neck charts are onto `ℂ`, smooth with smooth inverses, their closed caps `ntGlueCap` are pairwise
disjoint, and the closed discs `r² ≤ 1/8` avoid the nodal points. -/
structure NTGlueCharts : Prop where
  target : ∀ j, (A.hol j).target = univ
  smooth : ∀ j, ∀ y ∈ (A.hol j).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.hol j) y
  smooth_symm : ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.hol j).symm
  capDisjoint : ∀ j j', j ≠ j' → Disjoint (ntGlueCap A j) (ntGlueCap A j')
  avoid : ∀ i, ∀ p ∈ closedDisc, ∀ j, X.discPt (A.center i) (A.ε i) p ≠ A.node j

variable {A}

/-- `GlueCharts` implies `NTGlueCharts`: disjoint sources have disjoint caps. -/
theorem GlueCharts.ntGlue (H : GlueCharts A) : NTGlueCharts A where
  target := H.target
  smooth := H.smooth
  smooth_symm := H.smooth_symm
  capDisjoint j j' h := (H.disjoint j j' h).mono (fun _ hy => hy.1) (fun _ hy => hy.1)
  avoid := H.avoid

end Def

namespace NTGlue

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (H : NTGlueCharts A)
include H

lemma contMDiff_polarSh (j : Fin A.nn) (α β : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (polarSh A j α β) :=
  (H.smooth_symm j).comp (contDiff_expPolar_sh α β).contMDiff

lemma continuous_polarSh (j : Fin A.nn) (α β : ℝ) : Continuous (polarSh A j α β) :=
  (contMDiff_polarSh H j α β).continuous

lemma polarSh_mem_source (j : Fin A.nn) (α β : ℝ) (y : ℝ × ℝ) :
    polarSh A j α β y ∈ (A.hol j).source :=
  X.polar_mem_source (by rw [H.target j]; trivial)

lemma hol_polarSh (j : Fin A.nn) (α β : ℝ) (y : ℝ × ℝ) :
    A.hol j (polarSh A j α β y) = expPolar (y.1 + α, y.2 + β) :=
  (A.hol j).right_inv (by rw [H.target j]; trivial)

/-- The disc coordinates of the shifted polar coordinates are smooth where they are defined. -/
lemma contDiffAt_chart_polarSh (z : X.S) (ε : ℝ) (j : Fin A.nn) (α β : ℝ) {y : ℝ × ℝ}
    (hy : polarSh A j α β y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    ContDiffAt ℝ ∞ (fun y => placeInv z ε (extChartAt 𝓘(ℝ, E2) z (polarSh A j α β y))) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) (polarSh A j α β y) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  have h2 := contMDiffAt_iff_contDiffAt.1 (h1.comp y (contMDiff_polarSh H j α β y))
  exact (contDiff_placeInv z ε).contDiffAt.comp y h2

variable (hT : ChartsOnto X)
include hT

lemma contDiffAt_wN (i : Fin A.nd) (j : Fin A.nn) {p : ℝ × ℝ}
    (hp : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) : ContDiffAt ℝ ∞ (wN A i j) p :=
  contMDiffAt_iff_contDiffAt.1 ((H.smooth j _ hp).comp p ((contMDiff_discPt hT _ _) p))

omit H in
lemma continuousOn_wN (i : Fin A.nd) (j : Fin A.nn) :
    ContinuousOn (wN A i j) (X.discPt (A.center i) (A.ε i) ⁻¹' (A.hol j).source) :=
  (A.hol j).continuousOn.comp (continuous_discPt hT _ _).continuousOn fun _ hp => hp

lemma wN_ne_zero {i : Fin A.nd} {j : Fin A.nn} {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (hs : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) : wN A i j p ≠ 0 := by
  intro h0
  obtain ⟨hn, hn0, -⟩ := A.isHol j
  exact H.avoid i p hp j ((A.hol j).injOn hs hn (h0.trans hn0.symm))


end Charts

section DiscNeck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (H : NTGlueCharts A) (hT : ChartsOnto X)
include H

lemma polarSh_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hs : X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source) (hw : wN A i j p ≠ 0) :
    polarSh A j (A.s0 j) (-thetaN a) (fDn A i j a p) = X.discPt (A.center i) (A.ε i) p := by
  set ζ := cSgn a * wN A i j p
  have hζ : ζ ≠ 0 := mul_ne_zero (cSgn_ne_zero a) hw
  have e : ((fDn A i j a p).1 + A.s0 j, (fDn A i j a p).2 + -thetaN a) =
      ((logE ζ).1, (logE ζ).2 + 1 / 2 - thetaN a) := by
    simp only [fDn, Prod.fst_add, Prod.snd_add]; ext <;> simp <;> ring
  rw [polarSh, NodalSurface.polar_eq, e, expPolar_theta, expPolar_logE hζ, ← mul_assoc,
    cSgn_mul_self, one_mul, wN, (A.hol j).left_inv hs]

lemma fDn_fst (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) (p : ℝ × ℝ) :
    (fDn A i j a p).1 = lamN (A.s0 j) (wN A i j p) := by
  simp only [fDn, Prod.fst_add, logE, Complex.log_re, norm_cSgn_mul, lamN]
  ring

include hT

lemma isOpen_UDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : IsOpen (UDn A i j a) :=
  ((A.hol j).isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage
    (continuous_const.mul continuous_id))).preimage (continuous_discPt hT _ _)

lemma isClosed_KDn_aux (j : Fin A.nn) (a : Fin 2) :
    IsClosed (tsupport (chiSN (A.hol j) (A.s0 j)) ∩ A.hol j ⁻¹' secT a) :=
  ContinuousOn.preimage_isClosed_of_isClosed ((A.hol j).continuousOn.mono
    ((tsupport_chiSN_sub (H.smooth_symm j).continuous).trans (zSet_sub (H.target j))))
    (isClosed_tsupport _) (isClosed_secT a)

lemma isCompact_KDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : IsCompact (KDn A i j a) :=
  isCompact_closedDisc.inter_right ((isClosed_KDn_aux H hT j a).preimage (continuous_discPt hT _ _))

lemma mem_source_of_tsupport {j : Fin A.nn} {y : X.S}
    (hy : y ∈ tsupport (chiSN (A.hol j) (A.s0 j))) : y ∈ (A.hol j).source :=
  zSet_sub (H.target j) (tsupport_chiSN_sub (H.smooth_symm j).continuous hy)

lemma KDn_sub_UDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) : KDn A i j a ⊆ UDn A i j a := by
  rintro p ⟨hp, hs, ha⟩
  have hsrc := mem_source_of_tsupport H hT hs
  exact ⟨hsrc, slit_of_mem_secT ha (wN_ne_zero H hT hp hsrc)⟩

lemma contDiffAt_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ UDn A i j a) : ContDiffAt ℝ ∞ (fDn A i j a) p := by
  have hw := contDiffAt_wN H hT i j hp.1
  exact ((contDiffAt_logE hp.2).comp p (contDiffAt_const.mul hw)).add contDiffAt_const

lemma gDn_fDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ} (hp : p ∈ UDn A i j a) :
    gDn A i j a (fDn A i j a p) = p := by
  have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hp.2
  have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  rw [gDn, polarSh_fDn H a hp.1 hw, extChartAt_discPt hT, placeInv_place _ (A.ε_pos i).ne']

lemma differentiableAt_gDn {i : Fin A.nd} {j : Fin A.nn} (a : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ UDn A i j a) : DifferentiableAt ℝ (gDn A i j a) (fDn A i j a p) := by
  have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hp.2
  have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  have hs : polarSh A j (A.s0 j) (-thetaN a) (fDn A i j a p) ∈
      (extChartAt 𝓘(ℝ, E2) (A.center i)).source := by
    rw [polarSh_fDn H a hp.1 hw]; exact discPt_mem_source hT _ _ _
  exact (contDiffAt_chart_polarSh H _ _ j _ _ hs).differentiableAt (by simp)

lemma mapsTo_fDn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    MapsTo (fDn A i j a) (UDn A i j a) openStrip := fun p hp => by
  refine ⟨mem_univ _, ?_⟩
  have : (logE (cSgn a * wN A i j p)).2 + 1 / 2 ∈ Ioo (0 : ℝ) 1 := logE_snd_mem hp.2
  simpa [fDn] using this

/-- **The change of charts from the disc `i` to the neck `j`, piece `a`.** -/
theorem exists_Dn (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    ∃ D : ChartChange, D.K = KDn A i j a ∧ ∀ p ∈ D.K, D.ψ p = fDn A i j a p := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (isCompact_KDn H hT i j a)
    (fun p hp => closedDisc_sub hp.1) (isOpen_UDn H hT i j a) (KDn_sub_UDn H hT i j a)
    (fun p hp => (contDiffAt_fDn H hT a hp).contDiffWithinAt)
    (fun p hp => gDn_fDn H hT a hp) (fun p hp => differentiableAt_gDn H hT a
      (KDn_sub_UDn H hT i j a hp)) ((mapsTo_fDn H hT i j a).mono_left (KDn_sub_UDn H hT i j a))
  exact ⟨D, hK, fun p hp => hψ p (hK ▸ hp)⟩

lemma contDiff_chiSN_discPt (i : Fin A.nd) (j : Fin A.nn) :
    ContDiff ℝ ∞ fun p => chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) :=
  contMDiff_iff_contDiff.1 ((contMDiff_chiSN (H.target j) (H.smooth_symm j).continuous
    (H.smooth j)).comp (contMDiff_discPt hT _ _))

omit H hT in
lemma mem_KDn_of_ne {d : Fin 2} {i : Fin A.nd} {j : Fin A.nn} {a : Fin 2} {p : ℝ × ℝ}
    (h : dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
      tauAng a (wN A i j p) ≠ 0) : p ∈ KDn A i j a := by
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  exact ⟨tsupport_dCut_sub d (subset_tsupport _ h1), subset_tsupport _ h2,
    mem_secT_of_tauW_ne h3⟩

lemma lamN_pos_of_mem {d : Fin 2} {i : Fin A.nd} {j : Fin A.nn} {p : ℝ × ℝ}
    (h1 : p ∈ tsupport (dCut d))
    (h2 : X.discPt (A.center i) (A.ε i) p ∈ tsupport (chiSN (A.hol j) (A.s0 j))) :
    X.discPt (A.center i) (A.ε i) p ∈ (A.hol j).source ∧ wN A i j p ≠ 0 ∧
      ‖wN A i j p‖ < Real.exp (-2 * Real.pi * A.s0 j) := by
  have hsrc := mem_source_of_tsupport H hT h2
  have hz := tsupport_chiSN_sub (H.smooth_symm j).continuous h2
  exact ⟨hsrc, wN_ne_zero H hT (tsupport_dCut_sub d h1) hsrc,
    (norm_le_of_mem_zSet (H.target j) hz).trans_lt (rN_lt _)⟩

lemma contDiff_cNf (d : Fin 2) (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    ContDiff ℝ ∞ (cNf A d i j a) := by
  set y := X.discPt (A.center i) (A.ε i)
  set V : Set (ℝ × ℝ) := y ⁻¹' ((A.hol j).source ∩
    A.hol j ⁻¹' {ζ | ζ ≠ 0 ∧ ‖ζ‖ < Real.exp (-2 * Real.pi * A.s0 j)})
  have hVo : IsOpen V := ((A.hol j).isOpen_inter_preimage (isOpen_ne.inter
    (isOpen_lt continuous_norm continuous_const))).preimage (continuous_discPt hT _ _)
  set W : Set (ℝ × ℝ) := (tsupport (dCut d) ∩ y ⁻¹' tsupport (chiSN (A.hol j) (A.s0 j)))ᶜ
  have hWo : IsOpen W := ((isClosed_tsupport _).inter
    ((isClosed_tsupport _).preimage (continuous_discPt hT _ _))).isOpen_compl
  refine contDiff_of_open_cover hVo hWo (fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ W
    · exact Or.inr hp
    · left
      rw [mem_compl_iff, not_not] at hp
      obtain ⟨h1, h2, h3⟩ := lamN_pos_of_mem H hT hp.1 hp.2
      exact ⟨h1, h2, h3⟩
  · intro p hp
    obtain ⟨hsrc, hne, hlt⟩ := hp
    have hw := contDiffAt_wN H hT i j hsrc
    have hpos := lamN_pos hne hlt
    refine ContDiffAt.contDiffWithinAt ?_
    have hden : ContDiffAt ℝ ∞
        (fun p => Real.smoothTransition (lamN (A.s0 j) (wN A i j p))) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_lamN (A.s0 j) (ζ := wN A i j p) hne).comp p hw)
    have htau : ContDiffAt ℝ ∞ (fun p => tauAng a (wN A i j p)) p :=
      (contDiffAt_tauW a (ζ := wN A i j p) hne).comp p hw
    exact ((contDiff_dCut d).contDiffAt.mul (contDiff_chiSN_discPt H hT i j).contDiffAt).mul
      (htau.div hden (Real.smoothTransition.pos_of_pos hpos).ne')
  · intro p hp
    rw [mem_compl_iff, mem_inter_iff, not_and_or] at hp
    rcases hp with hp | hp
    · simp [cNf, image_eq_zero_of_notMem_tsupport hp]
    · simp [cNf, y, image_eq_zero_of_notMem_tsupport hp]

lemma tsupport_cNf_sub (d : Fin 2) (i : Fin A.nd) (j : Fin A.nn) (a : Fin 2) :
    tsupport (cNf A d i j a) ⊆ KDn A i j a := by
  refine closure_minimal (fun p hp => mem_KDn_of_ne (d := d) ?_) (isCompact_KDn H hT i j a).isClosed
  intro h
  apply hp
  rcases mul_eq_zero.1 h with h' | h'
  · simp [cNf, h']
  · simp [cNf, h']

lemma cNf_mul {d : Fin 2} {i : Fin A.nd} {j : Fin A.nn} {a : Fin 2} {D : ChartChange}
    (hDK : D.K = KDn A i j a) (hDψ : ∀ p ∈ D.K, D.ψ p = fDn A i j a p) (p : ℝ × ℝ) :
    cNf A d i j a p * Real.smoothTransition (D.ψ p).1 =
      dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        tauAng a (wN A i j p) := by
  by_cases h : dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
      tauAng a (wN A i j p) = 0
  · rw [h]
    rcases mul_eq_zero.1 h with h' | h'
    · simp [cNf, h']
    · simp [cNf, h']
  · have hK := mem_KDn_of_ne h
    obtain ⟨h12, -⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
    obtain ⟨-, hne, hlt⟩ := lamN_pos_of_mem H hT (subset_tsupport _ h1) (subset_tsupport _ h2)
    have hpos := Real.smoothTransition.pos_of_pos (lamN_pos hne hlt)
    rw [hDψ p (hDK ▸ hK), fDn_fst H, cNf, mul_assoc, div_mul_cancel₀ _ hpos.ne']


end DiscNeck

section NeckDisc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}

variable (H : NTGlueCharts A) (hT : ChartsOnto X)
include H

lemma discPt_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : polarSh A j 0 (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source) :
    X.discPt (A.center i) (A.ε i) (fDd A j i a y) = polarSh A j 0 (thetaN a) y :=
  discPt_placeInv (A.ε_pos i).ne' hy

lemma cSgn_wN_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : polarSh A j 0 (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source) :
    cSgn a * wN A i j (fDd A j i a y) = expPolar (y.1 + 0, y.2 - 1 / 2) := by
  rw [wN, discPt_fDd H a hy, hol_polarSh H, cSgn_expPolar_theta]

include hT

lemma isOpen_UDd (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) : IsOpen (UDd A j i a) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_extChartAt_source _).preimage (continuous_polarSh H j 0 _))

lemma isCompact_KDd (j : Fin A.nn) (a : Fin 2) (ρ : X.S → ℝ) :
    IsCompact (KDd A j a ρ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_tsupport ρ).preimage (continuous_polarSh H j 0 _))

lemma KDd_sub_UDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) : KDd A j a ρ ⊆ UDd A j i a := by
  rintro y ⟨⟨-, h1, h2⟩, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, (hρ h3).1⟩

lemma KDd_sub_strip (j : Fin A.nn) (a : Fin 2) (ρ : X.S → ℝ) :
    KDd A j a ρ ⊆ openStrip := by
  rintro y ⟨⟨-, h1, h2⟩, -⟩
  exact ⟨mem_univ _, by linarith, by linarith⟩

lemma gDd_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ} (hy : y ∈ UDd A j i a) :
    gDd A j i a (fDd A j i a y) = y := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  rw [gDd, cSgn_wN_fDd H a hs, logE_expPolar (by linarith) (by linarith)]
  ext <;> simp

lemma differentiableAt_gDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {y : ℝ × ℝ}
    (hy : y ∈ UDd A j i a) : DifferentiableAt ℝ (gDd A j i a) (fDd A j i a y) := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  have hsrc : X.discPt (A.center i) (A.ε i) (fDd A j i a y) ∈ (A.hol j).source := by
    rw [discPt_fDd H a hs]; exact polarSh_mem_source H j 0 _ y
  have hw := contDiffAt_wN H hT i j hsrc
  have hsl : cSgn a * wN A i j (fDd A j i a y) ∈ Complex.slitPlane := by
    rw [cSgn_wN_fDd H a hs]; exact expPolar_mem_slitPlane (by linarith) (by linarith)
  have hm : ContDiffAt ℝ ∞ (fun p => cSgn a * wN A i j p) (fDd A j i a y) :=
    contDiffAt_const.mul hw
  exact ((ContDiffAt.comp (fDd A j i a y) (g := logE) (f := fun p => cSgn a * wN A i j p)
    (contDiffAt_logE hsl) hm).add contDiffAt_const).differentiableAt (by simp)

lemma mapsTo_fDd {j : Fin A.nn} {i : Fin A.nd} (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) :
    MapsTo (fDd A j i a) (KDd A j a ρ) openStrip := fun _ hy =>
  discD_sub (hρ hy.2).2

/-- **The change of charts from the neck `j` to the disc `i`, piece `a`.** -/
theorem exists_Dd (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) :
    ∃ D : ChartChange, D.K = KDd A j a ρ ∧ ∀ y ∈ D.K, D.ψ y = fDd A j i a y := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (isCompact_KDd H hT j a ρ)
    (KDd_sub_strip H hT j a ρ) (isOpen_UDd H hT j i a) (KDd_sub_UDd H hT a hρ)
    (fun y hy => (contDiffAt_chart_polarSh H _ _ j 0 _ hy.2).contDiffWithinAt)
    (fun y hy => gDd_fDd H hT a hy)
    (fun y hy => differentiableAt_gDd H hT a (KDd_sub_UDd H hT a hρ hy)) (mapsTo_fDd H hT a hρ)
  exact ⟨D, hK, fun y hy => hψ y (hK ▸ hy)⟩

lemma contDiff_cDf (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) : ContDiff ℝ ∞ (cDf A j i a ρ) := by
  set V : Set (ℝ × ℝ) := polarSh A j 0 (thetaN a) ⁻¹' discSet (A.center i) (A.ε i)
  have hVo : IsOpen V := (isOpen_discSet _ _).preimage (continuous_polarSh H j 0 _)
  set W : Set (ℝ × ℝ) := (polarSh A j 0 (thetaN a) ⁻¹' tsupport ρ)ᶜ
  have hWo : IsOpen W := ((isClosed_tsupport _).preimage (continuous_polarSh H j 0 _)).isOpen_compl
  have hN : ContDiff ℝ ∞ (nDd A j a ρ) := by
    have hρc : ContDiff ℝ ∞ fun y => ρ (polarSh A j 0 (thetaN a) y) :=
      contMDiff_iff_contDiff.1 (ρ.contMDiff.comp (contMDiff_polarSh H j 0 _))
    exact (((contDiff_cutT.comp contDiff_snd).mul
      ((contDiff_tauT a).comp (contDiff_snd.add contDiff_const))).mul
      (contDiff_dTr.comp (contDiff_fst.sub contDiff_const))).mul hρc
  refine contDiff_of_open_cover hVo hWo (fun y => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_cases h : y ∈ W
    · exact Or.inr h
    · exact Or.inl (hρ (not_not.1 h))
  · have hf := contDiffAt_chart_polarSh H (A.center i) (A.ε i) j 0 (thetaN a) hy.1
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos hy.2
    exact (hN.contDiffAt.div (contDiff_discCut.contDiffAt.comp y hf) hpos.ne').contDiffWithinAt
  · simp [cDf, nDd, image_eq_zero_of_notMem_tsupport hy]

lemma tsupport_cDf_sub (j : Fin A.nn) (i : Fin A.nd) (a : Fin 2) (ρ : X.S → ℝ) :
    tsupport (cDf A j i a ρ) ⊆ KDd A j a ρ := by
  refine closure_minimal (fun y hy => mem_KDd_of_ne A ?_)
    ((isCompact_KDd H hT j a ρ).isClosed)
  intro h
  exact hy (by simp [cDf, h])

lemma cDf_mul {j : Fin A.nn} {i : Fin A.nd} {a : Fin 2} {ρ : X.S → ℝ}
    (hρ : tsupport ρ ⊆ discSet (A.center i) (A.ε i)) {D : ChartChange}
    (hDK : D.K = KDd A j a ρ) (hDψ : ∀ y ∈ D.K, D.ψ y = fDd A j i a y) (y : ℝ × ℝ) :
    cDf A j i a ρ y * discCut (D.ψ y) = nDd A j a ρ y := by
  by_cases h : nDd A j a ρ y = 0
  · simp [cDf, h]
  · have hK := mem_KDd_of_ne A h
    have hpos : 0 < discCut (fDd A j i a y) := discCut_pos (hρ hK.2).2
    rw [hDψ y (hDK ▸ hK), cDf, div_mul_cancel₀ _ hpos.ne']

omit hT in
lemma polarSh_shT (j : Fin A.nn) (a : Fin 2) (x : ℝ × ℝ) :
    polarSh A j 0 (thetaN a) (Neck.shT 0 (thetaN a) x) = X.polar (A.hol j) x := by
  obtain ⟨k, hk⟩ := Neck.rot_int (thetaN a) x.2
  have e : ((Neck.shT 0 (thetaN a) x).1 + 0, (Neck.shT 0 (thetaN a) x).2 + thetaN a) =
      (x.1, x.2 + k) := by
    simp only [Neck.shT, sub_zero, add_zero, hk]; ext <;> simp; ring
  rw [polarSh, e, polar_add_int]


end NeckDisc

/-! ## The partition and the gluing data under `NTGlueCharts` -/

section Assembly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
variable (H : NTGlueCharts A) (hT : ChartsOnto X)

/-- The neck functions as smooth functions on the surface. -/
def chiSb (j : Fin A.nn) : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯ :=
  ⟨chiSN (A.hol j) (A.s0 j),
    contMDiff_chiSN (H.target j) (H.smooth_symm j).continuous (H.smooth j)⟩

include H

/-- The set `|φ_j| ≤ e^{-2π(s₀+1/2)}` carrying `χ_j` lies in the cap of the neck `j`. -/
lemma zSet_sub_ntCap (j : Fin A.nn) : zSet (A.hol j) (A.s0 j) ⊆ ntGlueCap A j := fun _ hy =>
  ⟨zSet_sub (H.target j) hy, (norm_le_of_mem_zSet (H.target j) hy).trans (rN_lt _).le⟩

lemma polar_mem_ntCap (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    X.polar (A.hol j) p ∈ ntGlueCap A j := by
  have ht : expPolar p ∈ (A.hol j).target := by rw [H.target j]; trivial
  refine ⟨X.polar_mem_source ht, ?_⟩
  rw [NodalSurface.polar_eq, (A.hol j).right_inv ht, norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

omit H in
lemma node_mem_ntCap (j : Fin A.nn) : A.node j ∈ ntGlueCap A j :=
  ⟨(A.isHol j).1, by rw [(A.isHol j).2.1, norm_zero]; exact (Real.exp_pos _).le⟩

/-- `χ_{j'}` vanishes on the cap of every other neck `j`. -/
lemma chiSN_eq_zero_of_mem_ntCap {j j' : Fin A.nn} (h : j' ≠ j) {y : X.S} (hy : y ∈ ntGlueCap A j) :
    chiSN (A.hol j') (A.s0 j') y = 0 := by
  by_contra hne
  exact Set.disjoint_left.1 (H.capDisjoint j' j h)
    (zSet_sub_ntCap H j' (mem_zSet_of_chiSN_ne hne)) hy

lemma sum_chiSN_of_mem_cap {j : Fin A.nn} {y : X.S} (hy : y ∈ ntGlueCap A j) :
    ∑ j', chiSN (A.hol j') (A.s0 j') y = chiSN (A.hol j) (A.s0 j) y :=
  Finset.sum_eq_single j (fun _ _ hj' => chiSN_eq_zero_of_mem_ntCap H hj' hy) (by simp)

lemma chiSN_polar_cross (j j' : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) =
      if j' = j then chiN (A.s0 j) p.1 else 0 := by
  split_ifs with h
  · subst h; exact chiSN_polar (H.target j') p
  · exact chiSN_eq_zero_of_mem_ntCap H h (polar_mem_ntCap H j hp)

lemma support_sub_core :
    support (fun y => 1 - ∑ j, chiSN (A.hol j) (A.s0 j) y) ⊆ coreSet A := by
  intro y hy
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, h | ⟨p, hp, rfl⟩⟩
  · exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
  · exfalso; apply hy
    obtain ⟨hn, hn0, -⟩ := A.isHol j
    rw [h]
    change 1 - ∑ j', chiSN (A.hol j') (A.s0 j') (A.node j) = 0
    rw [sum_chiSN_of_mem_cap H (node_mem_ntCap j), chiSN_of_mem hn, hn0, norm_zero,
      gN_eq_one (by norm_num; positivity), sub_self]
  · exfalso; apply hy
    change 1 - ∑ j', chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) p) = 0
    rw [sum_chiSN_of_mem_cap H (polar_mem_ntCap H j (by linarith)),
      chiSN_polar (H.target j), chiN_one hp, sub_self]

include hT

/-- **The partition of unity** under `NTGlueCharts`: `ρ_i = (1 - ∑ χ_j) τ_i`. -/
theorem exists_rho_neck : ∃ ρ : Fin A.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯,
    (∀ i, tsupport (ρ i) ⊆ discSet (A.center i) (A.ε i)) ∧
      ∀ y, ∑ i, ρ i y + ∑ j, chiSN (A.hol j) (A.s0 j) y = 1 := by
  set S : X.S → ℝ := fun y => ∑ j, chiSN (A.hol j) (A.s0 j) y with hSdef
  have hS : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ S :=
    contMDiff_finsetSum fun j _ => (chiSb H j).contMDiff
  have hC : tsupport (fun y => 1 - S y) ⊆ ⋃ i, discSet (A.center i) (A.ε i) :=
    (closure_minimal (support_sub_core H) (isClosed_coreSet hT)).trans (core_sub_discSet hT)
  obtain ⟨τ, hτ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_tsupport _)
    (fun i => discSet (A.center i) (A.ε i)) (fun i => isOpen_discSet _ _) hC
  have hm : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun y => (1 - S y) * τ i y := fun i =>
    (contMDiff_const.sub hS).mul (τ i).contMDiff
  refine ⟨fun i => ⟨fun y => (1 - S y) * τ i y, hm i⟩, fun i => ?_, fun y => ?_⟩
  · exact (tsupport_mul_subset_right (f := fun y => 1 - S y) (g := τ i)).trans (hτ i)
  · change ∑ i, (1 - S y) * τ i y + S y = 1
    by_cases hy : y ∈ tsupport (fun y => 1 - S y)
    · have h := τ.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h
      rw [← Finset.mul_sum, h, mul_one, sub_add_cancel]
    · have h0 : 1 - S y = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => 1 - S y) hy
      simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]
      linarith

/-- **Gluing data with necks exist on an atlas satisfying `NTGlueCharts`**, with the changes of
charts from the necks to the discs living in `s ≤ s₀ + 1` (their compact sets are the
`KDd ⊆ [s₀, s₀ + 1] × [1/12, 11/12]`). -/
theorem exists_glueDataN_KDd :
    ∃ G : GlueDataN A, ∀ j i a, ∀ p ∈ (G.Dd j i a).K, p.1 ≤ A.s0 j + 1 := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_rho_neck H hT
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ j)
  choose Dn hDnK hDnψ using fun i j a => exists_Dn H hT i j a
  choose Dd hDdK hDdψ using fun j i a => exists_Dd H hT j i a (hρ i)
  refine ⟨{
    ρ := ρ
    hρ := hρ
    D := D
    hDK := hDK
    hDψ := hDψ
    χ := fun j => chiN (A.s0 j)
    χ_smooth := fun j => contDiff_chiN _
    χ_zero := fun j s hs => chiN_zero hs
    χ_one := fun j s hs => chiN_one hs
    χS := chiSb H
    χS_polar := fun j j' p hp _ => chiSN_polar_cross H j j' hp
    sum_one := hsum
    θ := thetaN
    Dn := Dn
    cN := fun d i j a => cNf A d i j a
    cN_smooth := fun d i j a => contDiff_cNf H hT d i j a
    cN_supp := fun d i j a => (hDnK i j a).symm ▸ tsupport_cNf_sub H hT d i j a
    Dn_pt := fun i j a p hp => ?_
    cN_sum := fun d i j p => ?_
    Dd := Dd
    cD := fun j i a => cDf A j i a (ρ i)
    cD_smooth := fun j i a => contDiff_cDf H hT j i a (ρ i) (hρ i)
    cD_supp := fun j i a => (hDdK j i a).symm ▸ tsupport_cDf_sub H hT j i a (ρ i)
    Dd_pt := fun j i a y hy => ?_
    cD_sum := fun j i x => ?_ }, fun j i a p hp => ?_⟩
  · have hU := KDn_sub_UDn H hT i j a (hDnK i j a ▸ hp)
    have h2 : cSgn a * wN A i j p ∈ Complex.slitPlane := hU.2
    have hw : wN A i j p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
    have := polarSh_fDn H a hU.1 hw
    rw [hDnψ i j a p hp]
    simpa [polarSh, sub_eq_add_neg] using this
  · change ∑ a, cNf A d i j a p * Real.smoothTransition ((Dn i j a).ψ p).1 =
      dCut d p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p)
    rw [Finset.sum_congr rfl fun a _ => cNf_mul H hT (hDnK i j a) (hDnψ i j a) p,
      ← Finset.mul_sum, sum_tauW, mul_one]
  · have hU := KDd_sub_UDd H hT a (hρ i) (hDdK j i a ▸ hy)
    rw [hDdψ j i a y hy, discPt_fDd H a hU.2, polarSh, add_zero]
  · change ∑ a, cDf A j i a (ρ i) (Neck.shT 0 (thetaN a) x) *
        discCut ((Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      dTr (x.1 - A.s0 j) * ρ i (X.polar (A.hol j) x)
    rw [Finset.sum_congr rfl fun a _ => cDf_mul H hT (hρ i) (hDdK j i a) (hDdψ j i a) _]
    simp only [nDd, polarSh_shT H]
    simp only [Neck.shT, sub_zero]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_cutT_tauT, one_mul]
  · have hp' : p ∈ (Dd j i a).K := hp
    rw [hDdK j i a] at hp'
    exact hp'.1.1.2

/-- **Gluing data with necks exist on every atlas satisfying `NTGlueCharts`.** -/
theorem nonempty_glueDataN : Nonempty (GlueDataN A) :=
  ⟨(exists_glueDataN_KDd H hT).choose⟩

end Assembly

end NTGlue

end GWMemoir
