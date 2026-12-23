import GWMemoir.P1WId7
import GWMemoir.AtlasIndBase
import GWMemoir.GwIsoFormCmpASob
import GWMemoir.GwIsoIsoLoc

/-!
# Forms of class `H²_loc` and their representatives on discs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1 (p. 66),
for forms along a map `u : S → S²` on a surface `S` with components `S²`.

* `P1WiComps X c`: the components `c_w : S² → S` of the surface;
* `p1wiFr u ξ`: the form given by the essential limit of `ξ`; **`p1wi_fr`**: it is continuous and
  of class `2` where `ξ` agrees almost everywhere with such a form, and agrees with `ξ` almost
  everywhere; `p1wi_fr_anti`: it is anti-linear if `ξ` is;
* **`p1wi_disc_ess`**: a form with representative `v` agrees on the discs of the atlas almost
  everywhere with a continuous form of class `2`;
* **`p1wi_disc_rep`**: a form of class `2` near the closed discs has disc representatives.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The components -/

/-- **The components `c_w : S² → S` of a surface.** -/
structure P1WiComps {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] {ι : Type}
    (c : ι → S2 → M) : Prop where
  cmp : ∀ w, P1WiCmp (c w)
  surj : ∀ x, ∃ w z, c w z = x
  inj : ∀ {w w' z z'}, c w z = c w' z' → w = w' ∧ z = z'

theorem p1wiComps_comp (k : ℕ) : P1WiComps (NTSph.comp k) :=
  ⟨p1wiCmp_comp k, NTSph.exists_comp, fun h => NTSph.comp_inj.1 h⟩

theorem p1wiComps_id : P1WiComps (fun _ : Unit => (id : S2 → S2)) :=
  ⟨fun _ => p1wiCmp_id, fun x => ⟨(), x, rfl⟩, fun h => ⟨rfl, h⟩⟩

/-! ## 2. The form of the essential limit -/

section Fr

variable {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} {y : S2}

/-- `ξ` read in `ℝ³`. -/
abbrev p1wiHF (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (x : S2) : E3 →L[ℝ] E3 := p1wiHat x (u x) (ξ x)

/-- **The form of the essential limit.** -/
def p1wiFr (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (x : S2) : E2 →L[ℝ] E2 :=
  (retrD (u x)).comp ((p1wiEl (p1wiHF u ξ) x).comp (incD x))

lemma p1wi_fr_hat (x : S2) : p1wiHF u (p1wiFr u ξ) x =
    (p1wiP (u x)).comp ((p1wiEl (p1wiHF u ξ) x).comp (p1wiP x)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  change incD (u x) (retrD (u x) (p1wiEl (p1wiHF u ξ) x (incD x (retrD x w)))) = _
  rw [p1wi_incD_retrD, p1wi_incD_retrD]; rfl

lemma p1wi_P_hat (x : S2) (L : E2 →L[ℝ] E2) :
    (p1wiP (u x)).comp ((p1wiHat x (u x) L).comp (p1wiP x)) = p1wiHat x (u x) L := by
  rw [← p1wiHat_id, ← p1wiHat_id, ← p1wiHat_comp, ← p1wiHat_comp]
  rfl

/-- Near `y`: continuity of `ξ` in `ℝ³`. -/
abbrev P1WiFc (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (y : S2) : Prop :=
  ∀ᶠ x in 𝓝 y, ContinuousAt (p1wiHF u ξ) x

/-- **The form of the essential limit** is of class `2` at `y` and continuous near `y`, and agrees
with `ξ` almost everywhere near `y`. -/
theorem p1wi_fr (hu : ∀ᶠ x in 𝓝 y, ContinuousAt u x) (hu3 : P1WiU u y)
    (h : P1WiEss 2 (p1wiHF u ξ) y) : P1WiF u (p1wiFr u ξ) y ∧ P1WiFc u (p1wiFr u ξ) y ∧
      ∀ (τ : ℝ × ℝ → S2) (ρ : S2 → ℝ × ℝ) (v₀ : ℝ × ℝ), P1WiPar τ ρ v₀ → τ v₀ = y →
        ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, ξ (τ v) = p1wiFr u ξ (τ v) := by
  obtain ⟨h1, h2, h3⟩ := p1wi_el h
  have hP : SobInvHloc 3 (fun x => p1wiP (u x : E3)) y :=
    p1wi_comp hu3 (T := p1wiP) (Eventually.of_forall fun _ => contDiff_p1wiP.contDiffAt)
  have hP' : SobInvHloc 3 (fun x : S2 => p1wiP (x : E3)) y :=
    p1wi_comp (p1wi_hloc_id 3) (T := p1wiP) (Eventually.of_forall fun _ =>
      contDiff_p1wiP.contDiffAt)
  refine ⟨?_, ?_, fun τ ρ v₀ P hv => (h3 τ ρ v₀ P hv).mono fun v hv => ?_⟩
  · exact SobInvAt.congr (p1wi_clm32 hP (p1wi_clm23 h1 hP'))
      (Eventually.of_forall fun x => (p1wi_fr_hat _).symm)
  · filter_upwards [h2, hu] with x hx hx'
    have hv : ContinuousAt (Subtype.val : S2 → E3) x := continuous_subtype_val.continuousAt
    have hv' : ContinuousAt (Subtype.val : S2 → E3) (u x) := continuous_subtype_val.continuousAt
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun x => (p1wi_fr_hat x).symm)
    exact (contDiff_p1wiP.continuous.continuousAt.comp (hv'.comp hx')).clm_comp
      (hx.clm_comp (contDiff_p1wiP.continuous.continuousAt.comp hv))
  · refine p1wiHat_inj (p := τ v) (q := u (τ v)) ?_
    refine Eq.trans ?_ (p1wi_fr_hat (τ v)).symm
    rw [← hv]
    exact (p1wi_P_hat _ _).symm

lemma p1wi_retrD_cross (y : S2) (w : E3) : retrD y (crossL y w) = jStdMap y (retrD y w) := by
  have h : crossL (y : E3) w = crossL (y : E3) (incD y (retrD y w)) := by
    have h1 : incD y (retrD y w) = w - inner ℝ (y : E3) w • (y : E3) := by
      rw [p1wi_incD_retrD, p1wiP_apply]
    have h2 : crossL (y : E3) (y : E3) = 0 := by
      have h5 : crossL (y : E3) (y : E3) = WithLp.toLp 2
          (crossProduct (WithLp.ofLp (y : E3)) (WithLp.ofLp (y : E3))) := crossL_apply _ _
      rw [h5, cross_self]; rfl
    rw [h1, map_sub, map_smul, h2, smul_zero, sub_zero]
  rw [h]; rfl

/-- **Anti-linearity in `ℝ³`**: `u × ξ̂ + ξ̂ ∘ (y ×) = 0`. -/
lemma p1wi_anti_iff (p q : S2) (L : E2 →L[ℝ] E2) :
    (jStdMap q).comp L = -(L.comp (jStdMap p)) ↔
      (crossL (q : E3)).comp (p1wiHat p q L) + (p1wiHat p q L).comp (crossL (p : E3)) = 0 := by
  have hj : ∀ (z : S2) (a : E2), incD z (jStdMap z a) = crossL z (incD z a) := fun z a =>
    incD_retrD_of_perp z (inner_crossL_self _ _)
  have e : (crossL (q : E3)).comp (p1wiHat p q L) + (p1wiHat p q L).comp (crossL (p : E3)) =
      p1wiHat p q ((jStdMap q).comp L + L.comp (jStdMap p)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change crossL (q : E3) (incD q (L (retrD p w))) + incD q (L (retrD p (crossL p w))) =
      incD q (jStdMap q (L (retrD p w)) + L (jStdMap p (retrD p w)))
    rw [map_add, hj, p1wi_retrD_cross]
  rw [e, ← add_eq_zero_iff_eq_neg]
  constructor
  · intro h; rw [h]; simp [p1wiHat]
  · intro h
    refine p1wiHat_inj (p := p) (q := q) (h.trans ?_)
    simp [p1wiHat]

/-- **The essential limit of an anti-linear form is anti-linear.** -/
theorem p1wi_fr_anti (hu : ContinuousAt u y) (hu' : ∀ᶠ x in 𝓝 y, ContinuousAt u x)
    (hu3 : P1WiU u y) (h : P1WiEss 2 (p1wiHF u ξ) y)
    (ha : ∀ᶠ x in 𝓝 y, (jStdMap (u x)).comp (ξ x) = -((ξ x).comp (jStdMap x))) :
    (jStdMap (u y)).comp (p1wiFr u ξ y) = -((p1wiFr u ξ y).comp (jStdMap y)) := by
  obtain ⟨-, h2, h3⟩ := p1wi_fr hu' hu3 h
  rw [p1wi_anti_iff]
  have hv : ContinuousAt (Subtype.val : S2 → E3) y := continuous_subtype_val.continuousAt
  have hv' : ContinuousAt (Subtype.val : S2 → E3) (u y) := continuous_subtype_val.continuousAt
  have hc : ContinuousAt (fun x => (crossL (u x : E3)).comp (p1wiHF u (p1wiFr u ξ) x) +
      (p1wiHF u (p1wiFr u ξ) x).comp (crossL (x : E3))) y :=
    ((crossL.continuous.continuousAt.comp (hv'.comp hu)).clm_comp h2.self_of_nhds).add
      (h2.self_of_nhds.clm_comp (crossL.continuous.continuousAt.comp hv))
  have P := p1wi_par_tau y (p1wiRho y y)
  have ht : Tendsto (p1wiTau y) (𝓝 (p1wiRho y y)) (𝓝 y) := by
    have := P.cont.tendsto; rwa [p1wi_tau_self] at this
  refine p1wi_closed_of_ae (C := {0}) isClosed_singleton hc P (p1wi_tau_self y) ?_
  filter_upwards [h3 _ _ _ P (p1wi_tau_self y), mem_inf_of_left (ht.eventually ha)] with v h4 h5
  have h6 := (p1wi_anti_iff _ _ _).1 h5
  rw [h4] at h6
  exact h6

end Fr

/-! ## 3. The disc parametrizations -/

/-- The point of `S²` with the disc coordinates `p` at `z`, scale `ε`. -/
def p1wiDi (z : S2) (ε : ℝ) (p : ℝ × ℝ) : S2 :=
  (extChartAt 𝓘(ℝ, E2) z).symm (sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) z z) ε p)

lemma p1wi_disc_eq (z : S2) (ε : ℝ) (p : ℝ × ℝ) : sphere3.discPt z ε p = p1wiDi z ε p := rfl

/-- The disc coordinates as a parametrization. -/
theorem p1wi_par_disc (z : S2) {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    P1WiPar (p1wiDi z ε)
      (fun x => sobInv_plInv sobInv_LE2 (extChartAt 𝓘(ℝ, E2) z z) ε (extChartAt 𝓘(ℝ, E2) z x))
      p := by
  set a := extChartAt 𝓘(ℝ, E2) z z
  have Q := p1wi_par_chart z (sobInv_pl sobInv_LE2 a ε p)
  have hpl : ContDiff ℝ ∞ (sobInv_pl sobInv_LE2 a ε) := sobInv_contDiff_pl _ _ _
  have hinv : ContDiff ℝ ∞ (sobInv_plInv sobInv_LE2 a ε) := sobInv_contDiff_plInv _ _ _
  have hL := hpl.continuous.tendsto p
  refine ⟨(hL.eventually Q.smooth).mono fun w hw => hw.comp w hpl.contMDiff.contMDiffAt,
    Q.smooth_inv.mono fun x hx => hinv.contMDiff.contMDiffAt.comp x hx,
    (hL.eventually Q.left).mono fun w hw => ?_, Q.right.mono fun x hx => ?_⟩
  · exact (congrArg (sobInv_plInv sobInv_LE2 a ε) hw).trans (sobInv_plInv_pl _ _ hε w)
  · rw [p1wiDi, sobInv_pl_plInv _ _ hε]; exact hx

/-! ## 4. Discs: from the representatives to the form -/

lemma p1wi_of_cyl {q : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂cyl, q x) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    ∀ᶠ x in 𝓝 p ⊓ ae volume, q x := by
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at h
  have h1 : openStrip ∈ 𝓝 p := (isOpen_univ.prod isOpen_Ioo).mem_nhds hp
  filter_upwards [mem_inf_of_left h1, mem_inf_of_right h] with x hx hx'
  exact hx' (openStrip_sub hx)

section Disc

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀} {ξ : Form E2 X}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hC in
lemma P1WiComps.disc (w : ι) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    X.discPt (c w z) ε p = c w (p1wiDi z ε p) := by
  change (extChartAt 𝓘(ℝ, E2) (c w z)).symm (X.place (c w z) ε p) = _
  rw [(hC.cmp w).symm, (hC.cmp w).place]; rfl

/-- The matrix with the entries `a (d, k)`. -/
def p1wiMat (a : Fin 2 × Fin (Module.finrank ℝ E2) → ℝ) : E2 →L[ℝ] E2 :=
  ∑ q, a q • (EuclideanSpace.proj q.1 : E2 →L[ℝ] ℝ).smulRight (Module.finBasis ℝ E2 q.2)

lemma p1wi_mat_crd (B : E2 →L[ℝ] E2) :
    p1wiMat (fun q => crd q.2 (B (EuclideanSpace.single q.1 1))) = B := by
  refine E2_ext fun d => ?_
  have h : ∀ e : Fin 2, (EuclideanSpace.proj e : E2 →L[ℝ] ℝ) (EuclideanSpace.single d 1) =
      if e = d then 1 else 0 := fun e => by
    simp [eq_comm]
  simp only [p1wiMat, _root_.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, h, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d (fun e _ he => by simp [he]) (by simp)]
  simp only [if_true, one_smul]
  exact (Module.finBasis ℝ E2).sum_repr _

section Chart

variable {w : ι} {z : S2} {ε : ℝ} {p : ℝ × ℝ}

/-- The reading of a class of maps in disc coordinates. -/
lemma p1wi_disc_U {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hε : ε ≠ 0)
    {f : S2 → E} (hf : SobInvHloc k f (p1wiDi z ε p)) :
    SobInvAt saGL k (fun q => f (p1wiDi z ε q)) p :=
  p1wi_fun_change (L := sobInv_LE2) (L' := saGL) (p1wi_par_chart _ _) (p1wi_par_disc z hε p)
    (extChartAt_to_inv _) hf

lemma p1wi_disc_src (q : ℝ × ℝ) : p1wiDi z ε q ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
  s2_symm_mem_source _ _

/-- The factors which change the reading in charts to the reading in `ℝ³`. -/
lemma p1wi_disc_fac {u : S2 → S2} (hε : ε ≠ 0) (hu3 : P1WiU u (p1wiDi z ε p))
    {q₀ : S2} (hs : u (p1wiDi z ε p) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    SobInvAt saGL 3 (fun q => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (u (p1wiDi z ε q)))) p ∧
    SobInvAt saGL 3 (fun q => p1wiT1 q₀ (u (p1wiDi z ε q))) p ∧
    SobInvAt saGL 3 (fun q => p1wiT1 z (p1wiDi z ε q)) p ∧
    SobInvAt saGL 3 (fun q => p1wiT2 z (extChartAt 𝓘(ℝ, E2) z (p1wiDi z ε q))) p := by
  have h1 := p1wi_disc_U hε hu3
  have h2 := p1wi_disc_U (k := 3) hε (p1wi_hloc_id 3 (y := p1wiDi z ε p))
  have key : ∀ {b : S2} {a : ℝ × ℝ → S2}, SobInvAt saGL 3 (fun q => (a q : E3)) p →
      a p ∈ (extChartAt 𝓘(ℝ, E2) b).source →
      SobInvAt saGL 3 (fun q => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (a q))) p := fun {b a} ha hab => by
    refine (p1wi_comp ha (T := fun e => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (retr e)))
      ((p1wi_chart_retr hab).mono fun e he => (contDiff_p1wiT2 b).contDiffAt.comp e he)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [retr_coe]
  exact ⟨key h1 hs, p1wi_comp h1 (T := p1wiT1 q₀) (p1wiT1_smooth hs),
    p1wi_comp h2 (T := p1wiT1 z) (p1wiT1_smooth (p1wi_disc_src p)), key h2 (p1wi_disc_src p)⟩

end Chart

include hC in
/-- **A form with representatives in the blocks** agrees near the points of the discs of the atlas
almost everywhere with a continuous form of class `2`. -/
theorem p1wi_disc_ess {v : (fibreBlocks A δ h0 hmono) 0} (h : IsFormRep ξ v) (hu : Continuous u₀)
    {i : Fin A.nd} {w : ι} {z : S2} (hz : c w z = A.center i) {p : ℝ × ℝ} (hp : p ∈ discD)
    (hu3 : P1WiU (u₀ ∘ c w) (p1wiDi z (A.ε i) p)) :
    P1WiEss 2 (p1wiHF (u₀ ∘ c w) fun y => ξ (c w y)) (p1wiDi z (A.ε i) p) := by
  have hε := (A.ε_pos i).ne'
  set u : S2 → S2 := u₀ ∘ c w with hudef
  have huc : Continuous u := hu.comp (hC.cmp w).oe.continuous
  set τ := p1wiDi z (A.ε i) with hτ
  have P := p1wi_par_disc z hε p
  have hsrc : ∀ q ∈ discD, u (τ q) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := fun q hq => by
    have := (A.disc_chart i q hq).2
    rw [← hz, hC.disc] at this
    exact this
  have hDn : discD ∈ 𝓝 p := isOpen_discD.mem_nhds hp
  have hcut : ∀ q ∈ discD, discCut q ≠ 0 := fun q hq =>
    (Real.smoothTransition.pos_of_pos (by have : _ < (1 / 8 : ℝ) := hq; linarith)).ne'
  let r : Fin 2 × Fin (Module.finrank ℝ E2) → ℝ × ℝ → ℝ := fun e =>
    gwIsoQ_repH (fDiscBlock v i e.1 e.2)
  let Φ : ℝ × ℝ → E2 →L[ℝ] E2 := fun q => p1wiMat fun e => (discCut q)⁻¹ * r e q
  have hΦ2 : ∀ q ∈ discD, SobInvAt saGL 2 Φ q := fun q hq => by
    refine p1wi_sum _ fun e _ => ?_
    have h1 : SobInvAt saGL 2 (fun q => (discCut q)⁻¹ * r e q) q := by
      refine p1wi_mul (p1wi_smooth ?_) (gwIsoCmpA_repH_sobInvAt _ q)
      filter_upwards [isOpen_discD.mem_nhds hq] with q' hq'
      exact sobInv_contDiff_χ.contDiffAt.inv (hcut q' hq')
    exact gwIsoCmpA_sobInvAt_vec h1 _
  have hae : ∀ᶠ q in 𝓝 p ⊓ ae volume,
      formAt (X := sphere3) u z (fun y => ξ (c w y)) (τ q) = Φ q := by
    have h1 : ∀ᵐ q ∂cyl, ∀ e : Fin 2 × Fin (Module.finrank ℝ E2),
        formDiscRep A i e.1 e.2 ξ q = r e q := ae_all_iff.2 fun e =>
      (h.1 i e.1 e.2).symm.trans (gwIsoQ_repH_ae _)
    filter_upwards [p1wi_of_cyl h1 (p := p) ⟨mem_univ _, (discD_sub hp).2⟩,
      mem_inf_of_left hDn] with q hq hqD
    refine (p1wi_mat_crd _).symm.trans (congrArg p1wiMat (funext fun e => ?_))
    rw [← hq e, formDiscRep, ← mul_assoc, inv_mul_cancel₀ (hcut q hqD), one_mul, ← hz, hC.disc,
      (hC.cmp w).formAt]
    rfl
  obtain ⟨f1, -, f3, -⟩ := p1wi_disc_fac hε hu3 (hsrc p hp)
  have hτc : Continuous τ :=
    (contMDiff_s2_symm z).continuous.comp (sobInv_contDiff_pl _ _ _).continuous
  refine p1wi_ess_of_par P (g := fun q => (p1wiT2 (u z) (extChartAt 𝓘(ℝ, E2) (u z) (u (τ q)))).comp
    ((Φ q).comp (p1wiT1 z (τ q)))) (p1wi_clm32 f1 (p1wi_clm23 (hΦ2 p hp) f3)) ?_ ?_
  · filter_upwards [hDn] with q hq
    refine ContinuousAt.clm_comp ?_ ((hΦ2 q hq).1.clm_comp ?_)
    · exact (contDiff_p1wiT2 (u z)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) (u z)) (continuousAt_extChartAt' (hsrc q hq))
          (huc.comp hτc).continuousAt)
    · exact ContinuousAt.comp (g := p1wiT1 z) (f := fun q => (τ q : E3))
        (p1wiT1_smooth (p1wi_disc_src q)).self_of_nhds.continuousAt
        (continuous_subtype_val.comp hτc).continuousAt
  · filter_upwards [hae, mem_inf_of_left hDn] with q hq hqD
    rw [← hq]
    exact p1wi_hat_formAt (ξ := fun y => ξ (c w y)) (p1wi_disc_src q) (hsrc q hqD)

/-! ## 5. Discs: from the form to the representatives -/

include hC in
/-- **A form of class `2` near the points of the closed disc** `i` has representatives there. -/
theorem p1wi_disc_rep {i : Fin A.nd} {w : ι} {z : S2} (hz : c w z = A.center i)
    (hs : ∀ p ∈ sobInv_K, u₀ (X.discPt (A.center i) (A.ε i) p) ∈
      (extChartAt 𝓘(ℝ, E2) (u₀ (A.center i))).source)
    (hu3 : ∀ p ∈ sobInv_K, P1WiU (u₀ ∘ c w) (p1wiDi z (A.ε i) p))
    (hξ : ∀ p ∈ sobInv_K, P1WiF (u₀ ∘ c w) (fun y => ξ (c w y)) (p1wiDi z (A.ε i) p))
    {σ : ℝ} (hσ : 0 ≤ σ) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∃ a : H 2 hσ, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k ξ := by
  have hε := (A.ε_pos i).ne'
  set u : S2 → S2 := u₀ ∘ c w with hudef
  have hsrc : ∀ q ∈ sobInv_K, u (p1wiDi z (A.ε i) q) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source :=
    fun q hq => by
      have := hs q hq
      rw [← hz, hC.disc] at this
      exact this
  have hF0 : ∀ q, formDiscRep A i d k ξ q = discCut q * crd k
      (formAt (X := sphere3) u z (fun y => ξ (c w y)) (p1wiDi z (A.ε i) q)
        (EuclideanSpace.single d 1)) := fun q => by
    rw [formDiscRep, ← hz, hC.disc, (hC.cmp w).formAt]; rfl
  refine gwIsoIL_good sobInv_isCompact_K (fun q hq => ⟨mem_univ _, ?_⟩) (fun q hq => ?_)
    (fun p hp => ?_) hσ
  · obtain ⟨-, h2⟩ := sobInv_K_bdd hq
    rw [abs_le] at h2
    have h3 : (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := by
      have : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hq
      nlinarith [sq_nonneg q.1]
    constructor <;> nlinarith
  · rw [hF0, show discCut q = 0 from sobInv_χ_eq_zero hq, zero_mul]
  · obtain ⟨-, f2, -, f4⟩ := p1wi_disc_fac hε (hu3 p hp) (hsrc p hp)
    have h1 := p1wi_disc_U hε (hξ p hp)
    have h2 := p1wi_clm32 f2 (p1wi_clm23 h1 f4)
    have h3 : SobInvAt saGL 2 (fun q => formAt (X := sphere3) u z (fun y => ξ (c w y))
        (p1wiDi z (A.ε i) q)) p := by
      refine h2.congr ?_
      have hc : ContinuousAt (fun q => (u (p1wiDi z (A.ε i) q) : E3)) p :=
        (p1wi_disc_U hε (hu3 p hp)).1
      have hc' : ContinuousAt (fun q => u (p1wiDi z (A.ε i) q)) p :=
        Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc
      filter_upwards [hc'.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (hsrc p hp))]
        with q hq
      exact (p1wi_formAt_hat (ξ := fun y => ξ (c w y)) (p1wi_disc_src q) hq).symm
    have h4 := gwIsoIR_sobInvAt_clm h3 ((p1wiCo E2 k).comp
      (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single d (1 : ℝ))))
    have h5 : SobInvAt saGL 3 discCut p :=
      p1wi_smooth (Eventually.of_forall fun _ => sobInv_contDiff_χ.contDiffAt)
    exact (p1wi_mul h5 h4).congr (Eventually.of_forall fun q => (hF0 q).symm)

end Disc

end GWMemoir
