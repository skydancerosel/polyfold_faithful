import GWMemoir.General.Charts
import GWMemoir.P1NAreaPos
import GWMemoir.P1Sol3
import GWMemoir.P1NMark
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Points of a stable map where `Tu` is injective and `u*ω` is positive

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 3.1 (6) and the proof of Lemma 3.2 (p. 62).  The domain is an arbitrary noded
Riemann surface and the target an arbitrary symplectic manifold.

## Main results

* **`contMDiffAt_of_isHlocNear`**: `H^k_loc ⊂ C¹` for `k ≥ 3`, for continuous maps from an
  arbitrary surface into an arbitrary manifold; `StableMap.contMDiffAt`: a stable map is `C¹` off
  the nodal points.
* `IsSymplecticAt om X u z`: `T_z u` is injective and `u*ω(z)` is positive on `(v, jv)`, `v ≠ 0`
  (Definition 3.1 (6)); `isSymplecticAt_of_pos`: it is enough to have `u*ω(v, jv) > 0` for one `v`.
* **`exists_symplectic_point`**: if `∫_C u*ω > 0` there is such a point on `C`, off any finite set.
* **`eventually_isSymplecticAt`**: the condition is open at points where `u` is `C¹`.
* **`exists_injOn_nhds`**: a `C¹` map is injective near a point where its differential is injective.
* `finite_fibre`: a fibre consisting of points where `Tu` is injective is finite.
* **`exists_regular_near`**: near a point with `Tu` injective there are points `z` such that `Tu` is
  injective at all points of the fibre of `u` through `z`, with `u(z)` off a finite set (the
  theorem of Sard for the composition with a projection to `ℝ²`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

/-! ## 1. `H^k_loc ⊂ C¹` -/

/-- **`H^k_loc ⊂ C¹`, `k ≥ 3`**: a continuous map from an arbitrary noded surface to a manifold,
of class `H^k_loc` near `x`, is `C¹` at `x`. -/
theorem contMDiffAt_of_isHlocNear (X : NodalSurface m) {k : ℕ} (hk : 3 ≤ k) {u : X.S → Q}
    (hu : Continuous u) {x : X.S} (h : X.IsHlocNear (E := E) k u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x := by
  obtain ⟨ε, hε, hmaps, hH⟩ := h
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set φ := extChartAt 𝓘(ℝ, E) (u x) with hφ
  have hpl : ∀ p, X.place x ε p = sobInv_pl sobInv_LE2 (ψ x) ε p := fun p => rfl
  set V : ℝ × ℝ → E := fun p => φ (u (ψ.symm (X.place x ε p))) with hV
  have hD : ∀ p ∈ areaHDisc, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := fun p hp => by
    have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16 := hp
    linarith
  have hplc : Continuous (X.place x ε) := (sobInv_contDiff_pl sobInv_LE2 (ψ x) ε).continuous
  have hVc : ContinuousOn V areaHDisc := fun p hp => by
    obtain ⟨h1, h2⟩ := hmaps p (hD p hp)
    exact (ContinuousAt.comp (g := φ) (f := fun p => u (ψ.symm (X.place x ε p)))
      (continuousAt_extChartAt' h2) (hu.continuousAt.comp
        (ContinuousAt.comp (g := ψ.symm) (f := X.place x ε)
          (continuousAt_extChartAt_symm'' h1) hplc.continuousAt))).continuousWithinAt
  have hV1 : ContDiffOn ℝ 1 V areaHDisc := by
    refine areaH_contDiffOn_of_forall_clm fun ℓ => ?_
    have hF := p1so_good_of_memH (hH ℓ)
      (((sobInv_contDiff_χ.continuous.continuousOn).mul (ℓ.continuous.comp_continuousOn hVc)))
    obtain ⟨G, hG, hGe⟩ := hF
    have hGc : ContinuousOn G areaHDisc :=
      ((sobInv_contDiff_χ.continuous.continuousOn).mul
        (ℓ.continuous.comp_continuousOn hVc)).congr hGe
    refine (areaH_contDiffOn_of_good (hG.mono hk) hGc).congr fun p hp => ?_
    rw [hGe hp]
    have : Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) = 1 :=
      sobInv_χ_eq_one (le_of_lt hp)
    change ℓ (V p) = Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) * ℓ (V p)
    rw [this, one_mul]
  have hr : ContDiffAt ℝ 1 (fun y => φ (u (ψ.symm y))) (ψ x) := by
    have e : (fun y => φ (u (ψ.symm y))) = V ∘ sobInv_plInv sobInv_LE2 (ψ x) ε := by
      funext y
      simp only [hV, Function.comp_apply, hpl, sobInv_pl_plInv sobInv_LE2 (ψ x) hε.ne']
    have hz : sobInv_plInv sobInv_LE2 (ψ x) ε (ψ x) = ((0 : ℝ), (1 / 2 : ℝ)) := by
      simp [sobInv_plInv]
    rw [e]
    refine (hV1.contDiffAt (isOpen_areaHDisc.mem_nhds ?_)).comp _
      ((sobInv_contDiff_plInv sobInv_LE2 (ψ x) ε).contDiffAt.of_le (by simp))
    rw [hz]; exact areaHDisc_center
  rw [contMDiffAt_iff]
  refine ⟨hu.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact hr

/-- A stable map of class `(k, δ)`, `k ≥ 3`, is `C¹` off the nodal points. -/
theorem StableMap.contMDiffAt {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} (hk : 3 ≤ k)
    (α : StableMap om m k δ) {x : α.dom.S} (hx : x ∉ α.dom.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 α.u x :=
  contMDiffAt_of_isHlocNear α.dom hk α.continuous
    (α.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩)

/-! ## 2. The condition of Definition 3.1 (6) -/

/-- **Memoir Definition 3.1 (6)**: `T_z u` is injective, and `u*ω(z)` is non-degenerate and gives
the orientation of `j(z)`, that is `u*ω(z)(v, j v) > 0` for `v ≠ 0`. -/
def IsSymplecticAt (om : SymplecticForm E Q) (X : NodalSurface m) (u : X.S → Q) (z : X.S) : Prop :=
  Injective (dAt u z : E2 →L[ℝ] E) ∧ ∀ v : E2, v ≠ 0 →
    0 < om.form (u z) ((dAt u z : E2 →L[ℝ] E) v) ((dAt u z : E2 →L[ℝ] E) (X.j.J z v))

/-- For an alternating form and `J² = -1` on `ℝ²`, positivity on one pair `(v, J v)` gives
positivity on all of them. -/
lemma form_pos_of_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = -B w v) {L : E2 →L[ℝ] E}
    {J : E2 →L[ℝ] E2} (hJ : ∀ v, J (J v) = -v) {v : E2} (hv : 0 < B (L v) (L (J v))) {w : E2}
    (hw : w ≠ 0) : 0 < B (L w) (L (J w)) := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set T : E2 →ₗ[ℝ] E2 := (LinearMap.toSpanSingleton ℝ E2 v).comp (EuclideanSpace.proj 0).toLinearMap
    + (LinearMap.toSpanSingleton ℝ E2 (J v)).comp (EuclideanSpace.proj 1).toLinearMap with hT
  have hTa : ∀ c : E2, T c = c 0 • v + c 1 • J v := fun c => by simp [hT]
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun c hc => ?_
    rw [hTa] at hc
    have h1 : c 0 • J v - c 1 • v = 0 := by
      have := congrArg J hc
      rw [map_add, map_smul, map_smul, hJ, map_zero, smul_neg] at this
      rw [sub_eq_add_neg]; exact this
    have h2 : (c 0 ^ 2 + c 1 ^ 2) • v = 0 := by
      have : (c 0 ^ 2 + c 1 ^ 2) • v =
          c 0 • (c 0 • v + c 1 • J v) - c 1 • (c 0 • J v - c 1 • v) := by
        module
      rw [this, hc, h1, smul_zero, smul_zero, sub_zero]
    have h3 := (smul_eq_zero.1 h2).resolve_right hv0
    have h4 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have h5 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    ext i; fin_cases i
    · exact h4
    · exact h5
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective (f := T)).1 hinj w
  have hc : c ≠ 0 := fun h => hw (by rw [h, map_zero])
  have hself : ∀ a, B a a = 0 := fun a => by linarith [hB a a]
  have hcp : 0 < c 0 ^ 2 + c 1 ^ 2 := by
    by_contra h
    push Not at h
    refine hc ?_
    ext i; fin_cases i
    · change c 0 = 0; nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    · change c 1 = 0; nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have e : B (L (T c)) (L (J (T c))) = (c 0 ^ 2 + c 1 ^ 2) * B (L v) (L (J v)) := by
    rw [hTa]
    simp only [map_add, map_smul, hJ, map_neg, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hself, hB (L (J v)) (L v)]
    ring
  rw [e]
  exact mul_pos hcp hv

section Point

variable {om : SymplecticForm E Q} {X : NodalSurface m} {u : X.S → Q}

/-- It is enough to have `u*ω(v, j v) > 0` for one vector `v`. -/
theorem isSymplecticAt_of_pos {z : X.S} {v : E2}
    (hv : 0 < om.form (u z) ((dAt u z : E2 →L[ℝ] E) v) ((dAt u z : E2 →L[ℝ] E) (X.j.J z v))) :
    IsSymplecticAt om X u z := by
  have hall : ∀ w : E2, w ≠ 0 →
      0 < om.form (u z) ((dAt u z : E2 →L[ℝ] E) w) ((dAt u z : E2 →L[ℝ] E) (X.j.J z w)) :=
    fun w hw => form_pos_of_pos (om.antisymm (u z)) (NodalSurface.J_sq z) hv hw
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, hall⟩
  by_contra hw0
  have := hall w hw0
  rw [hw, map_zero, _root_.zero_apply] at this
  exact lt_irrefl _ this

/-- The density of `u*ω` in the chart at `i`. -/
lemma areaDens_pull (i : X.S) (y : E2) :
    X.areaDens i (p1naPull X om u) y = X.areaSgn i y * om.form (u (X.areaPt i y))
      ((dAt u (X.areaPt i y) : E2 →L[ℝ] E) (X.areaT i y (areaE 0)))
      ((dAt u (X.areaPt i y) : E2 →L[ℝ] E) (X.areaT i y (areaE 1))) := rfl

/-- The density of `u*ω` is positive exactly at the points of Definition 3.1 (6). -/
theorem areaDens_pull_pos_iff {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    0 < X.areaDens i (p1naPull X om u) y ↔ IsSymplecticAt om X u (X.areaPt i y) := by
  have hf := p1na_form_frame X om u hy
  rw [areaDens_pull]
  constructor
  · intro h
    refine isSymplecticAt_of_pos (v := X.areaT i y (areaE 0)) ?_
    refine lt_of_lt_of_eq ?_ hf.symm
    change 0 < X.areaJ i y (areaE 0) 1 * _
    unfold NodalSurface.areaSgn at h
    rcases lt_trichotomy (X.areaJ i y (areaE 0) 1) 0 with hc | hc | hc
    · rw [sign_neg hc] at h
      simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul] at h
      exact mul_pos_of_neg_of_neg hc (neg_pos.1 h)
    · rw [hc, sign_zero] at h
      simp at h
    · rw [sign_pos hc] at h
      simp only [SignType.coe_one, one_mul] at h
      exact mul_pos hc h
  · intro h
    refine p1na_sign_mul_pos ?_
    refine lt_of_lt_of_eq ?_ hf
    exact h.2 _ (p1na_areaT_ne X hy)

/-- **A point with `Tu` injective and `u*ω` positive** (Memoir, proof of Lemma 3.2): if
`∫_C u*ω > 0` over the component `C` through `x`, there is one on `C`, off any given finite set. -/
theorem exists_symplectic_point {x : X.S} (h : 0 < X.area om u x) {P : Set X.S} (hP : P.Finite) :
    ∃ z ∈ connectedComponent x, z ∉ P ∧ IsSymplecticAt om X u z := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [p1na_area_eq, hsum] at h
  refine absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
  rw [NodalSurface.chartIntegral_eq_areaDens]
  have hinj : InjOn (X.areaPt i) (extChartAt 𝓘(ℝ, E2) i).target :=
    (extChartAt 𝓘(ℝ, E2) i).symm.injOn
  have hnull : volume ((extChartAt 𝓘(ℝ, E2) i).target ∩ X.areaPt i ⁻¹' P) = 0 :=
    (Finite.of_finite_image (hP.subset (image_subset_iff.2 inter_subset_right))
      (hinj.mono inter_subset_left)).measure_zero volume
  refine setIntegral_nonpos_of_ae_restrict ?_
  rw [EventuallyLE, ae_restrict_iff' (isOpen_extChartAt_target i).measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hyP hy
  by_cases hyC : X.areaPt i y ∈ connectedComponent x
  · have hns := hcon _ hyC fun hh => hyP ⟨hy, hh⟩
    rw [← areaDens_pull_pos_iff hy, not_lt, areaDens_pull] at hns
    rw [p1na_dens_eq X om u i _ hyC]
    exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i _) hns
  · rw [p1na_dens_eq_zero X om u i _ hyC]; rfl

/-- **The condition of Definition 3.1 (6) is open** at points where `u` is `C¹`. -/
theorem eventually_isSymplecticAt {z : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z)
    (h : IsSymplecticAt om X u z) : ∀ᶠ y in 𝓝 z, IsSymplecticAt om X u y := by
  set i := z
  have hUo := isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) (M := X.S) i
  set q := u z with hq
  obtain ⟨N, hNsub, hNo, hzN⟩ := mem_nhds_iff.1 (inter_mem
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)
    (hu.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds (mem_extChartAt_source q))))
  set W : Set E2 := (extChartAt 𝓘(ℝ, E2) i).target ∩ X.areaPt i ⁻¹' N with hW
  have hWo : IsOpen W := (continuousOn_extChartAt_symm i).isOpen_inter_preimage hUo hNo
  set V : X.S → E := fun z => extChartAt 𝓘(ℝ, E) q (u z) with hV
  have hV1 : ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V z := fun z hz =>
    (contMDiffAt_extChartAt' (n := 1)
      ((extChartAt_source 𝓘(ℝ, E) q) ▸ (hNsub hz).2)).comp z (hNsub hz).1
  have hVW : ContDiffOn ℝ 1 (V ∘ X.areaPt i) W := by
    refine contMDiffOn_iff_contDiffOn.1 fun y hy => ?_
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (X.areaPt i) y :=
      ((contMDiffOn_extChartAt_symm (n := ∞) i).contMDiffAt (hUo.mem_nhds hy.1)).of_le (by simp)
    exact ((hV1 _ hy.2).comp y h1).contMDiffWithinAt
  have hF4 := hVW.continuousOn_fderiv_of_isOpen hWo le_rfl
  have hFa : ∀ a : Fin 2, ContinuousOn (fun y => fderiv ℝ (V ∘ X.areaPt i) y (areaE a)) W :=
    fun a => hF4.clm_apply continuousOn_const
  have hΩ : ContinuousOn (fun y => inChart om.form q ((V ∘ X.areaPt i) y)) W :=
    (om.smooth q).continuousOn.comp hVW.continuousOn fun y hy =>
      (extChartAt 𝓘(ℝ, E) q).map_source (hNsub hy.2).2
  have hexpr : ContinuousOn (fun y => X.areaSgn i y *
      inChart om.form q ((V ∘ X.areaPt i) y) (fderiv ℝ (V ∘ X.areaPt i) y (areaE 0))
        (fderiv ℝ (V ∘ X.areaPt i) y (areaE 1))) W :=
    ((NodalSurface.continuousOn_areaSgn i).mono inter_subset_left).mul
      ((hΩ.clm_apply (hFa 0)).clm_apply (hFa 1))
  have hdens : ContinuousOn (X.areaDens i (p1naPull X om u)) W := hexpr.congr fun y hy => by
    have hpull := p1na_pull_chart X om q (hNsub hy.2).1.continuousAt (hNsub hy.2).2
    have hVd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V (X.areaPt i y) :=
      (hV1 _ hy.2).mdifferentiableAt one_ne_zero
    simp only [NodalSurface.areaDens, hpull, ContinuousLinearMap.bilinearComp_apply]
    rw [NodalSurface.fderiv_comp_areaPt hy.1 hVd, NodalSurface.fderiv_comp_areaPt hy.1 hVd]
    rfl
  have hzs : z ∈ (extChartAt 𝓘(ℝ, E2) i).source := mem_extChartAt_source z
  have hpt : X.areaPt i (extChartAt 𝓘(ℝ, E2) i z) = z := NodalSurface.areaPt_extChartAt hzs
  have hzt := (extChartAt 𝓘(ℝ, E2) i).map_source hzs
  have hzW : extChartAt 𝓘(ℝ, E2) i z ∈ W := ⟨hzt, by rw [mem_preimage, hpt]; exact hzN⟩
  have h0 : 0 < X.areaDens i (p1naPull X om u) (extChartAt 𝓘(ℝ, E2) i z) :=
    (areaDens_pull_pos_iff hzt).2 (by rw [hpt]; exact h)
  have hev := ((hdens.continuousAt (hWo.mem_nhds hzW)).eventually (lt_mem_nhds h0))
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E2)) z).eventually hev,
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) i).mem_nhds hzs] with y hy hys
  have := (areaDens_pull_pos_iff ((extChartAt 𝓘(ℝ, E2) i).map_source hys)).1 hy
  rwa [NodalSurface.areaPt_extChartAt hys] at this

/-- **Invariance under isomorphisms**: if `v ∘ f = u` for an isomorphism `f` of noded surfaces,
then the condition of Definition 3.1 (6) for `u` at `z` gives the one for `v` at `f(z)`. -/
theorem IsSymplecticAt.map {n : ℕ} {Y : NodalSurface n}
    (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞)
    (hφ : ∀ x v, (dAt φ x : E2 →L[ℝ] E2) (X.j.J x v) = Y.j.J (φ x) ((dAt φ x : E2 →L[ℝ] E2) v))
    {v : Y.S → Q} (huv : ∀ x, v (φ x) = u x) {z : X.S}
    (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (φ z)) (h : IsSymplecticAt om X u z) :
    IsSymplecticAt om Y v (φ z) := by
  have hd : (dAt u z : E2 →L[ℝ] E) = (dAt v (φ z) : E2 →L[ℝ] E).comp (dAt φ z : E2 →L[ℝ] E2) := by
    rw [← dAt_comp hv (φ.contMDiffAt.mdifferentiableAt (by simp))]
    exact congrArg (fun w : X.S → Q => (dAt w z : E2 →L[ℝ] E)) (funext fun x => (huv x).symm)
  have hpos := h.2 (areaE 0) (fun h0 => by
    have := congrArg (fun w : E2 => w 0) h0
    simp [areaE] at this)
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hφ, ← huv z] at hpos
  exact isSymplecticAt_of_pos hpos

end Point

/-! ## 3. Local injectivity and fibres -/

section Fibre

variable {X : NodalSurface m} {u : X.S → Q}

/-- **Local injectivity**: a map which is `C¹` at `z`, with injective differential there, is
injective near `z`. -/
theorem exists_injOn_nhds {z : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z)
    (hinj : Injective (dAt u z : E2 →L[ℝ] E)) : ∃ U ∈ 𝓝 z, InjOn u U := by
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, -⟩ := exists_centred_chart (E := E2) z univ_mem
  obtain ⟨ψ, hψ, hzψ, hψ0, -, -⟩ := exists_centred_chart (E := E) (u z) univ_mem
  have h0t : (0 : E2) ∈ κ.target := hκt ▸ mem_univ _
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  have hc := contDiffAt_reading hκ hψ h0t (hs0.symm ▸ hu) (hs0.symm ▸ hzψ)
  have hi := (injective_fderiv_reading hκ hψ h0t
    (hs0.symm ▸ hu.mdifferentiableAt one_ne_zero) (hs0.symm ▸ hzψ)).2 (hs0.symm ▸ hinj)
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl
    (LinearMap.range (fderiv ℝ (fun y => ψ (u (κ.symm y))) 0 : E2 →ₗ[ℝ] E))
  obtain ⟨r, hr, -, hT⟩ := exists_transversal_radius hc (by rw [hs0, hψ0]) hi hH
  refine ⟨κ.source ∩ κ ⁻¹' closedBall 0 r, inter_mem (κ.open_source.mem_nhds hzκ)
    ((κ.continuousAt hzκ).preimage_mem_nhds (by rw [hκ0]; exact closedBall_mem_nhds _ hr)), ?_⟩
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hab
  refine κ.injOn ha hb ((hT r hr le_rfl).1.injOn ha' hb' ?_)
  simp only [κ.left_inv ha, κ.left_inv hb, hab]

/-- **Finite fibres**: if `u` is `C¹` with injective differential at all points over `q`, then the
fibre over `q` is finite. -/
theorem finite_fibre [T2Space Q] (hc : Continuous u) {q : Q}
    (h : ∀ y, u y = q → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y ∧ Injective (dAt u y : E2 →L[ℝ] E)) :
    {y | u y = q}.Finite := by
  classical
  have hcl : IsClosed {y | u y = q} := isClosed_eq hc continuous_const
  choose! U hU hUinj using fun y (hy : u y = q) => exists_injOn_nhds (h y hy).1 (h y hy).2
  obtain ⟨t, htF, ht⟩ := hcl.isCompact.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht hy)
  have hz := htF z hzt
  rw [hUinj z hz hyz (mem_of_mem_nhds (hU z hz)) ((show u y = q from hy).trans
    (show u z = q from hz).symm)]
  exact hzt

/-- Near a point where `u` is locally injective there are points of `N` with values off a finite
set. -/
theorem exists_near_value_notMem {z : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u z)
    (hinj : Injective (dAt u z : E2 →L[ℝ] E)) {N : Set X.S} (hN : N ∈ 𝓝 z) {Z : Set Q}
    (hZ : Z.Finite) : ∃ y ∈ N, u y ∉ Z := by
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_nhds hu hinj
  by_contra hcon
  push Not at hcon
  have hfin : (U ∩ N).Finite := Finite.of_finite_image
    (hZ.subset (image_subset_iff.2 fun y hy => hcon y hy.2)) (hUinj.mono inter_subset_left)
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, hκs⟩ := exists_centred_chart (E := E2) z (inter_mem hU hN)
  have hsf : κ.source.Finite := hfin.subset hκs
  have : (univ : Set E2).Finite := by
    rw [← hκt, ← κ.image_source_eq_target]; exact hsf.image _
  exact infinite_univ this

end Fibre

/-! ## 4. The theorem of Sard for a projection -/

section Sard

variable {X : NodalSurface m} {u : X.S → Q}

lemma injective_of_det_ne_zero {A : E2 →L[ℝ] E2} (h : A.det ≠ 0) : Injective A := by
  have h1 : IsUnit (A : E2 →ₗ[ℝ] E2) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  exact ((Module.End.isUnit_iff _).1 h1).1

/-- **Regular fibres**: let `u` be `C¹` off the finite set `P`, let `T_z u` be injective,
`z ∉ P`, `N` a neighbourhood of `z` and `Z ⊂ Q` finite.  There is `y ∈ N` with `u(y) ∉ Z ∪ u(P)`
such that `Tu` is injective at all points of the fibre of `u` through `y`. -/
theorem exists_regular_near {P : Set X.S} (hP : P.Finite)
    (hu : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) {z : X.S} (hz : z ∉ P)
    (hinj : Injective (dAt u z : E2 →L[ℝ] E)) {N : Set X.S} (hN : N ∈ 𝓝 z) {Z : Set Q}
    (hZ : Z.Finite) : ∃ y ∈ N, u y ∉ Z ∪ u '' P ∧
      ∀ y', u y' = u y → Injective (dAt u y' : E2 →L[ℝ] E) := by
  classical
  obtain ⟨κ, hκ, hzκ, hκ0, hκt, hκs⟩ := exists_centred_chart (E := E2) z
    (inter_mem hN (hP.isClosed.isOpen_compl.mem_nhds hz))
  obtain ⟨ψ, hψ, hzψ, hψ0, -, -⟩ := exists_centred_chart (E := E) (u z) univ_mem
  have h0t : (0 : E2) ∈ κ.target := hκt ▸ mem_univ _
  have hs0 : κ.symm 0 = z := by rw [← hκ0, κ.left_inv hzκ]
  set f : E2 → E := fun y => ψ (u (κ.symm y)) with hf
  have hc : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_reading hκ hψ h0t (hs0.symm ▸ hu z hz) (hs0.symm ▸ hzψ)
  have hi : Injective (fderiv ℝ f 0) := (injective_fderiv_reading hκ hψ h0t
    (hs0.symm ▸ (hu z hz).mdifferentiableAt one_ne_zero) (hs0.symm ▸ hzψ)).2 (hs0.symm ▸ hinj)
  -- a projection `p : E → ℝ²` with `p ∘ Df(0) = id`
  obtain ⟨p₀, hp₀⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f 0 : E2 →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hi)
  set p : E →L[ℝ] E2 := LinearMap.toContinuousLinearMap p₀ with hp
  have hpid : p.comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun v => congrArg (fun T : E2 →ₗ[ℝ] E2 => T v) hp₀
  set π : Q → E2 := fun q => p (ψ q) with hπ
  -- the critical values of `π ∘ u` over the chart of `Q`
  obtain ⟨ρ, s, hsupp, h1, -⟩ := p1na_surfaceIntegral_eq_sum X
  set K : X.S → Set E2 := fun i => {v | v ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧ X.areaPt i v ∉ P ∧
    u (X.areaPt i v) ∈ ψ.source ∧ ¬ Injective (dAt u (X.areaPt i v) : E2 →L[ℝ] E)} with hK
  set B : Set E2 := (⋃ i ∈ s, (fun v => π (u (X.areaPt i v))) '' K i) ∪ π '' (Z ∪ u '' P) with hB
  have hB0 : volume B = 0 := by
    refine measure_union_null ((measure_biUnion_null_iff s.countable_toSet).2 fun i _ => ?_)
      (((hZ.union (hP.image u)).image π).measure_zero volume)
    have hd : ∀ v ∈ K i, HasFDerivAt (fun v => π (u (X.areaPt i v)))
        ((dAt (fun y => π (u y)) (X.areaPt i v) : E2 →L[ℝ] E2).comp (X.areaT i v)) v := by
      intro v hv
      have h1 := ((hψ.mdiff hv.2.2.1).comp _ ((hu _ hv.2.1).mdifferentiableAt one_ne_zero))
      exact NodalSurface.hasFDerivAt_comp_areaPt hv.1
        ((p.differentiableAt.mdifferentiableAt).comp _ h1)
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun v hv => (hd v hv).hasFDerivWithinAt) fun v hv => ?_
    by_contra hdet
    refine hv.2.2.2 fun a b hab => ?_
    have hsurj : Surjective (X.areaT i v) := fun w => ⟨_, (p1na_areaT_inv X hv.1 w).1⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    have hum := (hu _ hv.2.1).mdifferentiableAt one_ne_zero
    have hch : (dAt (fun y => π (u y)) (X.areaPt i v) : E2 →L[ℝ] E2) =
        (dAt π (u (X.areaPt i v)) : E →L[ℝ] E2).comp (dAt u (X.areaPt i v) : E2 →L[ℝ] E) :=
      dAt_comp ((p.differentiableAt.mdifferentiableAt).comp _ (hψ.mdiff hv.2.2.1)) hum
    refine congrArg (X.areaT i v) (injective_of_det_ne_zero hdet ?_)
    rw [hch]
    simp only [ContinuousLinearMap.comp_apply, hab]
  -- the values of `π ∘ u` near `z` fill a neighbourhood
  have hst : HasStrictFDerivAt (fun y => p (f y)) (ContinuousLinearMap.id ℝ E2) 0 := by
    have := p.hasStrictFDerivAt.comp (0 : E2) (hc.hasStrictFDerivAt one_ne_zero)
    rwa [hpid] at this
  have hψs : ∀ᶠ y in 𝓝 (0 : E2), u (κ.symm y) ∈ ψ.source := by
    have h2 : ContinuousAt (fun y => u (κ.symm y)) 0 :=
      ContinuousAt.comp (g := u) (hs0.symm ▸ (hu z hz).continuousAt) (κ.continuousAt_symm h0t)
    exact h2.eventually (ψ.open_source.mem_nhds (by beta_reduce; rw [hs0]; exact hzψ))
  have himg : (fun y => p (f y)) '' {y | u (κ.symm y) ∈ ψ.source} ∈ 𝓝 (p (f 0)) := by
    rw [← hst.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 surjective_id)]
    exact image_mem_map hψs
  obtain ⟨w, ⟨y, hyψ, rfl⟩, hwB⟩ :
      ((fun y => p (f y)) '' {y | u (κ.symm y) ∈ ψ.source} \ B).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact (Measure.measure_pos_of_mem_nhds volume himg).ne' (measure_mono_null hne hB0)
  have hys : κ.symm y ∈ κ.source := κ.map_target (hκt ▸ mem_univ y)
  have hZP : u (κ.symm y) ∉ Z ∪ u '' P := fun h => hwB (Or.inr ⟨_, h, rfl⟩)
  refine ⟨κ.symm y, (hκs hys).1, hZP, fun y' hy' => ?_⟩
  by_contra hni
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ρ i y' ≠ 0 := by
    by_contra h
    push Not at h
    have := h1 y'
    rw [Finset.sum_eq_zero h] at this
    exact zero_ne_one this
  have hyi : y' ∈ (extChartAt 𝓘(ℝ, E2) i).source := hsupp i (subset_tsupport _ hne)
  have e := NodalSurface.areaPt_extChartAt (X := X) hyi
  refine hwB (Or.inl (mem_iUnion₂.2 ⟨i, hi, extChartAt 𝓘(ℝ, E2) i y',
    ⟨(extChartAt 𝓘(ℝ, E2) i).map_source hyi, ?_, ?_, ?_⟩, ?_⟩))
  · rw [e]; exact fun hP' => hZP (Or.inr ⟨y', hP', hy'⟩)
  · rw [e, hy']; exact hyψ
  · rw [e]; exact hni
  · change π (u (X.areaPt i _)) = p (f y)
    rw [e, hy']

end Sard

end GWMemoir.General
