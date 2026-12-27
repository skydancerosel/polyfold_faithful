import GWMemoir.General.DomainCompactnessCutDisks

/-!
# A neck closed by standard discs

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

Let `F_e`, `e = 1, …, N`, be injective holomorphic maps of the annuli `{η < |ζ| < 31/2}` into a noded surface `Z`, with disjoint images without special points.  The surface `Z` is cut along the circles `F_e(|ζ| = 3√5)`, and the ends are closed by discs.

* `CutSides Z F η`: the data; `CutSides.exists_neckSystem`: the annuli `{3 < |ζ| < 15}` as a `NeckSystem`.
* `CutSides.ext`: the map `F_e`, extended to `{η < |ζ| < ∞}` with values in the cut surface; the centre of the disc is the value at `∞`.
* `CutSides.holInto_ext`, `CutSides.ext_inj`: this map is holomorphic and injective; `CutSides.holInto_outer`, `CutSides.holInto_of_outer`: holomorphic maps into `Z` and into the cut surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.NeckSystem

noncomputable section

namespace SFT

variable {m N : ℕ} {Z : NodalSurface m}

/-- **Disjoint holomorphic annuli** `F_e : {η < |ζ| < 31/2} → Z`. -/
structure CutSides (Z : NodalSurface m) (F : Fin N → ℂ → Z.S) (η : ℝ) : Prop where
  pos : 0 < η
  le : η ≤ 1 / 2
  hol : ∀ e ζ, η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → HolInto Z (F e) ζ
  inj : ∀ e e' ζ ζ', η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → η < ‖ζ'‖ → ‖ζ'‖ < 31 / 2 → F e ζ = F e' ζ' → e = e' ∧ ζ = ζ'
  nodal : ∀ e ζ, η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → F e ζ ∉ nodalPts Z
  marked : ∀ e ζ i, η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → Z.marked i ≠ F e ζ

/-- The radius at which the annulus is cut, in the coordinate `ζ / 15`. -/
def cutS : ℝ := √(1 / 5)

theorem cutS_sq : cutS ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)

theorem cutS_pos : 0 < cutS := Real.sqrt_pos.2 (by norm_num)

theorem cutS_lt : cutS < 1 / 2 := by nlinarith [cutS_sq, cutS_pos]

namespace CutSides

variable {F : Fin N → ℂ → Z.S} {η : ℝ} (D : CutSides Z F η)

include D in
/-- The annuli `{3 < |ζ| < 15}` with the coordinates `v = ζ / 15`. -/
theorem exists_neckSystem : ∃ 𝔑 : NeckSystem Z N, (∀ e, 𝔑.s e = cutS) ∧ (∀ e, (𝔑.v e).source = F e '' {ζ | 3 < ‖ζ‖ ∧ ‖ζ‖ < 15}) ∧ ∀ e v, (𝔑.v e).symm v = F e (15 * v) := by
  have hη := D.le
  have n15 : ∀ v : ℂ, ‖15 * v‖ = 15 * ‖v‖ := fun v => by rw [norm_mul, Complex.norm_ofNat]
  have hO : IsOpen {v : ℂ | cutS ^ 2 < ‖v‖ ∧ ‖v‖ < 1} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hr : ∀ v ∈ {v : ℂ | cutS ^ 2 < ‖v‖ ∧ ‖v‖ < 1}, η < ‖15 * v‖ ∧ ‖15 * v‖ < 31 / 2 := fun v hv => by
    have h1 : 1 / 5 < ‖v‖ := by have := hv.1; rwa [cutS_sq] at this
    have h2 : ‖v‖ < 1 := hv.2
    rw [n15]; constructor <;> linarith
  have h1 : ∀ e, ∃ φ : OpenPartialHomeomorph Z.S ℂ, P1soHolChart Z φ ∧ φ.target = {v : ℂ | cutS ^ 2 < ‖v‖ ∧ ‖v‖ < 1} ∧ φ.source = (fun v => F e (15 * v)) '' {v : ℂ | cutS ^ 2 < ‖v‖ ∧ ‖v‖ < 1} ∧
      (∀ z, φ.symm z = F e (15 * z)) ∧ ∀ z ∈ {v : ℂ | cutS ^ 2 < ‖v‖ ∧ ‖v‖ < 1}, φ (F e (15 * z)) = z := fun e =>
    exists_holChart_of_injOn hO (fun v hv => (D.hol e _ (hr v hv).1 (hr v hv).2).comp_analytic (τ := fun v => 15 * v) (by fun_prop)) fun v hv v' hv' h =>
      mul_left_cancel₀ (by norm_num : (15 : ℂ) ≠ 0) (D.inj e e _ _ (hr v hv).1 (hr v hv).2 (hr v' hv').1 (hr v' hv').2 h).2
  choose v a1 a2 a3 a4 _ using h1
  have a5 : ∀ e, (v e).source = F e '' {ζ | 3 < ‖ζ‖ ∧ ‖ζ‖ < 15} := fun e => by
    rw [a3]
    ext p
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [cutS_sq] at h1
      exact ⟨15 * w, ⟨by rw [n15]; linarith, by rw [n15]; linarith⟩, rfl⟩
    · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
      refine ⟨ζ / 15, ⟨?_, ?_⟩, by change F e (15 * (ζ / 15)) = _; rw [mul_div_cancel₀ _ (by norm_num : (15 : ℂ) ≠ 0)]⟩
      · rw [cutS_sq, norm_div, Complex.norm_ofNat]; linarith
      · rw [norm_div, Complex.norm_ofNat]; linarith
  -- the discs at the nodal points
  let K : Set Z.S := ⋃ e, F e '' (closedBall 0 15 \ ball 0 3)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun e => (((isCompact_closedBall (0 : ℂ) 15).diff isOpen_ball).image_of_continuousOn fun ζ hζ => by
    have h1 := mem_closedBall_zero_iff.1 hζ.1
    have h2 : 3 ≤ ‖ζ‖ := not_lt.1 fun h => hζ.2 (mem_ball_zero_iff.2 h)
    exact (D.hol e ζ (by linarith) (by linarith)).1.continuousWithinAt).isClosed
  have hsub : ∀ e, (v e).source ⊆ K := fun e => by
    rw [a5]
    rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
    exact mem_iUnion.2 ⟨e, ζ, ⟨mem_closedBall_zero_iff.2 h2.le, fun h => (mem_ball_zero_iff.1 h).not_gt h1⟩, rfl⟩
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure Z (N := fun _ => Kᶜ) fun x => hK.isOpen_compl.mem_nhds fun hx => by
    obtain ⟨e, ζ, hζ, h⟩ := mem_iUnion.1 hx
    have h1 := mem_closedBall_zero_iff.1 hζ.1
    have h2 : 3 ≤ ‖ζ‖ := not_lt.1 fun h => hζ.2 (mem_ball_zero_iff.2 h)
    exact D.nodal e ζ (by linarith) (by linarith) (h ▸ x.2)
  refine ⟨{ 𝒟 := 𝒟, v := v, hol := a1, s := fun _ => cutS, s_pos := fun _ => cutS_pos, s_lt := fun _ => cutS_lt, target := a2, disjoint := ?_, off_disks := ?_, off_marked := ?_ }, fun _ => rfl, a5, a4⟩
  · intro e e' hne
    rw [a5, a5]
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩ ⟨ζ', ⟨h1', h2'⟩, h⟩
    exact hne (D.inj e' e ζ' ζ (by linarith) (by linarith) (by linarith) (by linarith) h).1.symm
  · exact fun x e => disjoint_left.2 fun p hp hp' => h𝒟 x hp.1 (hsub e hp')
  · intro i e
    rw [a5]
    rintro ⟨ζ, ⟨h1, h2⟩, h⟩
    exact D.marked e ζ i (by linarith) (by linarith) h.symm

/-- The surface `Z` with the annuli as a `NeckSystem`. -/
def sys : NeckSystem Z N := D.exists_neckSystem.choose

theorem sys_s (e : Fin N) : D.sys.s e = cutS := D.exists_neckSystem.choose_spec.1 e

theorem sys_source (e : Fin N) : (D.sys.v e).source = F e '' {ζ | 3 < ‖ζ‖ ∧ ‖ζ‖ < 15} := D.exists_neckSystem.choose_spec.2.1 e

theorem sys_symm (e : Fin N) (v : ℂ) : (D.sys.v e).symm v = F e (15 * v) := D.exists_neckSystem.choose_spec.2.2 e v

/-- Points outside of the annuli are not on the circles. -/
theorem mem_core_of_notMem {p : Z.S} (h : ∀ e ζ, 3 < ‖ζ‖ → ‖ζ‖ < 15 → F e ζ ≠ p) : p ∈ D.sys.core := mem_core_of_not fun e he => by
  rw [D.sys_source] at he
  obtain ⟨ζ, h1, h2⟩ := he
  exact h e ζ h1.1 h1.2 h2

theorem v_apply {e : Fin N} {ζ : ℂ} (h1 : 3 < ‖ζ‖) (h2 : ‖ζ‖ < 15) : D.sys.v e (F e ζ) = ζ / 15 := by
  have e1 : F e ζ = (D.sys.v e).symm (ζ / 15) := by rw [D.sys_symm, mul_div_cancel₀ _ (by norm_num : (15 : ℂ) ≠ 0)]
  rw [e1]
  refine (D.sys.v e).right_inv ?_
  rw [D.sys.target, D.sys_s, mem_ofPred_eq, cutS_sq, norm_div, Complex.norm_ofNat]
  constructor <;> linarith

theorem mem_core {e : Fin N} {ζ : ℂ} (h1 : η < ‖ζ‖) (h2 : ‖ζ‖ < 13 / 2) : F e ζ ∈ D.sys.core := by
  have hη := D.le
  by_cases h3 : 3 < ‖ζ‖
  · refine mem_core_of (e := e) (by rw [D.sys_source]; exact ⟨ζ, ⟨h3, by linarith⟩, rfl⟩) ?_
    rw [D.v_apply h3 (by linarith), D.sys_s, norm_div, Complex.norm_ofNat]
    intro h
    nlinarith [cutS_sq, cutS_pos]
  · refine D.mem_core_of_notMem fun e' ζ' a1 a2 h => ?_
    obtain ⟨-, rfl⟩ := D.inj e' e ζ' ζ (by linarith) (by linarith) h1 (by linarith) h
    exact h3 a1

theorem endPt_eq {e : Fin N} {ζ : ℂ} (h0 : ζ ≠ 0) : D.sys.endPt (e, false) (3 / ζ) = F e ζ := by
  have hs := cutS_sq
  rw [endPt, D.sys_symm]
  congr 1
  simp only [NeckSystem.flip, D.sys_s, hs, Bool.false_eq_true, if_false]
  push_cast; field_simp; norm_num

/-- The two descriptions of the annulus `{3 < |ζ| < 13/2}`. -/
theorem outer_eq {e : Fin N} {ζ : ℂ} (h1 : 3 < ‖ζ‖) (h2 : ‖ζ‖ < 13 / 2) : D.sys.outer (F e ζ) = D.sys.inner (e, false) (3 / ζ) := by
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hs := cutS_sq
  have h3 : ‖3 / ζ‖ = 3 / ‖ζ‖ := by rw [norm_div, Complex.norm_ofNat]
  have h4 : D.sys.s (e, false).1 < ‖3 / ζ‖ := by
    rw [D.sys_s, h3, lt_div_iff₀ (by linarith)]
    nlinarith [cutS_pos]
  have h5 : ‖3 / ζ‖ < 1 := by rw [h3, div_lt_one (by linarith)]; exact h1
  rw [← outer_endPt h4 h5, D.endPt_eq h0]

/-- **The map `F_e` with values in the cut surface**, extended to large `ζ`. -/
def ext (e : Fin N) (ζ : ℂ) : D.sys.cut.S := if ‖ζ‖ < 6 then D.sys.outer (F e ζ) else D.sys.inner (e, false) (3 / ζ)

/-- The centre of the disc. -/
def ctr (e : Fin N) : D.sys.cut.S := D.sys.inner (e, false) 0

theorem ext_outer {e : Fin N} {ζ : ℂ} (h : ‖ζ‖ < 13 / 2) : D.ext e ζ = D.sys.outer (F e ζ) := by
  by_cases h1 : ‖ζ‖ < 6
  · exact if_pos h1
  · rw [D.outer_eq (by linarith) h]; exact if_neg h1

theorem ext_inner {e : Fin N} {ζ : ℂ} (h : 3 < ‖ζ‖) : D.ext e ζ = D.sys.inner (e, false) (3 / ζ) := by
  by_cases h1 : ‖ζ‖ < 6
  · rw [← D.outer_eq h (by linarith)]; exact if_pos h1
  · exact if_neg h1

/-! ## Holomorphic maps -/

theorem holChart_of_p1so {X : NodalSurface m} {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) : HolChart X.j φ := ⟨h.smooth, h.smooth_symm, h.holo⟩

theorem p1so_of_holChart {X : NodalSurface m} {φ : OpenPartialHomeomorph X.S ℂ} (h : HolChart X.j φ) : P1soHolChart X φ := ⟨h.smooth, h.smooth_symm, h.holo⟩

/-- Holomorphic maps into `Z` off the circles are holomorphic maps into the cut surface. -/
theorem holInto_outer {𝔑 : NeckSystem Z N} {h : ℂ → Z.S} {z : ℂ} (hh : HolInto Z h z) (hc : h z ∈ 𝔑.core) : HolInto 𝔑.cut (fun w => 𝔑.outer (h w)) z := by
  obtain ⟨h1, ψ, hψ, h2, h3⟩ := hh
  have h4 := mem_coreChart_source (𝔑 := 𝔑) h2 hc
  refine ⟨ContinuousAt.comp (g := 𝔑.outer) (continuousAt_outer hc) h1, outerChart (𝔑.coreChart ψ) coreChart_source_subset,
    p1so_of_holChart (X := 𝔑.cut) (holChart_outerChart (𝔑 := 𝔑) coreChart_source_subset 𝔑.agreesOn_j (holChart_coreChart (holChart_of_p1so hψ))), outer_mem_source _ h4, h3.congr ?_⟩
  filter_upwards [h1.eventually ((𝔑.coreChart ψ).open_source.mem_nhds h4)] with w hw
  exact (outerChart_outer coreChart_source_subset hw).symm

/-- Holomorphic maps into the cut surface, near points of `Z`, are holomorphic maps into `Z`. -/
theorem holInto_of_outer {𝔑 : NeckSystem Z N} {h : ℂ → Z.S} {z : ℂ} (hh : HolInto 𝔑.cut (fun w => 𝔑.outer (h w)) z) (hc : ∀ᶠ w in 𝓝 z, h w ∈ 𝔑.core) : HolInto Z h z := by
  obtain ⟨ψ, hψ, h2⟩ := exists_holChart Z Z.j (h z)
  have h4 := mem_coreChart_source (𝔑 := 𝔑) h2 hc.self_of_nhds
  have hs : outerChart (𝔑.coreChart ψ) coreChart_source_subset (𝔑.outer (h z)) = 𝔑.coreChart ψ (h z) := outerChart_outer coreChart_source_subset h4
  have ho := outer_mem_source (𝔑 := 𝔑) coreChart_source_subset h4
  have ha := hh.read (p1so_of_holChart (X := 𝔑.cut) (holChart_outerChart (𝔑 := 𝔑) coreChart_source_subset 𝔑.agreesOn_j (holChart_coreChart hψ))) ho
  have hev : ∀ᶠ w in 𝓝 z, h w ∈ (𝔑.coreChart ψ).source := by
    filter_upwards [hc, hh.1.eventually ((outerChart (𝔑.coreChart ψ) coreChart_source_subset).open_source.mem_nhds ho)] with w hw hw'
    rw [outerChart, GluingRel.pushC_source] at hw'
    obtain ⟨_, ⟨p, hp, rfl⟩, h5⟩ := hw'
    rw [← outer_inj (coreChart_source_subset hp) hw h5]; exact hp
  have ha' : AnalyticAt ℂ (fun w => 𝔑.coreChart ψ (h w)) z := ha.congr (hev.mono fun w hw => outerChart_outer coreChart_source_subset hw)
  refine ⟨?_, ψ, p1so_of_holChart hψ, h2, ha'⟩
  have h6 : ContinuousAt (fun w => (𝔑.coreChart ψ).symm (𝔑.coreChart ψ (h w))) z := ContinuousAt.comp (g := (𝔑.coreChart ψ).symm) ((𝔑.coreChart ψ).continuousAt_symm ((𝔑.coreChart ψ).map_source h4)) ha'.continuousAt
  exact h6.congr (hev.mono fun w hw => (𝔑.coreChart ψ).left_inv hw)

theorem holInto_inner (𝔑 : NeckSystem Z N) (i : NeckEnd N) {w : ℂ} (hw : ‖w‖ < 1) : HolInto 𝔑.cut (𝔑.inner i) w := by
  have h1 := HolInto.of_chart (X := 𝔑.cut) (w := fun w => w) (z := w) (p1so_of_holChart (X := 𝔑.cut) (holChart_innerChart 𝔑.agreesOn_j i)) analyticAt_id (by rw [innerChart_target]; exact mem_ball_zero_iff.2 hw)
  exact h1.congr (Eventually.of_forall fun v => innerChart_symm v)

/-- **The extended map is holomorphic.** -/
theorem holInto_ext {e : Fin N} {ζ : ℂ} (h : η < ‖ζ‖) : HolInto D.sys.cut (D.ext e) ζ := by
  have hη := D.le
  by_cases h1 : ‖ζ‖ < 13 / 2
  · refine (holInto_outer (D.hol e ζ h (by linarith)) (D.mem_core h h1)).congr ?_
    filter_upwards [(continuous_norm.tendsto ζ).eventually_lt_const h1] with w hw using (D.ext_outer hw).symm
  · have h3 : 3 < ‖ζ‖ := by linarith
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have h4 : ‖3 / ζ‖ < 1 := by rw [norm_div, Complex.norm_ofNat, div_lt_one (by linarith)]; exact h3
    refine ((holInto_inner D.sys (e, false) h4).comp_analytic (τ := fun ζ => 3 / ζ) (analyticAt_const.div analyticAt_id h0)).congr ?_
    filter_upwards [(continuous_norm.tendsto ζ).eventually_const_lt h3] with w hw using (D.ext_inner hw).symm

/-- A point of `Z` which is a value of the extended map. -/
theorem of_outer_eq_ext {p : Z.S} (hp : p ∈ D.sys.core) {e : Fin N} {ζ : ℂ} (h : η < ‖ζ‖) (h1 : D.sys.outer p = D.ext e ζ) : ‖ζ‖ < 7 ∧ p = F e ζ := by
  have hη := D.le
  by_cases h2 : ‖ζ‖ < 13 / 2
  · rw [D.ext_outer h2] at h1
    exact ⟨by linarith, outer_inj hp (D.mem_core h h2) h1⟩
  · have h3 : 3 < ‖ζ‖ := by linarith
    have h4 : ‖3 / ζ‖ < 1 := by rw [norm_div, Complex.norm_ofNat, div_lt_one (by linarith)]; exact h3
    rw [D.ext_inner h3] at h1
    obtain ⟨h5, h7⟩ := outer_eq_inner hp h4 h1
    rw [D.sys_s, norm_div, Complex.norm_ofNat, lt_div_iff₀ (by linarith)] at h5
    refine ⟨?_, h7.trans (D.endPt_eq (norm_pos_iff.1 (by linarith)))⟩
    by_contra h6
    nlinarith [cutS_sq, cutS_pos]

/-- **The extended maps are injective**, with disjoint images. -/
theorem ext_inj {e e' : Fin N} {ζ ζ' : ℂ} (h : η < ‖ζ‖) (h' : η < ‖ζ'‖) (heq : D.ext e ζ = D.ext e' ζ') : e = e' ∧ ζ = ζ' := by
  have hη := D.le
  by_cases h2 : ‖ζ‖ < 13 / 2
  · rw [D.ext_outer h2] at heq
    obtain ⟨h3, h4⟩ := D.of_outer_eq_ext (D.mem_core h h2) h' heq
    exact D.inj _ _ _ _ h (by linarith) h' (by linarith) h4
  by_cases h2' : ‖ζ'‖ < 13 / 2
  · rw [D.ext_outer h2'] at heq
    obtain ⟨h3, h4⟩ := D.of_outer_eq_ext (D.mem_core h' h2') h heq.symm
    have h5 := D.inj _ _ _ _ h' (by linarith) h (by linarith) h4
    exact ⟨h5.1.symm, h5.2.symm⟩
  have a : ∀ ζ : ℂ, ¬ ‖ζ‖ < 13 / 2 → ‖3 / ζ‖ < 1 := fun ζ h => by
    rw [norm_div, Complex.norm_ofNat, div_lt_one (by linarith)]; linarith
  rw [D.ext_inner (by linarith), D.ext_inner (by linarith)] at heq
  obtain ⟨h3, h4⟩ := inner_inj (a ζ h2) (a ζ' h2') heq
  refine ⟨congrArg Prod.fst h3, ?_⟩
  have h5 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  have h6 : ζ' ≠ 0 := norm_pos_iff.1 (by linarith)
  field_simp at h4
  exact h4.symm

theorem ext_ne_ctr {e e' : Fin N} {ζ : ℂ} (h : η < ‖ζ‖) : D.ext e ζ ≠ D.ctr e' := fun heq => by
  have hη := D.le
  by_cases h2 : ‖ζ‖ < 13 / 2
  · rw [D.ext_outer h2] at heq
    exact outer_ne_center (D.mem_core h h2) heq
  · rw [D.ext_inner (by linarith)] at heq
    have h4 : ‖3 / ζ‖ < 1 := by rw [norm_div, Complex.norm_ofNat, div_lt_one (by linarith)]; linarith
    have h5 := (inner_inj h4 (by simp) heq).2
    have h6 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero (by norm_num) h6 h5

theorem ctr_inj {e e' : Fin N} (h : D.ctr e = D.ctr e') : e = e' := congrArg Prod.fst (inner_inj (by simp) (by simp) h).1

/-! ## Open sets -/

theorem isOpen_ext_image (e : Fin N) {O : Set ℂ} (hO : IsOpen O) (h : ∀ ζ ∈ O, η < ‖ζ‖) : IsOpen (D.ext e '' O) := by
  obtain ⟨φ, -, -, h3, -⟩ := exists_holChart_of_injOn (X := D.sys.cut) hO (fun ζ hζ => D.holInto_ext (h ζ hζ)) fun ζ hζ ζ' hζ' h1 => (D.ext_inj (h ζ hζ) (h ζ' hζ') h1).2
  rw [← h3]; exact φ.open_source

theorem isOpen_outer_image {𝔑 : NeckSystem Z N} {O : Set Z.S} (hO : IsOpen O) (h : O ⊆ 𝔑.core) : IsOpen (𝔑.outer '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ψ, hψ, h2⟩ := exists_holChart Z Z.j p
  have hs : (ψ.restrOpen O hO).source ⊆ 𝔑.core := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right.trans h
  have hp' : p ∈ (ψ.restrOpen O hO).source := by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨h2, hp⟩
  refine mem_of_superset ((outerChart (ψ.restrOpen O hO) hs).open_source.mem_nhds (outer_mem_source hs hp')) ?_
  rw [outerChart, GluingRel.pushC_source]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hq
  exact ⟨q, hq.2, rfl⟩

/-- A neighbourhood of the centre of a disc. -/
theorem ctr_nhds (e : Fin N) : insert (D.ctr e) (D.ext e '' {ζ | 3 < ‖ζ‖}) ∈ 𝓝 (D.ctr e) := by
  have h1 : (D.sys.innerChart (e, false)).source ∈ 𝓝 (D.ctr e) := (D.sys.innerChart (e, false)).open_source.mem_nhds (inner_mem_source (𝔑 := D.sys) (by simp))
  refine mem_of_superset h1 fun x hx => ?_
  have h2 := (D.sys.innerChart (e, false)).map_source hx
  have h3 := (D.sys.innerChart (e, false)).left_inv hx
  rw [innerChart_target, mem_ball_zero_iff] at h2
  rw [innerChart_symm] at h3
  set w := D.sys.innerChart (e, false) x
  by_cases h0 : w = 0
  · rw [h0] at h3; exact Or.inl h3.symm
  · have h4 : 0 < ‖w‖ := norm_pos_iff.2 h0
    have h5 : 3 < ‖3 / w‖ := by rw [norm_div, Complex.norm_ofNat, lt_div_iff₀ h4]; linarith
    exact Or.inr ⟨3 / w, h5, by rw [D.ext_inner h5, div_div_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)]; exact h3⟩

/-- `F_e(ζ)` tends to the centre of the disc for `ζ → ∞`. -/
theorem tendsto_ext (e : Fin N) : Tendsto (D.ext e) (comap norm atTop) (𝓝 (D.ctr e)) := by
  have h1 : ContinuousAt (D.sys.inner (e, false)) 0 := (holInto_inner D.sys (e, false) (w := 0) (by simp)).1
  have h2 : Tendsto (fun ζ : ℂ => 3 / ζ) (comap norm atTop) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun ζ : ℂ => 3 / ‖ζ‖) (fun ζ => by rw [norm_div, Complex.norm_ofNat]) ?_
    exact (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap
  refine (h1.tendsto.comp h2).congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (3 : ℝ))] with ζ hζ using (D.ext_inner hζ).symm

end CutSides

end SFT
