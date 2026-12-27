import SFT.Building.BreakingEnds
import SFT.Building.PubArea

/-!
# The limit and the members of a sequence which breaks are holomorphic buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 7.3.

The data `brkB`, `brkBn` of `SFT.Building.BreakingSequence`, for the ellipsoid with weights `1` and `b`, `1 < b < 2` irrational.

* `cylHol_chart`, `om_chart_ne`: holomorphic maps `f : ℂ → ℂ² ∖ 0` in a holomorphic chart; the points at which `u^*ω` is not zero.
* **`isPubBuilding_brkB`**, **`isPubBuilding_brkBn`**: both are buildings in the sense of the compactness theorem, with the asymptotics at all punctures.
* **`exists_breaking`**: a sequence of buildings with one floor which converges to a building with two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace Ellipsoid

variable {b : ℝ}

/-! ## 1. Holomorphic maps in a chart -/

section Chart

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {φ : OpenPartialHomeomorph M ℂ} {y : M} {f : ℂ → ℂ × ℂ} {f' : ℂ × ℂ}

theorem hasMFDerivAt_chart (hφ : HolChart k φ) (hy : y ∈ φ.source) (hf : HasDerivAt f f' (φ y)) :
    ∃ L : E2 →L[ℝ] ℂ × ℂ, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ × ℂ) (fun y => f (φ y)) y L ∧ (∀ v, L (k.J y v) = Complex.I • L v) ∧ ∃ v, L v = f' := by
  obtain ⟨D, hDe⟩ : ∃ D : E2 →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y := ⟨_, rfl⟩
  have hD : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y D := hDe ▸ ((hφ.smooth y hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hJ : ∀ v, D (k.J y v) = Complex.I * D v := fun v => by rw [hDe]; exact hφ.holo y hy v
  have hF : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ) (φ y) := hf.hasFDerivAt.restrictScalars ℝ
  obtain ⟨L, hLe⟩ : ∃ L : E2 →L[ℝ] ℂ × ℂ, L = ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ).comp D := ⟨_, rfl⟩
  have hL : ∀ v, L v = D v • f' := fun v => by rw [hLe]; rfl
  refine ⟨L, hLe ▸ hF.hasMFDerivAt.comp y hD, fun v => ?_, ?_⟩
  · rw [hL, hL, hJ, mul_smul]
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) := (hφ.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)
    obtain ⟨D', hD'e⟩ : ∃ D' : ℂ →L[ℝ] E2, D' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) := ⟨_, rfl⟩
    have hD' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) D' := hD'e ▸ h1.hasMFDerivAt
    have hD2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm (φ y)) D := by rwa [φ.left_inv hy]
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => φ (φ.symm z)) (φ y) (D.comp D' : ℂ →L[ℝ] ℂ) := HasMFDerivAt.comp (φ y) hD2 hD'
    have h3 : (fun z => φ (φ.symm z)) =ᶠ[𝓝 (φ y)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz using φ.right_inv hz
    have h4 : D.comp D' = ContinuousLinearMap.id ℝ ℂ := hasMFDerivAt_unique (h2.congr_of_eventuallyEq h3.symm) (hasMFDerivAt_id _)
    refine ⟨D' 1, ?_⟩
    have h5 : D (D' 1) = 1 := DFunLike.congr_fun h4 1
    rw [hL, h5, one_smul]

theorem cylHol_chart (hb : 1 ≤ b) (hφ : HolChart k φ) (hy : y ∈ φ.source) (hs : ContDiffAt ℝ ∞ f (φ y)) (hf : HasDerivAt f f' (φ y)) (h0 : f (φ y) ≠ 0) :
    CylHol (ellCJ hb).Jtilde k (fun y => lev b (f (φ y))) (fun y => sph b (f (φ y))) y := by
  obtain ⟨L, hL, hh, -⟩ := hasMFDerivAt_chart hφ hy hf
  exact cylHol_ell hb (hs.contMDiffAt.comp y (hφ.smooth y hy)) h0 hL hh

/-- **`u^*ω` is not zero** where `f'` is not a multiple of `(f₁, b f₂)`; here at the points with real `f`. -/
theorem om_chart_ne (hb : 1 ≤ b) (hφ : HolChart k φ) (hy : y ∈ φ.source) (hs : ContDiffAt ℝ ∞ f (φ y)) (hf : HasDerivAt f f' (φ y)) (h0 : f (φ y) ≠ 0) (h1 : (f (φ y)).1.im = 0) (h2 : (f (φ y)).2.im = 0)
    (h : f'.1.re * (b * (f (φ y)).2.re) ≠ (f (φ y)).1.re * f'.2.re) : ∃ v, pullOm (ellSH hb).om (fun y => sph b (f (φ y))) y v (k.J y v) ≠ 0 := by
  obtain ⟨L, hL, hh, v, hv⟩ := hasMFDerivAt_chart hφ hy hf
  have hc := cylHol_chart hb hφ hy hs hf h0
  refine ⟨v, fun hz => h ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ × ℂ →L[ℝ] R3, T = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) (sph b) (f (φ y)) := ⟨_, rfl⟩
  have hT' : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, R3) (sph b) (f (φ y)) T := hT ▸ ((contMDiffAt_sph hb h0).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨U, hU⟩ : ∃ U : E2 →L[ℝ] R3, U = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) (fun y => sph b (f (φ y))) y := ⟨_, rfl⟩
  have e2 : U = T.comp L := hU.trans (hT'.comp y hL).mfderiv
  have e3 : ∃ r : ℝ, U (k.J y v) = r • (ellSH hb).reeb (sph b (f (φ y))) + (ellCJ hb).J (sph b (f (φ y))) (U v) := by
    have a1 := congrArg Prod.snd (hc.holo v)
    rw [(ellCJ hb).Jtilde_apply] at a1
    rw [hU]
    exact ⟨_, a1⟩
  obtain ⟨r, hr⟩ := e3
  have e4 : (ellSH hb).om (sph b (f (φ y))) ![U v, U (k.J y v)] = 0 := by
    rw [← twoL_apply, hU]; exact hz
  rw [hr] at e4
  have e5 := eq_reeb_of_om_eq_zero (ellCJ hb) _ e4
  set c := (ellSH hb).lam (sph b (f (φ y))) ![U v]
  have e6 : T f' = c • (ellSH hb).reeb (sph b (f (φ y))) := by rw [← e5, e2, ContinuousLinearMap.comp_apply, hv]
  have e7 := Dv_inc_deriv hb h0 hT' f'
  rw [e6, map_smul, inc_reeb, incl_sph hb h0] at e7
  set ℓ := fderiv ℝ (lev b) (f (φ y)) f'
  have a0 := congrArg (fun w : R4 => w 0) e7
  have a2 := congrArg (fun w : R4 => w 2) e7
  simp [scl, Dv, Rv, P1, P2, co_apply, h1, h2] at a0 a2
  have x1 := (Real.exp_pos (-lev b (f (φ y)))).ne'
  have x2 := (Real.exp_pos (b * -lev b (f (φ y)))).ne'
  have b0 : ℓ * (f (φ y)).1.re = f'.1.re := by
    refine mul_left_cancel₀ x1 ?_
    linear_combination a0
  have b2 : ℓ * (b * (f (φ y)).2.re) = f'.2.re := by
    refine mul_left_cancel₀ x2 ?_
    have : b * -lev b (f (φ y)) = -(b * lev b (f (φ y))) := by ring
    rw [this]
    linear_combination a2
  rw [← b0, ← b2]; ring

end Chart

/-! ## 2. The maps -/

theorem hasDerivAt_quad (κ δ w : ℂ) : HasDerivAt (fun w : ℂ => (w, κ + δ * w ^ 2)) (1, δ * (2 * w)) w := by
  have h1 : HasDerivAt (fun w : ℂ => κ + δ * w ^ 2) (δ * (2 * w)) w := by
    have := ((hasDerivAt_pow 2 w).const_mul δ).const_add κ
    simpa using this
  exact (hasDerivAt_id w).prodMk h1

theorem contDiff_quad (κ δ : ℂ) : ContDiff ℝ ∞ fun w : ℂ => (w, κ + δ * w ^ 2) := by fun_prop

/-- Both limit maps have the form `(w, κ + δ w²)`. -/
theorem limF_eq (i : Bool) : limF i = fun w => (w, (if i then 0 else 1) + (if i then 1 else 0) * w ^ 2) := by
  cases i <;> funext w <;> simp [limF]

theorem hasDerivAt_limF (i : Bool) (w : ℂ) : HasDerivAt (limF i) (1, (if i then 1 else 0) * (2 * w)) w := by
  rw [limF_eq]; exact hasDerivAt_quad _ _ _

theorem contDiff_limF (i : Bool) : ContDiff ℝ ∞ (limF i) := by
  rw [limF_eq]; exact contDiff_quad _ _

theorem hol_kX (i : Bool) : HolChart brkX.j (kX i zetaS) := holChart_of (isHolChart_kX i (holChart_kp false) (ce_mem false).1 (ce_mem false).2)
theorem hol_kZ : HolChart brkZ.j (kZ false) := holChart_kZ false

theorem near_brkB (hb : 1 ≤ b) {i : Bool} {y : brkX.S} (hy : y ∈ (kX i zetaS).source) : (brkB hb).a =ᶠ[𝓝 y] (fun y => lev b (limF i (kX i zetaS y))) ∧ (brkB hb).u =ᶠ[𝓝 y] fun y => sph b (limF i (kX i zetaS y)) := by
  have h : ∀ᶠ z in 𝓝 y, ∃ p, z = bp i p := by
    filter_upwards [(kX i zetaS).open_source.mem_nhds hy] with z hz
    obtain ⟨p, -, rfl⟩ := mem_kX.1 hz; exact ⟨p, rfl⟩
  refine ⟨?_, ?_⟩ <;>
  · filter_upwards [h] with z hz
    obtain ⟨p, rfl⟩ := hz
    beta_reduce
    rw [kX_bp]; rfl

theorem kZ_apply (p : S2) : kZ false (zp p) = zetaS p := liftChart_sp _ _ _

theorem near_brkBn (hb : 1 ≤ b) (ε : ℝ) : (brkBn hb ε).a = (fun y => lev b (brkF b ε (kZ false y))) ∧ (brkBn hb ε).u = fun y => sph b (brkF b ε (kZ false y)) := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩ <;>
  · obtain ⟨p, rfl⟩ := zp_surj y
    beta_reduce
    rw [kZ_apply]; rfl

theorem limF_ne {i : Bool} {p : S2} (h : i = true → p ≠ zeroS) (hp : p ≠ inftyS) : limF i (zetaS p) ≠ 0 := fun h0 => by
  cases i
  · exact one_ne_zero (congrArg Prod.snd h0)
  · have h1 : zetaS p = 0 := congrArg Prod.fst h0
    refine h rfl ?_
    have h2 : p ∈ zetaS.source := mem_zetaS_source.2 hp
    rw [← zetaS.left_inv h2, h1]; rfl

/-- A point which is not a puncture of the limit. -/
theorem notMem_punct (hb : 1 ≤ b) {i : Bool} {p : S2} : bp i p ∉ (brkB hb).punct ↔ p ≠ inftyS ∧ (i = true → p ≠ zeroS) := by
  rw [mem_punct_brkB, mem_nodalPts_brkX, bp_inj]
  cases i <;> simp [ex]

theorem brkB_cylHol (hb : 1 ≤ b) {x : brkX.S} (hx : x ∉ (brkB hb).punct) : CylHol (ellCJ hb).Jtilde brkX.j (brkB hb).a (brkB hb).u x := by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  obtain ⟨h1, h2⟩ := (notMem_punct hb).1 hx
  have hy : bp i p ∈ (kX i zetaS).source := mem_kX.2 ⟨p, mem_zetaS_source.2 h1, rfl⟩
  obtain ⟨e1, e2⟩ := near_brkB hb hy
  refine CylHol.congr ?_ e1 e2
  have h0 : limF i (kX i zetaS (bp i p)) ≠ 0 := by rw [kX_bp]; exact limF_ne h2 h1
  exact cylHol_chart hb (hol_kX i) hy (contDiff_limF i).contDiffAt (hasDerivAt_limF i _) h0

theorem punct_brkBn (hb : 1 ≤ b) (ε : ℝ) : (brkBn hb ε).posAll = {zp inftyS} ∧ (brkBn hb ε).negAll = ∅ ∧ (brkBn hb ε).punct = {zp inftyS} ∧ ∀ x y, ¬ (brkBn hb ε).IsIface x y := by
  have hi : ∀ x y, ¬ (brkBn hb ε).IsIface x y := fun x y h => by
    have h2 := h.2; change 0 = 0 + 1 at h2; omega
  have h1 : (brkBn hb ε).posAll = {zp inftyS} := by
    ext x; exact ⟨fun h => h.elim id fun ⟨y, hy⟩ => absurd hy (hi _ _), fun h => Or.inl h⟩
  have h2 : (brkBn hb ε).negAll = ∅ := by
    ext x; exact ⟨fun h => h.elim id fun ⟨y, hy⟩ => absurd hy (hi _ _), fun h => absurd h (notMem_empty _)⟩
  exact ⟨h1, h2, by rw [BuildingData.punct, h1, h2, union_empty], hi⟩

theorem mem_kZ {p : S2} (h : p ≠ inftyS) : zp p ∈ (kZ false).source := by
  rw [kZ, liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]; exact ⟨p, mem_zetaS_source.2 h, rfl⟩

theorem brkBn_cylHol (hb : 1 ≤ b) (ε : ℝ) {x : brkZ.S} (hx : x ∉ (brkBn hb ε).punct) : CylHol (ellCJ hb).Jtilde brkZ.j (brkBn hb ε).a (brkBn hb ε).u x := by
  obtain ⟨p, rfl⟩ := zp_surj x
  rw [(punct_brkBn hb ε).2.2.1, mem_singleton_iff, zp_inj] at hx
  rw [(near_brkBn hb ε).1, (near_brkBn hb ε).2]
  exact cylHol_chart hb hol_kZ (mem_kZ hx) (contDiff_quad _ _).contDiffAt (hasDerivAt_quad _ _ _) (brkF_ne _)

/-! ## 3. The area -/

theorem component_bp (i j : Bool) (p q : S2) : bp j q ∈ connectedComponent (bp i p) ↔ i = j := by
  have h : connectedComponent (bp i p) = range (sp i) := component_sp i p
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => (sp_inj.1 hr).1, fun h => by subst h; exact ⟨q, rfl⟩⟩

theorem finite_brkB (hb : 1 ≤ b) : (brkB hb).punct.Finite := by
  refine ((finite_singleton (bp true inftyS)).union brkX.finite_nodalPts).subset fun x hx => ?_
  exact (mem_punct_brkB hb).1 hx

theorem punct_cases (hb : 1 ≤ b) {x : brkX.S} (hx : x ∈ (brkB hb).punct) : x = bp true inftyS ∨ x = bp false inftyS ∨ x = bp true zeroS := by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  rcases (mem_punct_brkB hb).1 hx with h | h
  · exact Or.inl h
  · rw [mem_nodalPts_brkX.1 h]; cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem integrable_brkB (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) : brkX.Integrable (pullOm (ellSH hb).om (brkB hb).u) := by
  refine integrable_of_pubEnd (ellCJ hb) le_rfl (isNondegenerate_ell hb hirr) (finite_brkB hb) (fun x hx => brkB_cylHol hb hx) fun z hz => ?_
  rcases punct_cases hb hz with rfl | rfl | rfl
  · exact ⟨true, _, (orb2 hb).2, pubEnd_top hb hb2⟩
  · exact ⟨true, _, (orb1 hb).2, pubEnd_lower hb⟩
  · exact ⟨false, _, (orb1 hb).2, pubEnd_upper hb hb2⟩

theorem zetaS_symm_ne (w : ℂ) : zetaS.symm w ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ _))

/-- **Both floors of the limit have positive area.** -/
theorem area_brkB (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) (x : brkX.S) : 0 < (brkB hb).area x := by
  obtain ⟨i, p, rfl⟩ := bp_surj x
  -- the point `w = 0` of the lower and the point `w = 1` of the upper floor
  obtain ⟨w, hw0, hw1, hw2⟩ : ∃ w : ℂ, (i = true → w ≠ 0) ∧ w.im = 0 ∧ (i = false → w = 0) ∧ (i = true → w = 1) := by
    cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hq : zetaS (zetaS.symm w) = w := zetaS_symm_apply w
  have hp : bp i (zetaS.symm w) ∉ (brkB hb).punct := (notMem_punct hb).2 ⟨zetaS_symm_ne w, fun h h' => hw0 h (by rw [← hq, h', zetaS_zeroS])⟩
  have hy : bp i (zetaS.symm w) ∈ (kX i zetaS).source := mem_kX.2 ⟨_, mem_zetaS_source.2 (zetaS_symm_ne w), rfl⟩
  have hφ : kX i zetaS (bp i (zetaS.symm w)) = w := by rw [kX_bp, hq]
  have h0 : limF i w ≠ 0 := by
    have := limF_ne (i := i) (p := zetaS.symm w) (fun h h' => hw0 h (by rw [← hq, h', zetaS_zeroS])) (zetaS_symm_ne w)
    rwa [hq] at this
  obtain ⟨v, hv⟩ := om_chart_ne (f := limF i) (f' := (1, (if i then 1 else 0) * (2 * w))) hb (hol_kX i) hy (contDiff_limF i).contDiffAt
    (by rw [hφ]; exact hasDerivAt_limF i w) (by rwa [hφ]) (by rw [hφ, limF_eq]; exact hw1) (by
      rw [hφ, limF_eq]; cases i
      · simp
      · rw [hw2.2 rfl]; simp) (by
      rw [hφ, limF_eq]; cases i
      · rw [hw2.1 rfl]; simp; linarith
      · rw [hw2.2 rfl]; simp; exact hb2.ne)
  refine BuildingData.area_pos (J := ellCJ hb) (finite_brkB hb) (fun x hx => brkB_cylHol hb hx) (integrable_brkB hb hb2 hirr) ((component_bp i i p _).2 rfl) hp (v := v) ?_
  rwa [pullOm_congr (near_brkB hb hy).2]

theorem area_brkBn (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) {ε : ℝ} (hε : 0 < ε) (x : brkZ.S) : 0 < (brkBn hb ε).area x := by
  obtain ⟨p, rfl⟩ := zp_surj x
  have hpu := (punct_brkBn hb ε).2.2.1
  have hfin : (brkBn hb ε).punct.Finite := by rw [hpu]; exact finite_singleton _
  have hint : brkZ.Integrable (pullOm (ellSH hb).om (brkBn hb ε).u) := by
    refine integrable_of_pubEnd (ellCJ hb) le_rfl (isNondegenerate_ell hb hirr) hfin (fun x hx => brkBn_cylHol hb ε hx) fun z hz => ?_
    rw [hpu] at hz
    obtain rfl : z = zp inftyS := hz
    exact ⟨true, _, (orb2 hb).2, pubEnd_seq hb hb2 hε⟩
  have hφ : kZ false (zp zeroS) = 0 := by rw [kZ_apply, zetaS_zeroS]
  obtain ⟨v, hv⟩ := om_chart_ne (y := zp zeroS) (f := brkF b ε) hb hol_kZ (mem_kZ zeroS_ne_inftyS) (contDiff_quad _ _).contDiffAt (hasDerivAt_quad _ _ _) (brkF_ne _) (by rw [hφ]; simp [brkF]) (by rw [hφ]; simp [brkF])
    (by rw [hφ]; simp [brkF]; linarith)
  have hc : zp zeroS ∈ connectedComponent (zp p) := by
    have h : connectedComponent (zp p) = range (sp ()) := component_sp () p
    rw [h]; exact ⟨zeroS, rfl⟩
  refine BuildingData.area_pos (J := ellCJ hb) hfin (fun x hx => brkBn_cylHol hb ε hx) hint hc ?_ (v := v) ?_
  · rw [hpu, mem_singleton_iff, zp_inj]; exact zeroS_ne_inftyS
  · rwa [(near_brkBn hb ε).2]

/-! ## 4. The buildings -/

theorem orbit_brkB (hb : 1 ≤ b) : (brkB hb).orbit (bp true inftyS) = some (orb2 hb) ∧ (brkB hb).orbit (bp false inftyS) = some (orb1 hb) ∧ (brkB hb).orbit (bp true zeroS) = some (orb1 hb) := by
  have h1 : bp false inftyS ≠ bp true inftyS := fun h => Bool.false_ne_true (bp_inj.1 h).1
  have h2 : bp true zeroS ≠ bp true inftyS := fun h => zeroS_ne_inftyS (bp_inj.1 h).2
  refine ⟨if_pos rfl, ?_, ?_⟩
  · exact (if_neg h1).trans (if_pos (mem_nodalPts_brkX.2 rfl))
  · exact (if_neg h2).trans (if_pos (mem_nodalPts_brkX.2 rfl))

theorem orb1_ne_orb2 (hb : 1 ≤ b) : orb1 hb ≠ orb2 hb := fun h => by
  have h1 : (1 : ℕ) = 2 := congrArg (fun P : orbits (ellSH hb) => P.1.k) h
  omega

theorem posAll_brkB (hb : 1 ≤ b) {z : brkX.S} (hz : z ∈ (brkB hb).posAll) : z = bp true inftyS ∨ z = bp false inftyS := by
  rcases hz with h | ⟨y, hy⟩
  · exact Or.inl h
  · exact Or.inr ((iface_brkB hb).1 hy).1

theorem negAll_brkB (hb : 1 ≤ b) {z : brkX.S} (hz : z ∈ (brkB hb).negAll) : z = bp true zeroS := by
  rcases hz with h | ⟨y, hy⟩
  · exact absurd h (notMem_empty _)
  · exact ((iface_brkB hb).1 hy).2

/-- **No component of the limit is a trivial cylinder**: the plane has no negative puncture, and the ends of the cylinder have different orbits. -/
theorem not_trivial_brkB (hb : 1 ≤ b) (x : brkX.S) : ¬ (brkB hb).IsTrivialCyl x := by
  rintro ⟨-, z, hz, z', hz', -, hsp, ho, -⟩
  obtain rfl := negAll_brkB hb hz'
  rcases posAll_brkB hb hz with rfl | rfl
  · rw [(orbit_brkB hb).1, (orbit_brkB hb).2.2] at ho
    exact orb1_ne_orb2 hb (Option.some.inj ho).symm
  · obtain ⟨i, p, rfl⟩ := bp_surj x
    have h1 := (component_bp i false p _).1 (hsp.symm.subset (mem_insert _ _)).2
    have h2 := (component_bp i true p _).1 (hsp.symm.subset (mem_insert_of_mem _ rfl)).2
    exact Bool.false_ne_true (h1.symm.trans h2)

/-- **The limit is a holomorphic building** with two floors. -/
theorem isPubBuilding_brkB (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) : (brkB hb).IsPubBuilding (ellCJ hb) where
  finite_neg := finite_empty
  finite_mark := finite_empty
  finite_pos := finite_singleton _
  neg_mark := disjoint_empty _
  neg_pos := empty_disjoint _
  mark_pos := empty_disjoint _
  free_nodal := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain rfl : x = bp true inftyS := by simpa [brkB] using hx
    exact zeroS_ne_inftyS (mem_nodalPts_brkX.1 hx').symm
  floor_const := by
    have h : Continuous fun x : (Σ _ : Bool, S2) => x.1 := continuous_sigma fun _ => continuous_const
    exact (IsLocallyConstant.iff_continuous _).2 ((continuous_of_discreteTopology (f := fun i : Bool => if i then 1 else 0)).comp h)
  floor_le x := by change (if x.1 then 1 else 0) ≤ 1; split_ifs <;> omega
  floor_node x y h := by
    rcases node_cases h with h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ((iface_brkB hb).2 h))
    · exact Or.inr (Or.inr ((iface_brkB hb).2 ⟨h2, h1⟩))
  floor_neg x hx := absurd hx (notMem_empty _)
  floor_pos x hx := by obtain rfl : x = bp true inftyS := hx; rfl
  orbit_none x := by
    by_cases h1 : x = bp true inftyS
    · subst h1
      rw [(orbit_brkB hb).1]
      exact ⟨fun h => absurd h (by simp), fun h => absurd ((mem_punct_brkB hb).2 (Or.inl rfl)) h⟩
    · by_cases h2 : x ∈ brkX.nodalPts
      · have : (brkB hb).orbit x = some (orb1 hb) := (if_neg h1).trans (if_pos h2)
        rw [this]
        exact ⟨fun h => absurd h (by simp), fun h => absurd ((mem_punct_brkB hb).2 (Or.inr h2)) h⟩
      · have : (brkB hb).orbit x = none := (if_neg h1).trans (if_neg h2)
        exact ⟨fun _ h => ((mem_punct_brkB hb).1 h).elim h1 h2, fun _ => this⟩
  orbit_iface z z' h := by
    obtain ⟨rfl, rfl⟩ := (iface_brkB hb).1 h
    exact (orbit_brkB hb).2.1.trans (orbit_brkB hb).2.2.symm
  smooth_a x hx := (brkB_cylHol hb hx).smooth_a
  smooth_u x hx := (brkB_cylHol hb hx).smooth_u
  hol x hx v := (brkB_cylHol hb hx).holo v
  nodal x y h := by
    rcases node_cases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := h.2; change 0 = 1 at h2; omega
    · have h2 := h.2; change 1 = 0 at h2; omega
  end_pos z hz P hP := by
    rcases posAll_brkB hb hz with rfl | rfl
    · obtain rfl := Option.some.inj ((orbit_brkB hb).1.symm.trans hP); exact pubEnd_top hb hb2
    · obtain rfl := Option.some.inj ((orbit_brkB hb).2.1.symm.trans hP); exact pubEnd_lower hb
  end_neg z hz P hP := by
    obtain rfl := negAll_brkB hb hz
    obtain rfl := Option.some.inj ((orbit_brkB hb).2.2.symm.trans hP); exact pubEnd_upper hb hb2
  angle_iface z z' h := by
    obtain ⟨rfl, rfl⟩ := (iface_brkB hb).1 h
    obtain ⟨v, hv⟩ : ∃ v, brkX.dφ (kX false etaS) (bp false inftyS) v = 1 := hol_lower.dφ_surjective 1
    obtain ⟨w, hw⟩ : ∃ w, brkX.dφ (kX true zetaS) (bp true zeroS) w = 1 := hol_upper.dφ_surjective 1
    refine ⟨v, w, fun h => ?_, fun h => ?_, ?_⟩
    · rw [h, map_zero] at hv; exact zero_ne_one hv
    · rw [h, map_zero] at hw; exact zero_ne_one hw
    · ext p
      rw [mem_angleClass_iff (θ₀ := 0) (θ₁ := 0) hol_lower hol_upper one_pos one_pos (by rw [hv]; simp) (by rw [hw]; simp)]
      constructor
      · rintro ⟨-, ρ, hρ, h⟩
        exact ⟨ρ, hρ, h.trans (by simp)⟩
      · rintro ⟨ρ, hρ, h⟩
        exact ⟨⟨rfl, rfl⟩, ρ, hρ, h.trans (by simp)⟩
  angle_empty z z' h := by
    ext p; exact ⟨fun hp => h ((iface_brkB hb).2 hp.1), fun hp => absurd hp (notMem_empty _)⟩
  angle_match z z' v hv := by
    obtain ⟨⟨rfl, rfl⟩, ρ, hρ, h⟩ := hv
    have h' : brkX.dφ (kX false etaS) (bp false inftyS) v.1 * brkX.dφ (kX true zetaS) (bp true zeroS) v.2 = (ρ : ℂ) := h
    have hv1 : v.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h'
      exact hρ.ne (by exact_mod_cast h')
    obtain ⟨r, hr, θ, h1⟩ := hol_lower.exists_dir hv1
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨circ b (θ : S¹), dirLimit_lower hb hr h1, ?_⟩
    have h2 : brkX.dφ (kX true zetaS) (bp true zeroS) v.2 = ((ρ / r : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [h1] at h'
      refine mul_left_cancel₀ (mul_ne_zero hr0 (Complex.exp_ne_zero (-2 * Real.pi * θ * Complex.I))) (h'.trans ?_)
      rw [mul_mul_mul_comm, ← Complex.exp_add, show (-2 * Real.pi * θ * Complex.I + -2 * Real.pi * ((-θ : ℝ) : ℂ) * Complex.I : ℂ) = 0 by push_cast; ring, Complex.exp_zero, mul_one]
      push_cast; field_simp
    have h3 := dirLimit_upper hb hb2 (div_pos hρ hr) h2
    rwa [neg_neg] at h3
  stable x _ _ := area_brkB hb hb2 hirr x
  nontrivial i hi := by
    have hi' : i ≤ 1 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨bp false zeroS, rfl, not_trivial_brkB hb _⟩
    · exact ⟨bp true zeroS, rfl, not_trivial_brkB hb _⟩

theorem not_trivial_brkBn (hb : 1 ≤ b) (ε : ℝ) (x : brkZ.S) : ¬ (brkBn hb ε).IsTrivialCyl x := by
  rintro ⟨-, z, -, z', hz', -⟩
  rw [(punct_brkBn hb ε).2.1] at hz'
  exact hz'

/-- **The curves of the sequence are holomorphic buildings** with one floor. -/
theorem isPubBuilding_brkBn (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) {ε : ℝ} (hε : 0 < ε) : (brkBn hb ε).IsPubBuilding (ellCJ hb) where
  finite_neg := finite_empty
  finite_mark := finite_empty
  finite_pos := finite_singleton _
  neg_mark := disjoint_empty _
  neg_pos := empty_disjoint _
  mark_pos := empty_disjoint _
  free_nodal := by rw [nodalPts_brkZ]; exact disjoint_empty _
  floor_const := IsLocallyConstant.const 0
  floor_le _ := le_rfl
  floor_node _ _ _ := Or.inl rfl
  floor_neg _ _ := rfl
  floor_pos _ _ := rfl
  orbit_none x := by
    rw [(punct_brkBn hb ε).2.2.1]
    by_cases h : x = zp inftyS
    · have h1 : (brkBn hb ε).orbit x = some (orb2 hb) := if_pos h
      rw [h1]
      exact ⟨fun h2 => absurd h2 (by simp), fun h2 => absurd h h2⟩
    · exact ⟨fun _ => h, fun _ => if_neg h⟩
  orbit_iface z z' h := absurd h ((punct_brkBn hb ε).2.2.2 z z')
  smooth_a x hx := (brkBn_cylHol hb ε hx).smooth_a
  smooth_u x hx := (brkBn_cylHol hb ε hx).smooth_u
  hol x hx v := (brkBn_cylHol hb ε hx).holo v
  nodal x y h := by
    have h1 : x ∈ brkZ.nodalPts := ⟨_, h.1, Sym2.mem_mk_left _ _⟩
    rw [nodalPts_brkZ] at h1; exact absurd h1 (notMem_empty _)
  end_pos z hz P hP := by
    rw [(punct_brkBn hb ε).1] at hz
    obtain rfl : z = zp inftyS := hz
    have h1 : (brkBn hb ε).orbit (zp inftyS) = some (orb2 hb) := if_pos rfl
    obtain rfl := Option.some.inj (h1.symm.trans hP); exact pubEnd_seq hb hb2 hε
  end_neg z hz := by rw [(punct_brkBn hb ε).2.1] at hz; exact absurd hz (notMem_empty _)
  angle_iface z z' h := absurd h ((punct_brkBn hb ε).2.2.2 z z')
  angle_empty _ _ _ := rfl
  angle_match _ _ v hv := absurd hv (notMem_empty v)
  stable x _ _ := area_brkBn hb hb2 hirr hε x
  nontrivial i hi := ⟨zp zeroS, (Nat.le_zero.1 hi).symm, not_trivial_brkBn hb ε _⟩

/-! ## 5. The example -/

/-- **A sequence of holomorphic buildings with one floor which converges to a building with two floors**, for the non-degenerate ellipsoid with weights `1` and `√2`. -/
theorem exists_breaking : ∃ (b : ℝ) (hb : 1 ≤ b), (ellSH hb).IsNondegenerate ∧ (brkB hb).IsPubBuilding (ellCJ hb) ∧ (brkB hb).top = 1 ∧
    (∀ n, (brkBn hb (eps n)).IsPubBuilding (ellCJ hb) ∧ (brkBn hb (eps n)).top = 0) ∧ Nonempty (PubLim (Zn := fun _ => brkZ) (brkB hb) fun n => brkBn hb (eps n)) := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  exact ⟨√2, h1, isNondegenerate_ell h1 irrational_sqrt_two, isPubBuilding_brkB h1 h2 irrational_sqrt_two, rfl, fun n => ⟨isPubBuilding_brkBn h1 h2 irrational_sqrt_two (eps_pos n), rfl⟩, ⟨brkLim h1 h2⟩⟩

end Ellipsoid

end SFT
