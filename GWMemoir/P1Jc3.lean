import GWMemoir.P1Jc2
import GWMemoir.P1UnA8
import GWMemoir.P1NZeroReg
import GWMemoir.P1SmReg

/-!
# Composition of maps into `S²` with smooth maps, and the hypotheses of Stokes' theorem

For a noded surface `S` with arbitrary charts and `u : S → S²`:

* `p1jc_holChart`: a `j`-holomorphic chart in the sense of Definition 1.1 is smooth with smooth
  inverse.
* `p1jc_sobInvHloc`, `p1jc_isHlocNear_of`: the class `H^k_loc` at one scale and at all small scales.
* **`p1jc_isHlocNear_comp`**, **`p1jc_isClassNear_comp`**: the classes `H^k_loc` and `(k, δ)` are
  preserved by `u ↦ g ∘ u` for smooth `g : S² → S²`, `k ≥ 3`, `δ ≥ 0`.
* `P1jcReg X k δ u`: the regularity of the map of a stable map; **`P1jcReg.adm`**: such a map is
  continuous, `C¹` off the nodal points and of power decay there (`k ≥ 3`, `0 < δ ≤ 2π`).
-/

set_option maxSynthPendingDepth 3

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Reg

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Holomorphic charts are smooth -/

/-- A `j`-holomorphic chart in the sense of Definition 1.1 is a smooth holomorphic chart. -/
theorem p1jc_holChart {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) :
    P1soHolChart X φ := by
  -- near every point of the source, `φ = H ∘ ψ` with `ψ` smooth holomorphic, `H` biholomorphic
  have key : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y) := by
    intro y hy
    obtain ⟨ψ, hψ, hyψ, -⟩ := p1so_exists_holChart X y
    set e : OpenPartialHomeomorph ℂ ℂ := ψ.symm.trans φ with he
    have hes : e.source = ψ.target ∩ ψ.symm ⁻¹' φ.source := by
      rw [he, OpenPartialHomeomorph.trans_source]; rfl
    have hye : ψ y ∈ e.source := by
      rw [hes]; exact ⟨ψ.map_source hyψ, by rw [mem_preimage, ψ.left_inv hyψ]; exact hy⟩
    have hey : e (ψ y) = φ y := congrArg φ (ψ.left_inv hyψ)
    have hd : ∀ z ∈ e.source, DifferentiableAt ℂ e z := by
      intro z hz
      rw [hes] at hz
      have h1 := (hφ.2.2 _ hz.2).1.hasMFDerivAt
      have h2 := (hψ.mdiff_symm hz.1).hasMFDerivAt
      have h3 : HasFDerivAt (fun w => φ (ψ.symm w))
          ((X.areaMD φ (ψ.symm z)).comp (P1soHolChart.Dsymm ψ z)) z :=
        (HasMFDerivAt.comp z h1 h2).hasFDerivAt
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
      change fderiv ℝ (fun w => φ (ψ.symm w)) z Complex.I = Complex.I • fderiv ℝ (fun w => φ (ψ.symm w)) z 1
      rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have h4 := hψ.Dsymm_I hz.1 1
      rw [mul_one] at h4
      rw [h4, smul_eq_mul]
      exact (hφ.2.2 _ hz.2).2 _
    have han : AnalyticAt ℂ e (ψ y) :=
      DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableWithinAt)
        (e.open_source.mem_nhds hye)
    have hne : deriv e (ψ y) ≠ 0 :=
      areaQ_deriv_ne_zero han (e.open_source.mem_nhds hye) e.injOn
    have hs1 : ContDiffAt ℝ ∞ e (ψ y) := (han.contDiffAt (n := ∞)).restrict_scalars ℝ
    have hs2 : ContDiffAt ℝ ∞ e.symm (φ y) := by
      have hsy : e.symm (φ y) = ψ y := by rw [← hey]; exact e.left_inv hye
      refine ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) ?_
      refine e.contDiffAt_symm_deriv (f₀' := deriv e (ψ y)) hne
        (by rw [← hey]; exact e.map_source hye) ?_ ?_
      · rw [hsy]; exact (hd _ hye).hasDerivAt
      · rw [hsy]; exact han.contDiffAt
    constructor
    · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (e ∘ ψ) y :=
        hs1.contMDiffAt.comp y (hψ.smooth y hyψ)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hyψ] with w hw
      exact (congrArg φ (ψ.left_inv hw)).symm
    · have hsy : e.symm (φ y) = ψ y := by rw [← hey]; exact e.left_inv hye
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (ψ.symm ∘ e.symm) (φ y) :=
        ContMDiffAt.comp (φ y) (by rw [hsy]; exact hψ.smooth_symm _ (ψ.map_source hyψ))
          hs2.contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have ht : ContinuousAt φ.symm (φ y) := φ.continuousAt_symm (φ.map_source hy)
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hy), ht.preimage_mem_nhds
        (ψ.open_source.mem_nhds (by rw [φ.left_inv hy]; exact hyψ))] with w hw hw2
      change φ.symm w = ψ.symm (ψ (φ.symm w))
      exact (ψ.left_inv hw2).symm
  refine ⟨fun y hy => (key y hy).1, fun z hz => ?_, fun y hy v => (hφ.2.2 y hy).2 v⟩
  have := (key _ (φ.map_target hz)).2
  rwa [φ.right_inv hz] at this

/-! ## 2. The local class `H^k` on surfaces with arbitrary charts -/

/-- The dilation by `1/2` of the disc `K`. -/
def p1jcTh (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 2, 1 / 2 + (p.2 - 1 / 2) / 2)

lemma p1jc_pl_Th {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (L : (ℝ × ℝ) ≃L[ℝ] V')
    (z : V') (ε : ℝ) (p : ℝ × ℝ) : sobInv_pl L z ε (p1jcTh p) = sobInv_pl L z (ε / 2) p := by
  have e : ((p1jcTh p).1, (p1jcTh p).2 - 1 / 2) = (2 : ℝ)⁻¹ • (p.1, p.2 - 1 / 2) := by
    ext <;> simp [p1jcTh, div_eq_inv_mul]
  simp only [sobInv_pl, e, map_smul, smul_smul]
  congr 2

/-- **`IsHlocNear` gives `SobInvHloc`** for continuous maps into `S²`, on a surface with arbitrary
charts. -/
theorem p1jc_sobInvHloc {k : ℕ} {u : X.S → S2} (hu : Continuous u) {x : X.S}
    (h : X.IsHlocNear (E := E2) k u x) :
    SobInvHloc k (fun y => extChartAt 𝓘(ℝ, E2) (u x) (u y)) x := by
  obtain ⟨ε, hε, hmaps, hH⟩ := h
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set ψ := extChartAt 𝓘(ℝ, E2) (u x) with hψ
  set f : E2 → E2 := fun v => ψ (u (κ.symm v)) with hf
  have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hfx : ContinuousAt f (κ x) := by
    refine ContinuousAt.comp (g := ψ) ?_ (hu.continuousAt.comp (continuousAt_extChartAt_symm x))
    rw [hκx]; exact continuousAt_extChartAt (u x)
  have hplc : Continuous (X.place x ε) := (sobInv_contDiff_pl sobInv_LE2 (κ x) ε).continuous
  have hVc : ContinuousOn (fun p => f (X.place x ε p)) areaHDisc := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 16 := hp
    obtain ⟨h1, h2⟩ := hmaps p (by linarith)
    exact (ContinuousAt.comp (g := ψ) (f := fun p => u (κ.symm (X.place x ε p)))
      (continuousAt_extChartAt' h2) (hu.continuousAt.comp
        (ContinuousAt.comp (g := κ.symm) (f := X.place x ε)
          (continuousAt_extChartAt_symm'' h1) hplc.continuousAt))).continuousWithinAt
  have hgood : ∀ ℓ : E2 →L[ℝ] ℝ, SobInvGood k (sobInv_cut sobInv_LE2 f ℓ (κ x) (ε / 2)) := by
    intro ℓ
    obtain ⟨G, hG, hGe⟩ := p1so_good_of_memH (hH ℓ)
      ((sobInv_contDiff_χ.continuous.continuousOn).mul (ℓ.continuous.comp_continuousOn hVc))
    have hTh : ContDiff ℝ ∞ p1jcTh := by unfold p1jcTh; fun_prop
    have hinv : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1, 1 / 2 + 2 * (p.2 - 1 / 2)) := by fun_prop
    have hl : ∀ p : ℝ × ℝ, (fun p : ℝ × ℝ => (2 * p.1, 1 / 2 + 2 * (p.2 - 1 / 2))) (p1jcTh p) = p :=
      fun p => by ext <;> simp [p1jcTh] <;> ring
    have hsq : ∀ p ∈ sobInv_K, (p1jcTh p).1 ^ 2 + ((p1jcTh p).2 - 1 / 2) ^ 2 < 1 / 16 := by
      intro p hp
      have h1 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
      simp only [p1jcTh]
      nlinarith
    have hop := sobInv_good_op hG (a := fun _ => (1 : ℝ)) isOpen_univ (subset_univ _)
      hTh.contDiffOn contDiffOn_const (fun p _ p' _ h => by rw [← hl p, ← hl p', h])
      (fun p _ => sobInv_injective_fderiv (hTh.differentiable (by simp) p)
        (hinv.differentiable (by simp) _) (Eventually.of_forall hl))
      fun p hp => sobInv_K_sub (show _ ≤ (1 / 8 : ℝ) by linarith [hsq p hp])
    refine hop.congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ sobInv_K
    · have h1 : p1jcTh p ∈ areaHDisc := hsq p hp
      dsimp only
      rw [hGe h1]
      change sobInv_χ p * 1 * (sobInv_χ (p1jcTh p) * ℓ (f (sobInv_pl sobInv_LE2 (κ x) ε (p1jcTh p)))) = _
      rw [sobInv_χ_eq_one (hsq p hp).le, p1jc_pl_Th, sobInv_cut]
      ring
    · dsimp only
      rw [sobInv_cut, sobInv_χ_eq_zero hp]; ring
  refine sobInv_comp_of_good (L₁ := sobInv_LE2) (ψ := id) (φ := id) (h := fun _ => (1 : ℝ))
    hfx (half_pos hε) hgood rfl (Eventually.of_forall fun y =>
      ⟨contDiffAt_id, contDiffAt_const, rfl, differentiableAt_id⟩) |>.congr ?_
  exact Eventually.of_forall fun y => one_smul ℝ (f y)

/-- **`SobInvHloc` of the chart reading gives `IsHlocNear`**, on a surface with arbitrary charts. -/
theorem p1jc_isHlocNear_of {k : ℕ} {u : X.S → S2} {x : X.S} (hu : ContinuousAt u x)
    (h : SobInvHloc k (fun y => extChartAt 𝓘(ℝ, E2) (u x) (u y)) x) :
    X.IsHlocNear (E := E2) k u x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκdef
  set ψ := extChartAt 𝓘(ℝ, E2) (u x) with hψ
  have hκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hcs : ContinuousAt κ.symm (κ x) := continuousAt_extChartAt_symm x
  have hsrc : ∀ᶠ y in 𝓝 (κ x), y ∈ κ.target ∧ u (κ.symm y) ∈ ψ.source := by
    have hcc : ContinuousAt (u ∘ κ.symm) (κ x) := by
      refine ContinuousAt.comp ?_ hcs
      rw [hκ]; exact hu
    refine Filter.Eventually.and (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x)
      (hcc.preimage_mem_nhds ((isOpen_extChartAt_source (u x)).mem_nhds ?_))
    simp only [Function.comp, hκ]
    exact mem_extChartAt_source _
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r₀ := nhdsWithin_le_nhds (gt_mem_nhds hr₀)
  obtain ⟨ε, ⟨hgood, hε, hεr⟩⟩ :=
    (h.2.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and hev)).exists
  have hε : 0 < ε := hε
  refine ⟨ε, hε, fun p hp => hball ?_, fun ℓ => ?_⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (nodeQ_norm_place_le X x ε hε.le p) ?_
    have := nodeQ_abs_add_lt (p := p) (by linarith)
    have hεr' : ε < r₀ := hεr
    nlinarith
  · have := (hgood ℓ).memH
    convert this using 1
    funext p
    rfl

/-- `g` read in the charts at `q` and `g(q)`, and where it is defined. -/
lemma p1jc_read_smooth {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (q : S2) :
    ∃ U : Set E2, IsOpen U ∧ extChartAt 𝓘(ℝ, E2) q q ∈ U ∧
      (∀ v ∈ U, g ((extChartAt 𝓘(ℝ, E2) q).symm v) ∈ (extChartAt 𝓘(ℝ, E2) (g q)).source) ∧
      ∀ v ∈ U, ContDiffAt ℝ ∞ (fun v => extChartAt 𝓘(ℝ, E2) (g q)
        (g ((extChartAt 𝓘(ℝ, E2) q).symm v))) v := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) q).symm := fun v =>
    (contMDiffOn_extChartAt_symm q).contMDiffAt (by rw [S2_target]; exact univ_mem)
  have hgs := hg.comp hs
  refine ⟨(fun v => g ((extChartAt 𝓘(ℝ, E2) q).symm v)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (g q)).source,
    (isOpen_extChartAt_source _).preimage hgs.continuous, ?_, fun v hv => hv, fun v hv => ?_⟩
  · rw [mem_preimage, extChartAt_to_inv]; exact mem_extChartAt_source _
  · exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp v
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hv)) (hgs v))

/-- **Local `H^k` is preserved by smooth maps `S² → S²`**, `k ≥ 3`. -/
theorem p1jc_isHlocNear_comp {k : ℕ} (hk : 3 ≤ k) {g : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {u : X.S → S2} (hu : Continuous u) {x : X.S}
    (h : X.IsHlocNear (E := E2) k u x) : X.IsHlocNear (E := E2) k (fun y => g (u y)) x := by
  refine p1jc_isHlocNear_of (hg.continuous.comp hu).continuousAt ?_
  obtain ⟨U, hU, hUx, -, hT⟩ := p1jc_read_smooth hg (u x)
  have hs := p1jc_sobInvHloc hu h
  have hκ : (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x) = x := extChartAt_to_inv x
  have h1 := nodeQH_sobInvAt_comp hk hs hU (by simpa only [Function.comp, hκ] using hUx) hT
  refine h1.congr ?_
  have hc : ContinuousAt (fun v => u ((extChartAt 𝓘(ℝ, E2) x).symm v)) (extChartAt 𝓘(ℝ, E2) x x) :=
    hu.continuousAt.comp (continuousAt_extChartAt_symm x)
  filter_upwards [hc.preimage_mem_nhds (by rw [hκ]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u x))]
    with v hv
  simp only [Function.comp]
  rw [(extChartAt 𝓘(ℝ, E2) (u x)).left_inv hv]

/-! ## 3. The class at a nodal point -/

/-- The polar reading of `u` in the chart of `S²` at `u(x)`: the data for composition. -/
lemma p1jc_polar_data {k : ℕ} {δ : ℝ} {u : X.S → S2} (hu : Continuous u) {x : X.S}
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {s₀ : ℝ}
    (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target ∧
      u (X.polar φ p) ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source)
    (hH : ∀ ℓ : E2 →L[ℝ] ℝ, MemH k δ fun p => Real.smoothTransition (p.1 - s₀) *
      ℓ (extChartAt 𝓘(ℝ, E2) (u x) (u (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) (u x) (u x))) :
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧ (∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S) ∧
      S ⊆ φ.target ∧ (∀ z ∈ S, u (φ.symm z) ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source) ∧
      ContinuousOn (fun z => extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm z))) S ∧ φ.symm 0 = x ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH k δ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₀) *
        ℓ (extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm (expPolar p))) -
          extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm 0))) := by
  have h0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hc : ContinuousOn (fun z => u (φ.symm z)) φ.target := hu.comp_continuousOn φ.continuousOn_symm
  refine ⟨φ.target ∩ (fun z => u (φ.symm z)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (u x)).source,
    hc.isOpen_inter_preimage φ.open_target (isOpen_extChartAt_source _), ⟨h0t, ?_⟩,
    fun p hp => hs p hp, inter_subset_left, fun z hz => hz.2, ?_, h0, fun ℓ => ?_⟩
  · rw [mem_preimage, h0]; exact mem_extChartAt_source _
  · exact (continuousOn_extChartAt (u x)).comp (hc.mono inter_subset_left) fun z hz => hz.2
  · rw [h0]; exact hH ℓ

/-- **The class `(k, δ)` at a nodal point is preserved by smooth maps `S² → S²`**, `k ≥ 3`,
`δ ≥ 0`. -/
theorem p1jc_isClassNear_comp {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {g : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {u : X.S → S2} (hu : Continuous u) {x : X.S}
    (h : X.IsClassNear (E := E2) k δ u x) : X.IsClassNear (E := E2) k δ (fun y => g (u y)) x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  obtain ⟨S, hSo, h0S, hsS, hSt, hSs, hW, h0, hH'⟩ := p1jc_polar_data hu hφ hs hH
  obtain ⟨U, hU, hUx, hUs, hT⟩ := p1jc_read_smooth hg (u x)
  obtain ⟨s₁, hs₁, h1, h2⟩ := p1nz_memH_comp_polar hk hδ hSo h0S hsS hW hH' hU
    (by simpa only [h0] using hUx) hT
  have e : ∀ z ∈ S, (extChartAt 𝓘(ℝ, E2) (u x)).symm (extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm z))) =
      u (φ.symm z) := fun z hz => (extChartAt 𝓘(ℝ, E2) (u x)).left_inv (hSs z hz)
  refine ⟨φ, hφ, s₁, fun p hp => ⟨hSt (hsS p (hs₁.trans hp)), ?_⟩, fun ℓ => ?_⟩
  · have := hUs _ (h1 p hp)
    rwa [e _ (hsS p (hs₁.trans hp))] at this
  · refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p.1 ≤ s₁
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · rw [e _ (hsS p (hs₁.trans (not_le.1 hp).le)), e _ h0S, h0]; rfl

/-! ## 4. The maps of stable maps are admissible -/

/-- **The regularity of a stable map**: continuous, of class `(k, δ)` at the nodal points and of
class `H^k_loc` elsewhere. -/
structure P1jcReg (X : NodalSurface m) (k : ℕ) (δ : ℝ) (u : X.S → S2) : Prop where
  continuous : Continuous u
  nodal : ∀ p ∈ X.nodes, ∀ x ∈ p, X.IsClassNear (E := E2) k δ u x
  regular : ∀ x, (∀ p ∈ X.nodes, x ∉ p) → X.IsHlocNear (E := E2) k u x

lemma P1jcReg.comp {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {u : X.S → S2} (hu : P1jcReg X k δ u)
    {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) : P1jcReg X k δ fun y => g (u y) :=
  ⟨hg.continuous.comp hu.continuous,
    fun p hp x hx => p1jc_isClassNear_comp hk hδ hg hu.continuous (hu.nodal p hp x hx),
    fun x hx => p1jc_isHlocNear_comp hk hg hu.continuous (hu.regular x hx)⟩

/-- **Such a map satisfies the hypotheses of Stokes' theorem with punctures**, `k ≥ 3`,
`0 < δ ≤ 2π`. -/
theorem P1jcReg.adm {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    {u : X.S → S2} (hu : P1jcReg X k δ u) : P1jcAdm X u := by
  have hco : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere (n := 2)
  have hC1 : ∀ x ∉ X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (fun z => (u z : E3)) x :=
    fun x hx => ((hco (u x)).of_le (by simp)).comp x
      (p1so_contMDiffAt_of_isHlocNear X hk hu.continuous
        (hu.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩))
  have hcu : Continuous fun z => (u z : E3) := continuous_subtype_val.comp hu.continuous
  refine ⟨X.finite_nodalPts.toFinset, hcu,
    fun x hx => hC1 x fun h => hx (X.finite_nodalPts.mem_toFinset.2 h), fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := X.finite_nodalPts.mem_toFinset.1 hx
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := hu.nodal p hp x hxp
  obtain ⟨S, hSo, h0S, hsS, hSt, hSs, hW, h0, hH'⟩ := p1jc_polar_data hu.continuous hφ hs hH
  have hφs := p1jc_holChart hφ
  -- the reading in `ℝ³`
  have hT : ∀ v : E2, ContDiffAt ℝ ∞ (fun v => (((extChartAt 𝓘(ℝ, E2) (u x)).symm v : S2) : E3)) v :=
    fun v => contMDiffAt_iff_contDiffAt.1 ((hco _).comp v
      ((contMDiffOn_extChartAt_symm (u x)).contMDiffAt (by rw [S2_target]; exact univ_mem)))
  obtain ⟨s₁, hs₁, -, h2⟩ := p1nz_memH_comp_polar hk hδ.le hSo h0S hsS hW hH' isOpen_univ
    (mem_univ _) (fun v _ => hT v)
  have e : ∀ z ∈ S, (extChartAt 𝓘(ℝ, E2) (u x)).symm (extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm z))) =
      u (φ.symm z) := fun z hz => (extChartAt 𝓘(ℝ, E2) (u x)).left_inv (hSs z hz)
  set f : ℂ → E3 := fun z => (u (φ.symm z) : E3) with hf
  have hfH : ∀ ℓ : E3 →L[ℝ] ℝ, MemH 3 δ (areaPPolar f s₁ ℓ) := fun ℓ a b hab => by
    refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_) a b (hab.trans hk)
    dsimp only [areaPPolar, hf]
    by_cases hp : p.1 ≤ s₁
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · rw [e _ (hsS p (hs₁.trans (not_le.1 hp).le)), e _ h0S]
  -- a punctured disc without nodal points
  have hNc : IsClosed (X.nodalPts \ {x}) := (X.finite_nodalPts.subset sdiff_subset).isClosed
  have h0t : (0 : ℂ) ∈ φ.target := hSt h0S
  have hOo : IsOpen (S ∩ φ.symm ⁻¹' (X.nodalPts \ {x})ᶜ) :=
    (φ.continuousOn_symm.mono hSt).isOpen_inter_preimage hSo hNc.isOpen_compl
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.isOpen_iff.1 hOo 0 ⟨h0S, by rw [mem_preimage, h0]; simp⟩
  have hfC : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w := fun w hw0 hwr => by
    have hw := hrS (by rwa [mem_ball_zero_iff] : w ∈ Metric.ball 0 r₁)
    have hn : φ.symm w ∉ X.nodalPts := fun hh => hw.2 ⟨hh, fun h => hw0 (by
      have h1 : φ.symm w = φ.symm 0 := by rw [h0]; exact h
      rw [← φ.right_inv (hSt hw.1), h1, φ.right_inv h0t])⟩
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun z => (u z : E3)) w (hC1 _ hn)
      ((hφs.smooth_symm w (hSt hw.1)).of_le (by simp)))
  have hdec : AreaPDecayAt f 0 := areaQ_decayAt_of_polar_local hSo
    (hcu.comp_continuousOn (φ.continuousOn_symm.mono hSt)) h0S (fun p hp => hsS p (hs₁.trans hp))
    hr₁ (hrS.trans inter_subset_left) hfC hδ hδ' hfH
  -- the change to the chart of the surface
  have hκ : (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x) = x := extChartAt_to_inv x
  have hsy : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) x).symm
      (extChartAt 𝓘(ℝ, E2) x x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hτ : ContDiffAt ℝ 1 (fun v => φ ((extChartAt 𝓘(ℝ, E2) x).symm v)) (extChartAt 𝓘(ℝ, E2) x x) :=
    contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (g := φ) _
      (by rw [hκ]; exact hφs.smooth x hφ.1) hsy).of_le (by simp))
  have hσ : ContDiffAt ℝ 1 (fun z => extChartAt 𝓘(ℝ, E2) x (φ.symm z)) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) x) _
      (by rw [h0]; exact contMDiffAt_extChartAt) (hφs.smooth_symm 0 h0t)).of_le (by simp))
  have hnear : ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E2) x x), (extChartAt 𝓘(ℝ, E2) x).symm v ∈ φ.source :=
    hsy.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hκ]; exact hφ.1))
  refine (hdec.comp hτ hσ (by rw [hκ]; exact hφ.2.1) ?_).congr ?_
  · filter_upwards [hnear, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with v hv hv2
    rw [φ.left_inv hv, (extChartAt 𝓘(ℝ, E2) x).right_inv hv2]
  · filter_upwards [hnear] with v hv
    simp only [Function.comp, hf]
    rw [φ.left_inv hv]; rfl

end Reg

end GWMemoir
