import GWMemoir.GwIsoGlueMap
import GWMemoir.AreaHReg

/-!
# The glued maps on the torus `S_a` are stable maps of class `(3, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and §3.1 (p. 66), for the glued maps `⊕_a η` of `GWMemoir.GwIsoGlueMap` at the
self-node of `sphereNode`, `0 < |a| < 1/2`.

**Charts which are balls.**  The charts of the torus `S_a` are local inverses of
`π : ℂ → T_a` on balls of radius `1/4`, not onto `ℝ²`.  The comparison lemmas of
`GWMemoir.SobInvManifold` and `GWMemoir.AreaHReg` are stated for surfaces whose charts are onto
`ℝ²`; the two directions used here are proved for every surface:

* **`gwIsoG_isHlocNear`**: the chart-independent local class `SobInvHloc k` gives the library's
  `IsHlocNear k` on every noded surface (a small scale keeps the placed disc in the chart);
* **`gwIsoG_contMDiffAt`**: for a continuous map, `SobInvHloc 3` gives `C¹`.

**The glued maps.**  `GwIsoGSec η`: `η : S² → E` is continuous and locally `H³` off `±e₂` (the
sections of `H^{3,δ₀}_c` along `u ≡ 0`, `gwIsoU_hloc`).

* `gwIsoG_sobInvAt_exp`: the class `SobInvAt` is kept under `ζ ↦ e^{cζ + d}`, `c ≠ 0`;
* `gwIsoG_chi`, `gwIsoG_sig`: `η ∘ χ⁻¹` and `η ∘ σ⁻¹` are locally `H³` off `0`;
* **`gwIsoG_sobInvAt_Gl`**, **`gwIsoG_sobInvAt_lift`**: the reading of `⊕_a η` on `ℂ` is locally
  `H³` everywhere;
* **`gwIsoG_sobInvHloc`**: `⊕_a η` is locally `H³` at every point of `S_a`, in its own charts;
  it is continuous (`gwIsoG_continuous`) and `C¹` (`gwIsoG_contMDiff`);
* **`gwIsoG_stableMap`**: `⊕_a η` is a stable map `S_a → (E, ω)` of class `(3, δ₀)` for every
  symplectic form `ω` and every `δ₀`; `S_a` has no nodal pairs, its area vanishes
  (`gwIsoG_area`), and its component is stable (`gwIsoT_surf_not_unstable`);
* `gwIsoG_witness`: the constant maps satisfy the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Local `H^k` on a surface with any charts -/

section AnyChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`SobInvHloc k` gives `IsHlocNear k`** on every noded surface: at a small scale the placed
disc lies in the target of the chart. -/
theorem gwIsoG_isHlocNear {m : ℕ} (X : NodalSurface m) {k : ℕ} {u : X.S → E} {x : X.S}
    (h : SobInvHloc k u x) : X.IsHlocNear (E := E) k u x := by
  set e := extChartAt 𝓘(ℝ, E2) x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x).mem_nhds (mem_extChartAt_target x))
  set N := ‖(sobInv_LE2 : (ℝ × ℝ) →L[ℝ] E2)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hc : 0 < r / (N + 1) := by positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / (N + 1) := nhdsWithin_le_nhds (gt_mem_nhds hc)
  obtain ⟨ε, ⟨hgood, hεc⟩, hε0⟩ := ((h.2.and hev).and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε := hε0
  refine ⟨ε, hε0', fun p hp => ⟨?_, by rw [extChartAt_model_space_eq_id]; trivial⟩,
    fun ℓ => ?_⟩
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm, sobInv_place_eq]
    have hpK : p ∈ sobInv_K := le_of_lt hp
    calc ‖sobInv_pl sobInv_LE2 (e x) ε p - e x‖ ≤ ε * N := sobInv_norm_pl_sub _ _ hpK hε0'.le
      _ ≤ ε * (N + 1) := by gcongr; linarith
      _ < r / (N + 1) * (N + 1) := by gcongr
      _ = r := div_mul_cancel₀ _ (by positivity)
  · have := (hgood ℓ).memH
    convert this using 1
    funext p
    simp only [sobInv_cut, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      Function.comp_apply]
    rfl

/-- **`SobInvHloc 3` gives `C¹`** for a continuous map on a smooth surface with any charts. -/
theorem gwIsoG_contMDiffAt {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {u : M → E} (hu : Continuous u) {x : M} (h : SobInvHloc 3 u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x := by
  have hg := areaH_contDiffAt_of_sobInvAt sobInv_LE2 le_rfl
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) x).mem_nhds (mem_extChartAt_target x))
    (hu.comp_continuousOn (continuousOn_extChartAt_symm x)) h
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1
      ((u ∘ (extChartAt 𝓘(ℝ, E2) x).symm) ∘ extChartAt 𝓘(ℝ, E2) x) x :=
    hg.contMDiffAt.comp x contMDiffAt_extChartAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E2) x).left_inv hy]

end AnyChart

/-! ## 2. Exponential coordinates -/

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`SobInvAt` is kept under `ζ ↦ e^{cζ + d}`**, `c ≠ 0`, a local diffeomorphism with the local
inverse `w ↦ ζ₀ + log(w / e^{cζ₀ + d})/c`. -/
lemma gwIsoG_sobInvAt_exp {k : ℕ} {f : ℂ → E} {c d ζ₀ : ℂ} (hc : c ≠ 0)
    (hf : SobInvAt sobInv_Lℂ k f (Complex.exp (c * ζ₀ + d))) :
    SobInvAt sobInv_Lℂ k (fun ζ => f (Complex.exp (c * ζ + d))) ζ₀ := by
  set z₀ := Complex.exp (c * ζ₀ + d)
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hρ : 0 < Real.pi / 2 / ‖c‖ := by positivity
  refine hf.comp (ψ := fun ζ => Complex.exp (c * ζ + d))
    (φ := fun w => ζ₀ + Complex.log (w / z₀) / c) rfl ?_
  filter_upwards [Metric.ball_mem_nhds ζ₀ hρ] with ζ hζ
  have hq : Complex.exp (c * ζ + d) / z₀ = Complex.exp (c * (ζ - ζ₀)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have him : |(c * (ζ - ζ₀)).im| < Real.pi / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    calc |(c * (ζ - ζ₀)).im| ≤ ‖c * (ζ - ζ₀)‖ := Complex.abs_im_le_norm _
      _ = ‖c‖ * ‖ζ - ζ₀‖ := norm_mul _ _
      _ < ‖c‖ * (Real.pi / 2 / ‖c‖) := by gcongr
      _ = Real.pi / 2 := by field_simp
  rw [abs_lt] at him
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have : ContDiff ℂ ∞ (fun ζ : ℂ => Complex.exp (c * ζ + d)) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    exact (this.restrict_scalars ℝ).contDiffAt
  · rw [hq, Complex.log_exp (by linarith) (by linarith)]
    field_simp
    ring
  · have hslit : Complex.exp (c * ζ + d) / z₀ ∈ Complex.slitPlane := by
      rw [hq, Complex.mem_slitPlane_iff]
      left
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hid : DifferentiableAt ℂ (fun w : ℂ => w / z₀) (Complex.exp (c * ζ + d)) :=
      differentiableAt_id.div_const z₀
    have h1 : DifferentiableAt ℂ (fun w : ℂ => ζ₀ + Complex.log (w / z₀) / c)
        (Complex.exp (c * ζ + d)) :=
      ((hid.clog hslit).div_const c).const_add ζ₀
    exact h1.restrictScalars ℝ

end Exp

/-! ## 3. The glued map is locally `H³` -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The hypotheses on `η`**: continuous, and locally `H³` at every point of `S²` other than
the nodal points `±e₂` (as for the sections of `H^{3,δ₀}_c` along `u ≡ 0`, `gwIsoU_hloc`). -/
def GwIsoGSec (η : S2 → E) : Prop :=
  Continuous η ∧ ∀ x, (∀ p ∈ sphereNode.nodes, x ∉ p) → sphereNode.IsHlocNear (E := E) 3 η x

variable {η : S2 → E}

lemma gwIsoG_hloc (hη : GwIsoGSec η) {y : S2} (h2 : y ≠ pt 2) (hn : y ≠ -pt 2) :
    SobInvHloc 3 η y := by
  refine sobInvHloc_of_isHlocNear sphereNode S2_target hη.1 (hη.2 y fun p hp hyp => ?_)
  rw [show p = s(pt 2, -pt 2) from hp] at hyp
  rcases Sym2.mem_iff.1 hyp with h | h
  · exact h2 h
  · exact hn h

/-- `η ∘ χ⁻¹` is locally `H³` off `0`. -/
lemma gwIsoG_chi (hη : GwIsoGSec η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ 3 (fun w => η (nodeU_chart.symm w)) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) η).1
    (gwIsoG_hloc hη (sobInv_chi_symm_ne_pt2 hw) (nodeSa_chi_symm_ne w))
  rwa [nodeSa_chi_chi_symm] at this

/-- `η ∘ σ⁻¹` is locally `H³` off `0`. -/
lemma gwIsoG_sig (hη : GwIsoGSec η) {w : ℂ} (hw : w ≠ 0) :
    SobInvAt sobInv_Lℂ 3 (fun w => η (sig.symm w)) w := by
  have hne2 : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sobInv_sig_symm_mem w)
  have hneg : sig.symm w ≠ -pt 2 := by
    intro h
    apply hw
    rw [← sobInv_sig_sig_symm w, h, nodeSa_sig_neg_pt2]
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem w) η).1
    (gwIsoG_hloc hη hne2 hneg)
  rwa [sobInv_sig_sig_symm] at this

variable {β : ℝ → ℝ} {a : ℂ}

/-- **The reading `gwIsoG_Gl` of the glued map on `ℂ` is locally `H³` everywhere.** -/
theorem gwIsoG_sobInvAt_Gl (hβ : IsCutoff β) (hη : GwIsoGSec η) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ 3 (gwIsoG_Gl β a η) ζ₀ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hr : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re - 1 - glLength a / 2 :=
    (Complex.reCLM.contDiff.sub contDiff_const).sub contDiff_const
  have hb : ContDiff ℝ ∞ fun ζ : ℂ => β (ζ.re - 1 - glLength a / 2) := hβ.smooth.comp hr
  have h1 : SobInvAt sobInv_Lℂ 3
      (fun ζ => η (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ)))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => η (nodeU_chart.symm w)) (c := -2 * Real.pi)
      (d := 0) (ζ₀ := ζ₀) (mul_ne_zero (by norm_num) hpi)
      (gwIsoG_chi hη (Complex.exp_ne_zero _))
    simpa using this
  have h2 : SobInvAt sobInv_Lℂ 3
      (fun ζ => η (sig.symm (Complex.exp (-2 * Real.pi * (gwIsoG_lam a - ζ))))) ζ₀ := by
    have := gwIsoG_sobInvAt_exp (f := fun w => η (sig.symm w)) (c := 2 * Real.pi)
      (d := -2 * Real.pi * gwIsoG_lam a) (ζ₀ := ζ₀) (mul_ne_zero two_ne_zero hpi)
      (gwIsoG_sig hη (Complex.exp_ne_zero _))
    refine this.congr (Eventually.of_forall fun ζ => ?_)
    simp only
    congr 3
    ring
  have h := (h1.smul (h := fun ζ => β (ζ.re - 1 - glLength a / 2))
    (Eventually.of_forall fun _ => hb.contDiffAt)).add
    (h2.smul (h := fun ζ => 1 - β (ζ.re - 1 - glLength a / 2))
      (Eventually.of_forall fun _ => (contDiff_const.sub hb).contDiffAt))
  exact h

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The lift of `⊕_a η` to `ℂ` is locally `H³` everywhere.** -/
theorem gwIsoG_sobInvAt_lift (hβ : IsCutoff β) (hη : GwIsoGSec η) (ζ₀ : ℂ) :
    SobInvAt sobInv_Lℂ 3 (gwIsoG_lift β ha0 ha η) ζ₀ := by
  obtain ⟨n, hn⟩ := gwIsoG_lift_eventually (η := η) hβ ha0 ha ζ₀
  have h := (gwIsoG_sobInvAt_Gl (a := a) hβ hη (ζ₀ - n * gwIsoG_lam a)).comp
    (L₁ := sobInv_Lℂ) (ψ := fun ζ => ζ - n * gwIsoG_lam a)
    (φ := fun ζ => ζ + n * gwIsoG_lam a) rfl (Eventually.of_forall fun ζ =>
      ⟨(contDiff_id.sub contDiff_const).contDiffAt, by simp, differentiableAt_id.add_const _⟩)
  exact h.congr hn.symm

/-- The inverse of the chart of `S_a` at `x` is `Φ_a⁻¹ ∘ π ∘ E⁻¹`. -/
lemma gwIsoG_extChart_symm (x : (gwIsoT_surf ha0 ha).S) (w : E2) :
    (extChartAt 𝓘(ℝ, E2) x).symm w =
      (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) (gwIsoT_E.symm w)) := rfl

/-- **`⊕_a η` is locally `H³` at every point of `S_a`**, read in the charts of `S_a`. -/
theorem gwIsoG_sobInvHloc (hβ : IsCutoff β) (hη : GwIsoGSec η) (x : (gwIsoT_surf ha0 ha).S) :
    SobInvHloc 3 (fun x : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η x) x := by
  have hc := (gwIsoG_sobInvAt_lift ha0 ha hβ hη
    (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))).comp (L₁ := sobInv_LE2)
    (ψ := fun w => gwIsoT_E.symm w) (φ := fun ζ => gwIsoT_E ζ) rfl
    (Eventually.of_forall fun w =>
      ⟨gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
        (gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiableAt⟩)
  exact hc

/-- **`⊕_a η` is continuous on `S_a`.** -/
theorem gwIsoG_continuous (hβ : IsCutoff β) (hη : GwIsoGSec η) :
    Continuous (fun x : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η x) :=
  continuous_iff_continuousAt.2 fun x => (gwIsoG_sobInvHloc ha0 ha hβ hη x).continuousAt

/-- **`⊕_a η` is `C¹` on `S_a`.** -/
theorem gwIsoG_contMDiff (hβ : IsCutoff β) (hη : GwIsoGSec η) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun x : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η x) :=
  fun x => gwIsoG_contMDiffAt (gwIsoG_continuous ha0 ha hβ hη) (gwIsoG_sobInvHloc ha0 ha hβ hη x)

/-- **`⊕_a η` is locally `H³` in the sense of Definition 1.4** at every point of `S_a`. -/
theorem gwIsoG_isHlocNear_u (hβ : IsCutoff β) (hη : GwIsoGSec η) (x : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_surf ha0 ha).IsHlocNear (E := E) 3 (gwIsoG_u β a η) x :=
  gwIsoG_isHlocNear _ (gwIsoG_sobInvHloc ha0 ha hβ hη x)

/-- **The area of `⊕_a η` vanishes**, for every symplectic form on `E`. -/
theorem gwIsoG_area (om : SymplecticForm E E) (hβ : IsCutoff β) (hη : GwIsoGSec η)
    (x : (gwIsoT_surf ha0 ha).S) : (gwIsoT_surf ha0 ha).area om (gwIsoG_u β a η) x = 0 :=
  (gwIsoT_surf ha0 ha).area_eq_zero_of_C1 om (gwIsoG_contMDiff ha0 ha hβ hη) x

/-- **The glued map `⊕_a η` as a stable map of class `(3, δ₀)` on the torus `S_a`**
(Definitions 1.1, 1.4): `S_a` has the marked point `e₀` and no nodal pairs, `⊕_a η` is
continuous and locally `H³` at every point, its area vanishes, and the component of `S_a` is
stable.  Here `ω` is any symplectic form on `E` and `δ₀` is any weight. -/
def gwIsoG_stableMap (om : SymplecticForm E E) (d : ℝ) (hβ : IsCutoff β) (hη : GwIsoGSec η) :
    StableMap om 1 3 d where
  dom := gwIsoT_surf ha0 ha
  u := gwIsoG_u β a η
  continuous := gwIsoG_continuous ha0 ha hβ hη
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular x _ := gwIsoG_isHlocNear_u ha0 ha hβ hη x
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg x := (gwIsoG_area ha0 ha om hβ hη x).symm.le
  stable x h := absurd h (gwIsoT_surf_not_unstable ha0 ha x)

lemma gwIsoG_stableMap_dom (om : SymplecticForm E E) (d : ℝ) (hβ : IsCutoff β)
    (hη : GwIsoGSec η) : (gwIsoG_stableMap ha0 ha om d hβ hη).dom = gwIsoT_surf ha0 ha := rfl

lemma gwIsoG_stableMap_u (om : SymplecticForm E E) (d : ℝ) (hβ : IsCutoff β)
    (hη : GwIsoGSec η) : (gwIsoG_stableMap ha0 ha om d hβ hη).u = gwIsoG_u β a η := rfl

end Glued

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The constant maps satisfy `GwIsoGSec`. -/
lemma gwIsoG_sec_const (q : E) : GwIsoGSec (fun _ : S2 => q) :=
  ⟨continuous_const, fun x _ => isHlocNear_const sphereNode S2_target 3 q x⟩

/-- The glued map of a constant section is constant. -/
lemma gwIsoG_u_const (β : ℝ → ℝ) (a : ℂ) (q : E) :
    gwIsoG_u β a (fun _ : S2 => q) = fun _ => q := by
  funext x
  rcases x with p | z
  · rfl
  · rw [gwIsoG_u_cyl, ← add_smul, add_sub_cancel, one_smul]

/-- **Witness**: for every symplectic form `ω` on `E`, every weight and every `q ∈ E`, at
`a = 1/4` with the standard cut-off, the glued map of the constant section `q` (which is the
constant map `q`, `gwIsoG_u_const`) is a stable map of class `(3, δ₀)` on `S_{1/4}` with area
zero. -/
theorem gwIsoG_witness (om : SymplecticForm E E) (d : ℝ) (q : E) :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h : ‖(1 / 4 : ℂ)‖ < 1 / 2) (α : StableMap om 1 3 d),
      α.dom = gwIsoT_surf h0 h ∧ (∀ x, α.dom.area om α.u x = 0) := by
  refine ⟨gwIsoT_quarter_ne, gwIsoT_norm_quarter, gwIsoG_stableMap gwIsoT_quarter_ne
    gwIsoT_norm_quarter om d isCutoff_stdCutoff (gwIsoG_sec_const q), rfl, fun x => ?_⟩
  exact gwIsoG_area gwIsoT_quarter_ne gwIsoT_norm_quarter om isCutoff_stdCutoff
    (gwIsoG_sec_const q) x

end Witness

end GWMemoir
