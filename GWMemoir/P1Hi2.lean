import GWMemoir.P1Hi1
import GWMemoir.P1Jc3
import GWMemoir.P1WId19
import GWMemoir.P1WId11
import GWMemoir.P1MobCompMRd
import GWMemoir.GwIsoIsoRep
import GWMemoir.NTGlueFar
import GWMemoir.NTObjCoreReg

/-!
# Maps of class `(3, δ₀)` near a centre are represented by sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3), §3.1
(p. 66: the section spaces `H^{3,δ₀}_c(S, u*TQ)`) and Definition 3.9 (p. 68), for `Q = S²` and the
local addition `ex = p1NLoc`.

Let `u₀ : S → S²` be a map of a noded surface of class `(3, δ₀)` at the nodal points, `H³_loc`
elsewhere, with the value `e₂` at the nodal points, and `w` a second map of this class with
`w(y) ≠ -c(u₀(y))` for all `y`, so that `w(y)` lies in the image of `ex_{u₀(y)}`.  Then
`ξ(y) = ex_{u₀(y)}⁻¹(w(y))` is a section of the space `H^{3,δ₀}_c(S, u₀*TS²)`:

* off the nodal points the reading of `ξ` in a chart of `S²` is a smooth function `p1hiR` of the pair
  `(u₀, w)` in `ℝ³ × ℝ³` (`p1hi_read`, `p1hiR_smooth`), so it is of class `H³_loc`
  (**`p1hi_sec_hloc`**);
* near a nodal point `c(u₀) = e₂` and the reading in the chart `φ` at `e₂` is `φ(w) - φ(u₀)`
  (`p1hi_read_affine`), of class `(3, δ₀)` in every holomorphic coordinate (**`p1hi_end_map`**);
* **`p1hi_disc`**, **`p1hi_neck`**: the representatives of the atlas lie in `H^{3,δ₀}(ℝ × S¹)`;
* **`p1hi_represent`**: the representation theorem;
* **`p1hi_two`**: on two spheres, `u₀` the identity on the main sphere and `e₂` on the other: `w` with
  `w(e₁) = e₁` is `ex_{u₀}(η_x)` for a point `x` of `E_{u₀}`;
* **`p1hi_tree`**: the same at the standard centres on trees of spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR (areaR_exists_s_mem)

/-! ## 1. The reading of `ex_q⁻¹(w)` in the charts of `S²` -/

section Read

/-- `dσ_c(q)⁻¹(σ_c(w) - σ_c(q))`, `c = c(q)`, as a function on `ℝ³ × ℝ³`. -/
def p1hiV (p : E3 × E3) : E3 :=
  fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.1)
    (p1lS (p1lCen p.1) p.2 - p1lS (p1lCen p.1) p.1)

/-- The reading in the chart at `Z`: `V_Z^T dσ_Z(q) p1hiV(q, w)`. -/
def p1hiR (Z : S2) (p : E3 × E3) : E2 :=
  ContinuousLinearMap.adjoint (chartV Z) (p1lT Z p.1 (p1hiV p))

lemma p1hi_adj (Z : S2) (v : E2) : ContinuousLinearMap.adjoint (chartV Z) (chartV Z v) = v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_chartV]

/-- `ex_q⁻¹(w)` in `ℝ³`. -/
lemma p1hi_incD_inv {q w : S2} (hw : w ∈ p1NLocImg q) :
    incD q (p1NLocInv q w) = p1hiV ((q : E3), (w : E3)) := by
  have h1 := p1NLoc_ex_inv hw
  have h2 : p1lS (p1lCen q) (w : E3) - p1lS (p1lCen q) q =
      p1lT (p1lCen q) q (incD q (p1NLocInv q w)) := by
    have h3 := congrArg (fun y : S2 => (y : E3)) h1
    simp only [p1NLoc_ex_coe] at h3
    rw [← h3, p1lS_p1lG (norm_p1lCen q) (p1lCen_ne q), add_sub_cancel_left]
  rw [p1hiV]
  dsimp only
  rw [h2, fderiv_p1lSinv_p1lT (norm_p1lCen q) q (p1lCen_ne q)]

/-- **The reading of `ex_q⁻¹(w)`** in the chart at `Z`. -/
theorem p1hi_read {Z q w : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) (hw : w ∈ p1NLocImg q) :
    tangentCoordChange 𝓘(ℝ, E2) q Z q (p1NLocInv q w) = p1hiR Z ((q : E3), (w : E3)) := by
  rw [p1hiR, ← p1hi_incD_inv hw, p1lT_eq_chartV Z hq, p1hi_adj]

lemma p1hi_chart_ne {Z q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    1 + inner ℝ (Z : E3) (q : E3) ≠ 0 := by
  have h := p1lSinv_chartV Z (extChartAt 𝓘(ℝ, E2) Z q)
  rw [(extChartAt 𝓘(ℝ, E2) Z).left_inv hq] at h
  rw [h]
  exact p1lSinv_ne (norm_eq_of_mem_sphere Z) (inner_chartV_centre Z _)

/-- The open set of `ℝ³ × ℝ³` on which the reading in the chart at `Z` is smooth. -/
def p1hiDm (Z : S2) : Set (E3 × E3) :=
  {p | 1 + inner ℝ (Z : E3) p.1 ≠ 0 ∧ p1lM p.1 ≠ 0 ∧ ‖p1lM p.1‖ + inner ℝ (p1lM p.1) p.1 ≠ 0 ∧
    ‖p1lM p.1‖ + inner ℝ (p1lM p.1) p.2 ≠ 0}

lemma isOpen_p1hiDm (Z : S2) : IsOpen (p1hiDm Z) := by
  have hM : Continuous fun p : E3 × E3 => p1lM p.1 := contDiff_p1lM.continuous.comp continuous_fst
  refine (isOpen_ne_fun (by fun_prop) continuous_const).inter
    ((isOpen_ne_fun hM continuous_const).inter ((isOpen_ne_fun ?_ continuous_const).inter
      (isOpen_ne_fun ?_ continuous_const)))
  · exact hM.norm.add (hM.inner continuous_fst)
  · exact hM.norm.add (hM.inner continuous_snd)

lemma p1hi_cen_ne {x y : E3} (hx : p1lM x ≠ 0) :
    1 + inner ℝ (p1lCen x) y ≠ 0 ↔ ‖p1lM x‖ + inner ℝ (p1lM x) y ≠ 0 := by
  have hn := norm_ne_zero_iff.2 hx
  have e : ‖p1lM x‖ + inner ℝ (p1lM x) y = ‖p1lM x‖ * (1 + inner ℝ (p1lCen x) y) := by
    rw [p1lCen, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  rw [e, mul_ne_zero_iff, and_iff_right hn]

lemma p1hi_mem_dm {Z q w : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) Z).source)
    (hw : w ∈ p1NLocImg q) : ((q : E3), (w : E3)) ∈ p1hiDm Z :=
  ⟨p1hi_chart_ne hq, p1lM_ne_zero q, (p1hi_cen_ne (p1lM_ne_zero q)).1 (p1lCen_ne q),
    (p1hi_cen_ne (p1lM_ne_zero q)).1 hw⟩

/-- **The reading is smooth.** -/
theorem p1hiR_smooth {Z : S2} {p₀ : E3 × E3} (h : p₀ ∈ p1hiDm Z) :
    ContDiffAt ℝ ∞ (p1hiR Z) p₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lCen p.1) p₀ := by
    have hM : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lM p.1) p₀ :=
      contDiff_p1lM.contDiffAt.comp p₀ contDiffAt_fst
    exact ((hM.norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul hM
  have hS1 : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lS (p1lCen p.1) p.1) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 => (p1lCen p.1, p.1)) p₀ (contDiffAt_p1lS ((p1hi_cen_ne h2).2 h3))
      (hc.prodMk contDiffAt_fst)
  have hS2 : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lS (p1lCen p.1) p.2) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 => (p1lCen p.1, p.2)) p₀ (contDiffAt_p1lS ((p1hi_cen_ne h2).2 h4))
      (hc.prodMk contDiffAt_snd)
  have hD : ContDiffAt ℝ ∞ (fun p : E3 × E3 =>
      fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.1)) p₀ := by
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (p : E3 × E3) (y : E3) =>
        p1lSinv (p1lCen p.1) y) (p₀, p1lS (p1lCen p₀.1) p₀.1) :=
      ContDiffAt.comp (g := fun r : E3 × E3 => p1lSinv r.1 r.2)
        (f := fun r : (E3 × E3) × E3 => (p1lCen r.1.1, r.2)) _ contDiff_p1lSinv.contDiffAt
        ((ContDiffAt.comp (g := fun p : E3 × E3 => p1lCen p.1) (p₀, p1lS (p1lCen p₀.1) p₀.1)
          hc contDiffAt_fst).prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv h1 hS1 (by simp)
  have hV : ContDiffAt ℝ ∞ p1hiV p₀ := hD.clm_apply (hS2.sub hS1)
  have hT : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lT Z p.1 (p1hiV p)) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 × E3 => p1lT r.1 r.2.1 r.2.2)
      (f := fun p : E3 × E3 => ((Z : E3), p.1, p1hiV p)) p₀
      (contDiffAt_p1lT h1) (contDiffAt_const.prodMk (contDiffAt_fst.prodMk hV))
  exact (ContinuousLinearMap.adjoint (chartV Z)).contDiff.contDiffAt.comp p₀ hT

/-- Where the centre is `e₂`, the reading in the chart `φ` at `e₂` is `φ(w) - φ(q)`. -/
theorem p1hi_read_affine {q w : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (hc : p1lCen q = ((pt 2 : S2) : E3)) (hw : w ∈ p1NLocImg q) :
    tangentCoordChange 𝓘(ℝ, E2) q (pt 2 : S2) q (p1NLocInv q w) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) w - extChartAt 𝓘(ℝ, E2) (pt 2 : S2) q := by
  have h1 := p1NLoc_chart hq hc (p1NLocInv q w)
  rw [p1NLoc_ex_inv hw] at h1
  have h2 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) h1
  rw [(extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).right_inv (by rw [S2_target]; trivial)] at h2
  exact (sub_eq_of_eq_add' h2).symm

/-- The image of `ex_q` for the centre `e₂` is the source of the chart at `e₂`. -/
lemma p1hi_img_source {q w : S2} (hc : p1lCen q = ((pt 2 : S2) : E3)) (hw : w ∈ p1NLocImg q)
    (hq : q ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) :
    w ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  have h1 := p1NLoc_chart hq hc (p1NLocInv q w)
  rw [p1NLoc_ex_inv hw] at h1
  rw [h1]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).map_target (by rw [S2_target]; trivial)

lemma p1hi_isOpen_dom : IsOpen {p : S2 × S2 | p.2 ∈ p1NLocImg p.1} := by
  have hc : Continuous fun p : S2 × S2 => p1lCen (p.1 : E3) :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen p.1).continuousAt
        (continuous_subtype_val.comp continuous_fst).continuousAt
  exact isOpen_ne_fun (continuous_const.add (hc.inner (continuous_subtype_val.comp continuous_snd)))
    continuous_const

end Read

/-! ## 2. The class `(3, δ)` at a nodal point -/

section End

local notation "β" => Real.smoothTransition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {δ : ℝ}

/-- **The class `(3, δ)` at the end of a half cylinder is preserved by smooth maps.** -/
theorem p1hi_end_comp {F : ℝ × ℝ → V} {F₀ : V}
    (hlim : ∀ U ∈ 𝓝 F₀, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → F p ∈ U)
    (hF : P1WiEnd 3 δ fun p => F p - F₀) {T : V → G}
    (hT : ∀ᶠ y in 𝓝 F₀, ContDiffAt ℝ ∞ T y) : P1WiEnd 3 δ fun p => T (F p) - T F₀ := by
  have hδ := hF.nonneg
  obtain ⟨U, hUT, hU, hFU⟩ := _root_.eventually_nhds_iff.1 hT
  set L := nodeQH_L V with hL
  obtain ⟨ε, hε, hεU, hext⟩ := nodeQH_exists_ext L hU hFU
  obtain ⟨s₂, hs₂⟩ := hlim _ (Metric.ball_mem_nhds F₀ hε)
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set s₁ := max (s₀ + 1) s₂ with hs₁
  have ha0 : s₀ + 1 ≤ s₁ := le_max_left _ _
  have ha1 : s₂ ≤ s₁ := le_max_right _ _
  have hsm : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖F p - F₀‖ < ε := fun p hp => by
    have := hs₂ p (by linarith)
    rwa [mem_ball, dist_eq_norm] at this
  have hFU' : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → F p ∈ U := fun p hp => by
    have := hεU _ (hsm p hp)
    rwa [add_sub_cancel] at this
  refine ⟨s₁, fun p hp => ((hUT _ (hFU' p hp)).continuousAt.comp (hF1 p (by linarith))).sub
    continuousAt_const, fun s t hs => by simp only [hF2 s t (by linarith)], fun s hs ℓ => ?_⟩
  obtain ⟨g, hg, hg0, ⟨M, hM⟩, hgw⟩ := hext (fun y => ℓ (T y)) fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (hUT y hy)
  set ℓl : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
  set Fl : Fin (Module.finrank ℝ V) → ℝ × ℝ → ℝ := fun l p =>
    β (p.1 - s₀) * ℓl l (F p - F₀) with hFl
  have hFlH : ∀ l, P1WiH 3 δ (Fl l) := fun l => h3 s₀ le_rfl (ℓl l)
  have hFlc : ∀ l, Continuous (Fl l) := fun l => p1wi_rd_cont (f := fun p => ℓl l (F p - F₀))
    (fun p hp => (ℓl l).continuous.continuousAt.comp (h1 p hp)) le_rfl
  have hFlp : ∀ l, ∀ s t, Fl l (s, t + 1) = Fl l (s, t) := fun l =>
    p1wi_rd_per (F := fun p => F p - F₀) h2 le_rfl (ℓl l)
  have hcomp := nodeQH_memH_comp le_rfl hδ hg hg0 hFlc
    (fun l => ((hFlH l).mono (by norm_num)).bdd (hFlc l) (hFlp l)) fun l => (hFlH l).memH
  have hH := p1wi_H_of_cont hδ (hg.continuous.comp (continuous_pi hFlc))
    (fun a t => congrArg g (funext fun l => hFlp l a t)) hcomp
  refine (hH.cut s).congr' fun p => ?_
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => Fl l p) = L (F p - F₀) := by
      funext l
      simp only [hFl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    congr 1
    change g (fun l => Fl l p) = _
    rw [hF1, hgw _ (hsm p (by linarith)), add_sub_cancel, map_sub]

variable {m : ℕ} {X : NodalSurface m} {f : X.S → S2}

/-- Polar coordinates tend to the nodal point. -/
lemma p1hi_polar_lim {Y : Type*} [TopologicalSpace Y] {g : X.S → Y} {x : X.S} (hg : ContinuousAt g x)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {U : Set Y} (hU : U ∈ 𝓝 (g x)) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → g (X.polar φ p) ∈ U := by
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
  refine areaR_exists_s_mem (U := {w | g (φ.symm w) ∈ U}) ?_
  have hc : ContinuousAt (fun w => g (φ.symm w)) 0 :=
    ContinuousAt.comp (g := g) (by rw [hs0]; exact hg) (φ.continuousAt_symm ht0)
  exact hc.preimage_mem_nhds (by rw [hs0]; exact hU)

/-- **The map at a nodal point, in any holomorphic coordinate and any chart of `S²`**, is of class
`(3, δ)`. -/
theorem p1hi_end_map (hδ : 0 ≤ δ) (hf : P1jcReg X 3 δ f) {x : X.S} (hx : x ∈ X.nodalPts)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {Z : S2}
    (hZ : f x ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    P1WiEnd 3 δ fun p => extChartAt 𝓘(ℝ, E2) Z (f (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) Z (f x) := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨φ', hφ', s₀, hs, hH⟩ := hf.nodal q hq x hxq
  set ψa := extChartAt 𝓘(ℝ, E2) (f x) with hψa
  have h1 : P1WiEnd 3 δ fun p => ψa (f (X.polar φ' p)) - ψa (f x) := by
    refine p1wi_end_of hδ (s₀ := s₀) (fun p hp => ?_) (fun s t _ => ?_) hH
    · refine ContinuousAt.sub ?_ continuousAt_const
      refine ContinuousAt.comp (g := ψa) (continuousAt_extChartAt' (hs p hp).2) ?_
      exact hf.continuous.continuousAt.comp ((φ'.continuousAt_symm (hs p hp).1).comp
        continuous_expPolar.continuousAt)
    · simp only [NodalSurface.polar_add_one]
  -- the change of the holomorphic coordinate
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have hsrc : φ.symm 0 ∈ φ'.source := by rw [hs0]; exact hφ'.1
  have h2 : P1WiEnd 3 δ fun p => ψa (f (X.polar φ p)) - ψa (f x) := by
    set e : OpenPartialHomeomorph ℂ ℂ := φ.symm.trans φ' with he
    have hes : (0 : ℂ) ∈ e.source := by
      rw [he, OpenPartialHomeomorph.trans_source]; exact ⟨ht0, hsrc⟩
    have han : AnalyticAt ℂ (fun w => φ' (φ.symm w)) 0 :=
      p1ua_trans_analyticAt (p1jc_holChart hφ) (p1jc_holChart hφ') ht0 hsrc
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), φ.symm w ∈ φ'.source :=
      (φ.continuousAt_symm ht0).preimage_mem_nhds (φ'.open_source.mem_nhds hsrc)
    obtain ⟨s₂, hs₂⟩ := areaR_exists_s_mem hev
    refine p1wi_end_transfer h1 han (by rw [hs0]; exact hφ'.2.1)
      (areaQ_deriv_ne_zero han (e.open_source.mem_nhds hes) e.injOn) (s₂ := s₂) fun p q hp hq => ?_
    have h3 : X.polar φ' q = X.polar φ p := by
      rw [NodalSurface.polar_eq, NodalSurface.polar_eq, hq]
      exact φ'.left_inv (hs₂ p hp)
    rw [h3]
  -- the change of the chart of the target
  have hxa : f x ∈ ψa.source := mem_extChartAt_source _
  have hO : IsOpen (ψa.target ∩ ψa.symm ⁻¹' (extChartAt 𝓘(ℝ, E2) Z).source) :=
    (continuousOn_extChartAt_symm (f x)).isOpen_inter_preimage (isOpen_extChartAt_target (f x))
      (isOpen_extChartAt_source Z)
  have h4 := p1hi_end_comp (F := fun p => ψa (f (X.polar φ p))) (F₀ := ψa (f x))
    (fun U hU => p1hi_polar_lim (g := fun y => ψa (f y))
      (ContinuousAt.comp (g := ψa) (continuousAt_extChartAt (f x)) hf.continuous.continuousAt) hφ hU)
    h2 (T := fun v => extChartAt 𝓘(ℝ, E2) Z (ψa.symm v)) (by
      filter_upwards [hO.mem_nhds ⟨ψa.map_source hxa, by
        rw [mem_preimage, ψa.left_inv hxa]; exact hZ⟩] with v hv
      have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψa.symm v :=
        ((contMDiffOn_extChartAt_symm (n := ∞) (f x)) v hv.1).contMDiffAt
          ((isOpen_extChartAt_target (f x)).mem_nhds hv.1)
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) Z) v
        (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv.2)) h5))
  obtain ⟨s₁, hs₁⟩ := p1hi_polar_lim (g := f) hf.continuous.continuousAt hφ
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (f x)).mem_nhds hxa)
  refine h4.congr (s₁ := s₁) fun p hp => ?_
  rw [ψa.left_inv (hs₁ p hp), ψa.left_inv hxa]

end End

/-! ## 3. The section `ex_{u₀}⁻¹ ∘ w` -/

section Sec

local notation "β" => Real.smoothTransition

variable {m : ℕ} {X : NodalSurface m} {u₀ w : X.S → S2} {δ : ℝ}

/-- **The section `y ↦ ex_{u₀(y)}⁻¹(w(y))`** along `u₀`. -/
def p1hiSec (u₀ w : X.S → S2) : Section E2 X := fun y => p1NLocInv (u₀ y) (w y)

lemma p1hi_ex_sec (hw : ∀ y, w y ∈ p1NLocImg (u₀ y)) (y : X.S) :
    p1NLoc.ex ⟨u₀ y, p1hiSec u₀ w y⟩ = w y := p1NLoc_ex_inv (hw y)

variable (hu : P1jcReg X 3 δ u₀) (hr : P1jcReg X 3 δ w) (hw : ∀ y, w y ∈ p1NLocImg (u₀ y))

include hu hr hw in
theorem p1hi_sec_cont : IsContSection u₀ (p1hiSec u₀ w) := fun x => by
  have hx : u₀ x ∈ (extChartAt 𝓘(ℝ, E2) (u₀ x)).source := mem_extChartAt_source _
  have h1 : ContinuousAt (fun y => p1hiR (u₀ x) ((u₀ y : E3), (w y : E3))) x :=
    ContinuousAt.comp (g := p1hiR (u₀ x)) (f := fun y => ((u₀ y : E3), (w y : E3)))
      (p1hiR_smooth (p1hi_mem_dm hx (hw x))).continuousAt
      ((continuous_subtype_val.comp hu.continuous).prodMk
        (continuous_subtype_val.comp hr.continuous)).continuousAt
  refine h1.congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (u₀ x)).mem_nhds hx)] with y hy
  exact (p1hi_read hy (hw y)).symm

lemma p1hi_sec_matching (h0 : ∀ x y, s(x, y) ∈ X.nodes → u₀ x = u₀ y)
    (h1 : ∀ x y, s(x, y) ∈ X.nodes → w x = w y) : IsMatchingSection X (p1hiSec u₀ w) :=
  fun x y h => by rw [p1hiSec, p1hiSec, h0 x y h, h1 x y h]

include hu hr hw in
/-- **The section is of class `H³_loc` off the nodal points.** -/
theorem p1hi_sec_hloc {x : X.S} (hx : x ∉ X.nodalPts) {Z : S2}
    (hZ : u₀ x ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    SobInvHloc 3 (fun y => tangentCoordChange 𝓘(ℝ, E2) (u₀ y) Z (u₀ y) (p1hiSec u₀ w y)) x := by
  have hx' : ∀ p ∈ X.nodes, x ∉ p := fun p hp h => hx ⟨p, hp, h⟩
  have h1 := p1nz_sobInvHloc_pair (p1wi_hloc_of_isHlocNear hu.continuous (hu.regular x hx'))
    (p1wi_hloc_of_isHlocNear hr.continuous (hr.regular x hx'))
  refine p1nz_sobInvHloc_congr (p1nz_sobInvHloc_smooth_comp h1 (isOpen_p1hiDm Z)
    (p1hi_mem_dm hZ (hw x)) fun p hp => p1hiR_smooth hp) ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ)] with y hy
  exact (p1hi_read hy (hw y)).symm

end Sec

/-! ## 4. The blocks -/

section Blocks

local notation "β" => Real.smoothTransition

variable {m : ℕ} {X : NodalSurface m} {u₀ w : X.S → S2} {δ : ℝ}
  {A : SectionAtlas (E := E2) X u₀}

/-- **The atlases considered**: the charts of `X` are onto `ℝ²`; the discs `r² ≤ 3/16` are mapped
into the charts of `S²`; the closed discs `r² ≤ 1/8` and the necks avoid the nodal points; the
nodal points are mapped to `e₂`. -/
structure P1hiAt (A : SectionAtlas (E := E2) X u₀) : Prop where
  onto : ChartsOnto X
  disc : DiscsInCharts A
  avoid : ∀ i, ∀ p ∈ closedDisc, X.discPt (A.center i) (A.ε i) p ∉ X.nodalPts
  neck : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → X.polar (A.hol j) p ∉ X.nodalPts
  node2 : ∀ j, u₀ (A.node j) = pt 2

variable (hA : P1hiAt A) (hu : P1jcReg X 3 δ u₀) (hr : P1jcReg X 3 δ w)
  (hw : ∀ y, w y ∈ p1NLocImg (u₀ y))

/-- The local class read in a disc of the strip. -/
lemma p1hi_disc_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : ChartsOnto X)
    {f : X.S → V} {c : X.S} {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ} (h : SobInvHloc 3 f (X.discPt c ε p)) :
    SobInvAt saGL 3 (fun p => f (X.discPt c ε p)) p := by
  set e := extChartAt 𝓘(ℝ, E2) c with he
  set z := e c
  set v := sobInv_pl sobInv_LE2 z ε p
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hpt : ∀ q, X.discPt c ε q = e.symm (sobInv_pl sobInv_LE2 z ε q) := fun q => by
    rw [NodalSurface.discPt, sobInv_place_eq]
  have hy : X.discPt c ε p ∈ (chartAt E2 c).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact discPt_mem_source hT c ε p
  have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).1 h
  have e1 : (chartAt E2 c) (X.discPt c ε p) = v := by
    have h2 := extChartAt_discPt hT c ε p
    rw [sobInv_place_eq] at h2
    exact h2
  rw [e1] at h1
  have h2 := h1.comp (L₁ := saGL) (ψ := sobInv_pl sobInv_LE2 z ε)
    (φ := sobInv_plInv sobInv_LE2 z ε) rfl
    (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
      sobInv_plInv_pl sobInv_LE2 z hε q,
      (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  refine h2.congr (Eventually.of_forall fun q => ?_)
  exact congrArg f (hpt q).symm

/-- The local class read in shifted polar coordinates. -/
lemma p1hi_polar_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X.S → V} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {s₀ : ℝ} {p : ℝ × ℝ}
    (hp : expPolar (p.1 + s₀, p.2) ∈ φ.target) (h : SobInvHloc 3 f (X.polar φ (p.1 + s₀, p.2))) :
    SobInvAt saGL 3 (fun p => f (X.polar φ (p.1 + s₀, p.2))) p := by
  have hy : X.polar φ (p.1 + s₀, p.2) ∈ φ.source := X.polar_mem_source hp
  have h1 := (sobInvHloc_iff_chart sobInv_Lℂ φ hφ.smooth hφ.smooth_symm hy f).1 h
  have e1 : φ (X.polar φ (p.1 + s₀, p.2)) = expPolar (p.1 + s₀, p.2) := by
    rw [NodalSurface.polar_eq]; exact φ.right_inv hp
  rw [e1] at h1
  have h2 := gwIsoIR_sobInvAt_expPolar h1
  have h3 := h2.comp (L₁ := saGL) (ψ := fun p : ℝ × ℝ => (p.1 + s₀, p.2))
    (φ := fun p : ℝ × ℝ => (p.1 - s₀, p.2)) (w := p) rfl
    (Eventually.of_forall fun q => ⟨by fun_prop, by simp, by fun_prop⟩)
  exact h3.congr (Eventually.of_forall fun q => rfl)

include hA hu hr hw in
/-- **The disc representatives lie in `H^{3,δ'}`.** -/
theorem p1hi_disc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) {δ' : ℝ} (hδ : 0 ≤ δ') :
    ∃ v : H 3 hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k (p1hiSec u₀ w) := by
  refine gwIsoIL_good (k := 3) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp only [discRep, discCut_eq_zero hx, zero_mul]) (fun p hp => ?_) hδ
  have h1 := p1hi_sec_hloc hu hr hw (hA.avoid i p hp) (hA.disc i p (closedDisc_sub_KP hp))
  have h2 := gwIsoIR_sobInvAt_clm (p1hi_disc_read hA.onto (A.ε_pos i).ne' h1) (crdL k)
  exact (h2.smul (h := discCut) (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)).congr
    (Eventually.of_forall fun q => rfl)

/-- The neck reading `p ↦ Γ ξ(σ_j(p.1 + s₀, p.2)) - ξ(x_j)`. -/
def p1hiNk (A : SectionAtlas (E := E2) X u₀) (w : X.S → S2) (j : Fin A.nn) (p : ℝ × ℝ) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (u₀ (X.polar (A.hol j) (p.1 + A.s0 j, p.2))) (pt 2 : S2)
    (u₀ (X.polar (A.hol j) (p.1 + A.s0 j, p.2)))
    (p1hiSec u₀ w (X.polar (A.hol j) (p.1 + A.s0 j, p.2))) - p1hiSec u₀ w (A.node j)

include hA in
lemma p1hi_neckRep_eq (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    neckRep A j k (p1hiSec u₀ w) p = β p.1 * crdL k (p1hiNk A w j p) := by
  simp only [neckRep, neckConst, p1hiNk, crdL_apply, map_sub, hA.node2 j]

include hA hu hr hw in
/-- **The neck reading is of class `(3, δ)` at the end.** -/
theorem p1hi_neck_end (hδ : 0 ≤ δ) (j : Fin A.nn) : P1WiEnd 3 δ (p1hiNk A w j) := by
  set x := A.node j with hxdef
  set φ := A.hol j with hφdef
  set ψ := extChartAt 𝓘(ℝ, E2) (pt 2 : S2) with hψ
  have hφ : X.IsHolChart φ x := A.isHol j
  have hx : x ∈ X.nodalPts := by
    obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact ⟨q, hq, h⟩
  have hu2 : u₀ x = pt 2 := hA.node2 j
  have hc2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) := p1lCen_eq_pt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num)
  have hs2 : (pt 2 : S2) ∈ ψ.source := mem_extChartAt_source _
  have hwx : w x ∈ ψ.source := p1hi_img_source hc2 (by have := hw x; rwa [hu2] at this) hs2
  have h1 := p1hi_end_map hδ hu hx hφ (Z := pt 2) (by rw [hu2]; exact hs2)
  have h2 := p1hi_end_map hδ hr hx hφ (Z := pt 2) hwx
  have h3 := h2.add (h1.clm (-ContinuousLinearMap.id ℝ E2))
  -- near the node the reading is a difference
  have hξx : p1hiSec u₀ w x = ψ (w x) - ψ (u₀ x) := by
    have h := p1hi_read_affine hs2 hc2 (w := w x) (by have := hw x; rwa [hu2] at this)
    rw [tangentCoordChange_self hs2] at h
    rw [p1hiSec, hu2]; exact h
  have hev : ∀ᶠ y in 𝓝 x, u₀ y ∈ ψ.source ∧ p1lCen (u₀ y) = ((pt 2 : S2) : E3) := by
    have h4 : ∀ᶠ q in 𝓝 (u₀ x), q ∈ ψ.source ∧ p1lCen q = ((pt 2 : S2) : E3) := by
      rw [hu2]
      have h5 : ContinuousAt (fun q : S2 => inner ℝ (q : E3) ((pt 2 : S2) : E3)) (pt 2) :=
        (continuous_subtype_val.inner continuous_const).continuousAt
      have h6 : (1 / 2 : ℝ) < inner ℝ ((pt 2 : S2) : E3) ((pt 2 : S2) : E3) := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs2,
        h5.eventually (lt_mem_nhds h6)] with q h7 h8
      exact ⟨h7, p1lCen_eq_pt h8.le⟩
    exact hu.continuous.continuousAt.eventually h4
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  obtain ⟨s₁, hs₁⟩ := p1hi_polar_lim (g := fun y => y) continuousAt_id hφ hev
  have h4 : P1WiEnd 3 δ fun q => tangentCoordChange 𝓘(ℝ, E2) (u₀ (X.polar φ q)) (pt 2 : S2)
      (u₀ (X.polar φ q)) (p1hiSec u₀ w (X.polar φ q)) - p1hiSec u₀ w x := by
    refine h3.congr (s₁ := s₁) fun q hq => ?_
    obtain ⟨h5, h6⟩ := hs₁ q hq
    rw [show p1hiSec u₀ w (X.polar φ q) = p1NLocInv _ _ from rfl, p1hi_read_affine h5 h6 (hw _), hξx]
    simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.coe_id', id_eq]
    abel
  -- the shift of the coordinate
  set a : ℂ := expPolar (A.s0 j, 0) with ha
  have hexp : ∀ p : ℝ × ℝ, expPolar (p.1 + A.s0 j, p.2) = a * expPolar p := fun p => by
    simp only [ha, expPolar]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine p1wi_end_transfer h4 (ψ := fun z => a * z) (by fun_prop) (mul_zero _) ?_ (s₂ := 0)
    fun p q _ hq => ?_
  · have hd : deriv (fun z : ℂ => a * z) 0 = a := by
      simp
    rw [hd]; exact expPolar_ne_zero _
  · have h5 : X.polar φ (p.1 + A.s0 j, p.2) = X.polar φ q := by
      rw [NodalSurface.polar_eq, NodalSurface.polar_eq, hexp, hq]
    simp only [p1hiNk]
    rw [← hφdef, h5]

include hA hu hr hw in
/-- **The neck representatives lie in `H^{3,δ}`.** -/
theorem p1hi_neck (hδ : 0 ≤ δ) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    ∃ v : H 3 hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j k (p1hiSec u₀ w) := by
  obtain ⟨s₀, -, -, h3⟩ := p1hi_neck_end hA hu hr hw hδ j
  set s := max s₀ 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  obtain ⟨hδ', v₁, hv₁⟩ := h3 s (le_max_left _ _) (crdL k)
  set N : ℝ × ℝ → ℝ := fun p => crdL k (p1hiNk A w j p) with hN
  set F : ℝ × ℝ → ℝ := fun p => (1 - β (p.1 - s)) * (β p.1 * N p) with hF
  have hper : ∀ a t (n : ℤ), F (a, t + n) = F (a, t) := fun a t n => by
    simp only [hF, hN, p1hiNk, polar_add_int]
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc 0 (s + 1) → F x = 0 := by
    intro x hx
    simp only [hF]
    rcases lt_or_ge x.1 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h.le, zero_mul, mul_zero]
    · have : s + 1 < x.1 := by by_contra hc; exact hx ⟨h, not_lt.1 hc⟩
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ x.1 - s by linarith), sub_self, zero_mul]
  have hloc : ∀ p, SobInvAt saGL 3 F p := by
    intro p
    by_cases hp : 0 ≤ p.1
    · have hp' : A.s0 j ≤ (p.1 + A.s0 j, p.2).1 := by simpa using hp
      obtain ⟨h4, h5⟩ := A.neck_chart j _ hp'
      rw [hA.node2 j] at h5
      have h6 := p1hi_sec_hloc hu hr hw (hA.neck j _ hp') h5
      have h7 := gwIsoIR_sobInvAt_clm (p1hi_polar_read (p1jc_holChart (A.isHol j)) h4 h6) (crdL k)
      have h8 := h7.add (sobInvAt_const saGL (-crdL k (p1hiSec u₀ w (A.node j))) p)
      have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - β (p.1 - s)) * β p.1 :=
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (contDiff_fst.sub contDiff_const))).mul (Real.smoothTransition.contDiff.comp contDiff_fst)
      refine (h8.smul (h := fun p : ℝ × ℝ => (1 - β (p.1 - s)) * β p.1)
        (Eventually.of_forall fun _ => hb.contDiffAt)).congr (Eventually.of_forall fun q => ?_)
      simp only [hF, hN, p1hiNk, map_sub, Pi.add_apply, smul_eq_mul]
      ring
    · push Not at hp
      refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < 0 := hq
      simp only [hF]
      rw [Real.smoothTransition.zero_of_nonpos hq'.le, zero_mul, mul_zero]
  obtain ⟨v₂, hv₂⟩ := gwIsoIL_good_per hper hF0 hloc hδ
  refine ⟨v₁ + v₂, ?_⟩
  filter_upwards [val_add_ae v₁ v₂, hv₁, hv₂] with p h4 h5 h6
  rw [h4, h5, h6, p1hi_neckRep_eq hA]
  change β (p.1 - s) * N p + (1 - β (p.1 - s)) * (β p.1 * N p) = β p.1 * N p
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 by linarith)]; ring

variable (δ' : ℕ → ℝ) (h0 : 0 ≤ δ' 0) (hmono : StrictMono δ')

/-- **The blocks of `ex_{u₀}⁻¹ ∘ w`.** -/
def p1hiBlk (hA : P1hiAt A) (hu : P1jcReg X 3 (δ' 0) u₀) (hr : P1jcReg X 3 (δ' 0) w)
    (hw : ∀ y, w y ∈ p1NLocImg (u₀ y)) : (blocks A δ' h0 hmono) 0 :=
  (fun ik => (p1hi_disc hA hu hr hw ik.1 ik.2 (Neck.δ_nonneg δ' h0 hmono 0)).choose,
    fun jk => (crd jk.2 (p1hiSec u₀ w (A.node jk.1)),
      (p1hi_neck hA hu hr hw (Neck.δ_nonneg δ' h0 hmono 0) jk.1 jk.2).choose))

/-- **The blocks represent the section `ex_{u₀}⁻¹ ∘ w`.** -/
theorem p1hi_isRep (hA : P1hiAt A) (hu : P1jcReg X 3 (δ' 0) u₀) (hr : P1jcReg X 3 (δ' 0) w)
    (hw : ∀ y, w y ∈ p1NLocImg (u₀ y)) :
    IsRep (A := A) (p1hiSec u₀ w) (p1hiBlk δ' h0 hmono hA hu hr hw) :=
  ⟨fun i k => (p1hi_disc hA hu hr hw i k (Neck.δ_nonneg δ' h0 hmono 0)).choose_spec,
    fun j k => ⟨rfl, (p1hi_neck hA hu hr hw (Neck.δ_nonneg δ' h0 hmono 0) j k).choose_spec⟩⟩

/-- **Every map of class `(3, δ₀)` in the image of `ex_{u₀}` is `ex_{u₀}(ξ)` for a section `ξ` of
the space `H^{3,δ₀}_c(u₀*TS²)`.** -/
theorem p1hi_represent (hA : P1hiAt A) (hu : P1jcReg X 3 (δ' 0) u₀) (hr : P1jcReg X 3 (δ' 0) w)
    (hw : ∀ y, w y ∈ p1NLocImg (u₀ y)) (hm₀ : ∀ x y, s(x, y) ∈ X.nodes → u₀ x = u₀ y)
    (hm : ∀ x y, s(x, y) ∈ X.nodes → w x = w y) :
    ∃ (ξ : Section E2 X) (v : (blocks A δ' h0 hmono) 0), IsContSection u₀ ξ ∧
      IsMatchingSection X ξ ∧ IsRep (A := A) ξ v ∧ (∀ y, p1NLoc.ex ⟨u₀ y, ξ y⟩ = w y) ∧
      ∀ y, w y = u₀ y → ξ y = 0 :=
  ⟨p1hiSec u₀ w, p1hiBlk δ' h0 hmono hA hu hr hw, p1hi_sec_cont hu hr hw,
    p1hi_sec_matching hm₀ hm, p1hi_isRep δ' h0 hmono hA hu hr hw, p1hi_ex_sec hw,
    fun y hy => by rw [p1hiSec, hy]; exact p1NLocInv_self _⟩

end Blocks

/-! ## 5. The centres `u₀` on two spheres and the centres on trees of spheres -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- The necks and closed discs of an atlas with disjoint caps avoid the nodal points. -/
lemma p1hi_glue_avoid {m : ℕ} {X : NodalSurface m} {q : S2}
    {A : SectionAtlas (E := E2) X (fun _ => q)} (H : NTGlueCharts A) :
    (∀ i, ∀ p ∈ closedDisc, X.discPt (A.center i) (A.ε i) p ∉ X.nodalPts) ∧
      ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → X.polar (A.hol j) p ∉ X.nodalPts := by
  refine ⟨fun i p hp h => ?_, fun j p hp h => ?_⟩
  · obtain ⟨q', hq, hx⟩ := h
    obtain ⟨j, hj⟩ := A.nodal_node q' hq _ hx
    exact H.avoid i p hp j hj.symm
  · obtain ⟨q', hq, hx⟩ := h
    obtain ⟨j', hj⟩ := A.nodal_node q' hq _ hx
    have ht : expPolar p ∈ (A.hol j).target := by rw [H.target j]; trivial
    have hy : X.polar (A.hol j) p ∈ (A.hol j).source := X.polar_mem_source ht
    have hv : A.hol j (X.polar (A.hol j) p) = expPolar p := by
      rw [NodalSurface.polar_eq]; exact (A.hol j).right_inv ht
    have hn : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
      rw [expPolar, Complex.norm_exp]; congr 1; simp
    have hcap : X.polar (A.hol j) p ∈ ntGlueCap A j := by
      refine ⟨hy, ?_⟩
      rw [hv, hn, Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    by_cases hjj : j = j'
    · subst hjj
      rw [← hj, (A.isHol j).2.1] at hv
      exact expPolar_ne_zero p hv.symm
    · refine Set.disjoint_left.1 (H.capDisjoint j j' hjj) hcap ?_
      rw [← hj]
      refine ⟨(A.isHol j').1, ?_⟩
      rw [(A.isHol j').2.1, norm_zero]
      exact (Real.exp_pos _).le

include hG in
/-- The atlas at `u₀` on two spheres. -/
theorem p1hi_at_two : P1hiAt (p1NAtlas A hA) where
  onto := twoSpheres_chartsOnto
  disc := p1NAtlas_discsInCharts hA
  avoid := (p1hi_glue_avoid hG.ntGlue).1
  neck := (p1hi_glue_avoid hG.ntGlue).2
  node2 j := p1NFold_node j

/-- The regularity of the objects, in the form of `GWMemoir.P1jcReg`. -/
lemma P1NReg0.jcReg {d : ℝ} {W : twoSpheres.S → S2} (h : P1NReg0 d W) :
    P1jcReg twoSpheres 3 d W :=
  ⟨h.continuous, fun p hp x hx => h.nodal x ⟨p, hp, hx⟩,
    fun x hx => h.regular x fun ⟨p, hp, hxp⟩ => hx p hp hxp⟩

include hD in
/-- `u₀` has the regularity of the objects, `δ₀ < 2π`. -/
theorem p1hi_reg_fold (hδ : δ 0 < 2 * Real.pi) : P1NReg0 (δ 0) p1NFold := by
  obtain ⟨r, hr, h⟩ := p1nz_exists_reg0 hA δ h0 hmono hD p1NLoc hδ
  have h1 := h p1Std 0 (by simpa using hr)
  rw [p1NEta_zero] at h1
  have e : p1NMap0 p1NLoc p1Std (0 : Section E2 twoSpheres) = p1NFold := funext fun y =>
    (p1Mob_std _).trans (p1NLocEx_zero (p1NFold y))
  rwa [e] at h1

lemma p1hi_two_match {W : twoSpheres.S → S2} (h : W (Sum.inl (pt 2)) = W (Sum.inr (pt 2))) :
    ∀ x y, s(x, y) ∈ twoSpheres.nodes → W x = W y := by
  intro x y hxy
  have h1 : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

include hG in
/-- **Maps on two spheres in the image of `ex_{u₀}`**: a map `w` of class `(3, δ₀)` with matching
values at the node, `w(y) ≠ -c(u₀(y))` for all `y` and `w(e₁) = e₁` is `ex_{u₀}(η_x)` for a point
`x` of `E_{u₀}`, `δ₀ < 2π`. -/
theorem p1hi_two (hδ : δ 0 < 2 * Real.pi) {W : twoSpheres.S → S2} (hr : P1NReg0 (δ 0) W)
    (hw : ∀ y, W y ∈ p1NLocImg (p1NFold y)) (h1 : W (Sum.inl (pt 1)) = pt 1) :
    ∃ x : (p1NEuSc hA δ h0 hmono hD) 0,
      ∀ y, p1NLoc.ex ⟨p1NFold y, p1NEta hA δ h0 hmono hD x y⟩ = W y := by
  obtain ⟨ξ, v, hc, hm, hrep, hex, hz⟩ := p1hi_represent δ h0 hmono (p1hi_at_two hA hG)
    (p1hi_reg_fold hA δ h0 hmono hD hδ).jcReg hr.jcReg hw (p1hi_two_match rfl)
    (p1hi_two_match hr.matching)
  have hv : v ∈ p1NEu hA δ h0 hmono := (mem_p1NEu_iff hA δ h0 hmono).2 ⟨ξ, hc, hm, hrep, hz _ h1⟩
  refine ⟨⟨v, hv⟩, fun y => ?_⟩
  rw [p1NEta_eq hA δ h0 hmono hD (x := ⟨v, hv⟩) hc hrep]
  exact hex y

end Two

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The atlas at the centre of a chart on a tree of spheres. -/
theorem p1hi_at_tree : P1hiAt C.ntAtlas where
  onto := T.chartsOnto
  disc := nt_discsInCharts C
  avoid := (p1hi_glue_avoid C.hG).1
  neck := (p1hi_glue_avoid C.hG).2
  node2 j := C.fold_node j

lemma NTOCReg.jcReg {d : ℝ} {W : T.X.S → S2} (h : NTOCReg d W) : P1jcReg T.X 3 d W :=
  ⟨h.continuous, fun p hp x hx => h.nodal x ⟨p, hp, hx⟩,
    fun x hx => h.regular x fun ⟨p, hp, hxp⟩ => hx p hp hxp⟩

include C in
/-- The centre has the regularity of the objects. -/
theorem p1hi_reg_centre (hstd : NTOCStd c) : NTOCReg (C.δ 0) c.fold := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_reg C p1NLoc hstd (C.hδ 0)
  have h1 := h id contMDiff_id 0 0 isContSection_zero (fun _ _ _ => rfl) isRep_zero
    (by simpa using hr)
  have e : (fun y => id (ntExp c p1NLoc (0 : Section E2 T.X) y)) = c.fold := funext fun y =>
    p1NLocEx_zero (c.fold y)
  rwa [e] at h1

/-- **Maps on a tree of spheres in the image of `ex` at the centre `c`**: a map `W` of class
`(3, δ₀)` with matching values at the nodes, `W(y) ≠ -c(u(y))` for all `y`, equal to the centre `u`
at the stabilization points, is `ex_u(η_x)` for a point `x` of `E_c`. -/
theorem p1hi_tree (hstd : NTOCStd c) {W : T.X.S → S2} (hr : NTOCReg (C.δ 0) W)
    (hw : ∀ y, W y ∈ p1NLocImg (c.fold y)) (h1 : ∀ l, W (C.σ l) = c.fold (C.σ l)) :
    ∃ x : (ntEuSc C) 0, ∀ y, p1NLoc.ex ⟨c.fold y, ntocEta C x y⟩ = W y := by
  obtain ⟨ξ, v, hc, hm, hrep, hex, hz⟩ := p1hi_represent C.δ C.h0 C.hmono (p1hi_at_tree C)
    (p1hi_reg_centre C hstd).jcReg hr.jcReg hw (fun x y h => c.fold_matching h) hr.matching
  have hv : v ∈ ntEu C := (mem_ntEu_iff C).2 ⟨ξ, hc, hm, hrep, fun l => hz _ (h1 l)⟩
  have hs := ntocEta_spec C ⟨v, hv⟩
  refine ⟨⟨v, hv⟩, fun y => ?_⟩
  rw [p1n_rep_unique C.δ C.h0 C.hmono c.contMDiff_fold.continuous C.ntAtlas hs.1 hs.2.2.1 hc hrep]
  exact hex y

end Tree

end GWMemoir
