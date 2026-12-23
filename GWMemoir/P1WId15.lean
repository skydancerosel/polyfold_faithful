import GWMemoir.P1WId14

/-!
# The class `(2, δ₀)` of the memoir on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8).

* **`P1WiClass X u δ ξ`**: the forms of class `(2, δ)` along `u` on a noded surface `X`: `ξ` is
  anti-linear for `j` and `J` and of class `H²` near the points which are not nodal, and of class
  `H^{2,δ}` in holomorphic polar coordinates at the nodal points; the representative is the
  continuous one off the nodal points, and it is `0` at the nodal points;
* `p1wi_base_of_stable`: the map of a stable map with components `c` is of the class `P1WiBase`;
* **`p1wi_class_iff`**: on a surface with components `c`, `P1WiClass` is `P1WiOn` with the value `0`
  at the nodal points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-- **The forms of class `(2, δ)` along `u`** (memoir p. 7): anti-linear, `H²_loc` and continuous
off the nodal points, of class `(2, δ)` at the nodal points, with the value `0` there. -/
structure P1WiClass {m : ℕ} (X : NodalSurface m) (u : X.S → S2) (δ : ℝ) (ξ : Form E2 X) :
    Prop where
  anti : ∀ x ∉ X.nodalPts, ξ x ∈ X.antiLinearForms jStd (u x) x
  reg : ∀ x ∉ X.nodalPts, X.IsFormHlocNear 2 u ξ x
  cont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt u x ξ) x
  node : ∀ x ∈ X.nodalPts, X.IsFormClassNear 2 δ u ξ x
  zero : ∀ x ∈ X.nodalPts, ξ x = 0

/-- **A larger cut-off** at the end: if `β(s - s₀) f` has weak derivatives in the weighted
`L²`-spaces and `f` is continuous for `s ≥ s₁`, then `β(s - s₁) f` is an element of `H^{k,δ}`. -/
theorem p1wi_H_recut {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ × ℝ → ℝ} {s₀ s₁ : ℝ} (hs : s₀ + 1 ≤ s₁)
    (h : MemH k δ fun p => β (p.1 - s₀) * f p) (hc : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContinuousAt f p)
    (hp : ∀ s t, s₁ ≤ s → f (s, t + 1) = f (s, t)) : P1WiH k δ fun p => β (p.1 - s₁) * f p := by
  obtain ⟨g, hg, hgw⟩ := h 0 0 (Nat.zero_le _)
  have hL : MemLp g 2 cyl := memLp_of_weighted hδ hgw
  have hFg : ∀ φ, IsTest φ → ∫ x, β (x.1 - s₀) * f x * φ x ∂cyl = ∫ x, g x * φ x ∂cyl :=
    fun φ hφ => by have := hg φ hφ; simpa [pD] using this
  have h1 : P1WiH k δ g := p1wi_H_of hδ hL fun a b hab => by
    obtain ⟨gab, h1, h2⟩ := h a b hab
    exact ⟨gab, fun φ hφ => by rw [← hFg _ (hφ.pD a b)]; exact h1 φ hφ, h2⟩
  have h2 := (h1.cut s₁).memH
  have hsm : SmPer (fun x : ℝ × ℝ => β (x.1 - s₁)) :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const), fun _ _ => rfl⟩
  have h3 : ∀ φ, IsTest φ → ∫ x, β (x.1 - s₁) * f x * φ x ∂cyl =
      ∫ x, β (x.1 - s₁) * g x * φ x ∂cyl := fun φ hφ => by
    calc ∫ x, β (x.1 - s₁) * f x * φ x ∂cyl
        = ∫ x, β (x.1 - s₀) * f x * (β (x.1 - s₁) * φ x) ∂cyl := by
          congr 1; funext x
          linear_combination (-φ x) * p1wi_beta_mul (x := x.1) hs (f x)
      _ = ∫ x, g x * (β (x.1 - s₁) * φ x) ∂cyl := hFg _ (hφ.mul_smPer hsm)
      _ = _ := by congr 1; funext x; ring
  refine p1wi_H_of_cont hδ (p1wi_rd_cont hc le_rfl) (fun s t => ?_) fun a b hab => ?_
  · by_cases h : s₁ ≤ s
    · simp only [hp s t h]
    · push Not at h
      simp only [Real.smoothTransition.zero_of_nonpos (show s - s₁ ≤ 0 by linarith), zero_mul]
  · obtain ⟨gab, h4, h5⟩ := h2 a b hab
    exact ⟨gab, fun φ hφ => by rw [h3 _ (hφ.pD a b)]; exact h4 φ hφ, h5⟩

/-- The weight can be left out. -/
lemma p1wi_memH_zero {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ × ℝ → ℝ} (h : MemH k δ f) :
    MemH k 0 f := fun a b hab => by
  obtain ⟨g, hg, hw⟩ := h a b hab
  exact ⟨g, hg, by simpa [wt_zero] using memLp_of_weighted hδ hw⟩

section Comp

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {δ : ℝ} {ξ : Form E2 X}

/-- **A holomorphic chart at a nodal point** as a chart of the component. -/
structure P1WiPc (u : X.S → S2) (w : ι) (z : S2) (φ : OpenPartialHomeomorph X.S ℂ) (s₀ : ℝ) :
    Prop where
  hol : P1WiHol (p1wiCc (hC.cmp w) φ)
  src : z ∈ (p1wiCc (hC.cmp w) φ).source
  zero : p1wiCc (hC.cmp w) φ z = 0
  tgt : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ (p1wiCc (hC.cmp w) φ).target
  pol : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → c w (p1wiSg (p1wiCc (hC.cmp w) φ) p) = X.polar φ p
  chart : ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
    u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p)) ∈ (extChartAt 𝓘(ℝ, E2) (u (c w z))).source

include hJ in
theorem p1wi_pc_of {w : ι} {z : S2} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ (c w z))
    {s₀ : ℝ} (h : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target ∧
      u (X.polar φ p) ∈ (extChartAt 𝓘(ℝ, E2) (u (c w z))).source) : P1WiPc hC u w z φ s₀ := by
  have h2 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ (p1wiCc (hC.cmp w) φ).target := fun p hp =>
    p1wi_polar_range hC hφ (fun p hp => (h p hp).1) hp
  have h3 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → c w (p1wiSg (p1wiCc (hC.cmp w) φ) p) = X.polar φ p :=
    fun p hp => p1wiCc_symm _ (h2 p hp)
  exact ⟨p1wi_hol_ch _ (hJ w) (p1wi_holChart hφ), (p1wiCc_source _ _).2 hφ.1, hφ.2.1, h2, h3,
    fun p hp => by rw [h3 p hp]; exact (h p hp).2⟩

include hC hJ in
/-- There is a holomorphic chart at every nodal point. -/
theorem p1wi_exists_pc (hu : Continuous u) (w : ι) (z : S2) :
    ∃ φ s₀, X.IsHolChart φ (c w z) ∧ P1WiPc hC u w z φ s₀ ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
      expPolar p ∈ φ.target ∧ u (X.polar φ p) ∈ (extChartAt 𝓘(ℝ, E2) (u (c w z))).source := by
  obtain ⟨φ, hφ, hz, h0⟩ := p1so_exists_holChart X (c w z)
  have ht0 : (0 : ℂ) ∈ φ.target := by rw [← h0]; exact φ.map_source hz
  have hs0 : φ.symm 0 = c w z := by rw [← h0, φ.left_inv hz]
  have hc : ContinuousAt (fun w => u (φ.symm w)) 0 :=
    hu.continuousAt.comp (φ.continuousAt_symm ht0)
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ φ.target := φ.open_target.mem_nhds ht0
  obtain ⟨s₀, hs₀⟩ := areaR_exists_s_mem (h1.and (hc.preimage_mem_nhds (by
    rw [hs0]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u (c w z)))))
  have hh : X.IsHolChart φ (c w z) := hφ.isHolChart hz h0
  exact ⟨φ, s₀, hh, p1wi_pc_of hC hJ hh hs₀, hs₀⟩

variable {hC}

/-- The map in the chart of the target is of class `H³` at the end. -/
lemma P1WiPc.mu {w : ι} {z : S2} {φ : OpenPartialHomeomorph X.S ℂ} {s₀ : ℝ}
    (P : P1WiPc hC u w z φ s₀) (hu : Continuous u) (hδ : 0 ≤ δ)
    (h : ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 δ fun p => β (p.1 - s₀) * ℓ (extChartAt 𝓘(ℝ, E2) (u (c w z))
      (u (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) (u (c w z)) (u (c w z)))) :
    P1WiMu (fun p => (u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p)) : E3)) (u (c w z)) := by
  set ψ := p1wiCc (hC.cmp w) φ with hψ
  set a := u (c w z)
  have huc : Continuous (u ∘ c w) := hu.comp (hC.cmp w).oe.continuous
  have ht0 : (0 : ℂ) ∈ ψ.target := by rw [← P.zero]; exact ψ.map_source P.src
  have hs0 : ψ.symm 0 = z := by rw [← P.zero, ψ.left_inv P.src]
  have hsc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt (p1wiSg ψ) p := fun p hp =>
    (ψ.continuousAt_symm (P.tgt p hp)).comp p1wi_contDiff_expPolar.continuous.continuousAt
  have h1 : P1WiMu (fun p => extChartAt 𝓘(ℝ, E2) a (u (c w (p1wiSg ψ p))))
      (extChartAt 𝓘(ℝ, E2) a a) := by
    constructor
    · intro U hU
      refine areaR_exists_s_mem (U := {v | extChartAt 𝓘(ℝ, E2) a (u (c w (ψ.symm v))) ∈ U}) ?_
      have h2 : ContinuousAt (fun v => u (c w (ψ.symm v))) 0 :=
        huc.continuousAt.comp (ψ.continuousAt_symm ht0)
      have h3 : u (c w (ψ.symm 0)) = a := by rw [hs0]
      have h4 : ContinuousAt (extChartAt 𝓘(ℝ, E2) a) (u (c w (ψ.symm 0))) := by
        rw [h3]; exact continuousAt_extChartAt a
      refine (h4.comp (f := fun v => u (c w (ψ.symm v))) h2).preimage_mem_nhds ?_
      simpa only [Function.comp_apply, h3] using hU
    · refine p1wi_end_of le_rfl (s₀ := s₀) (fun p hp => ?_) (fun s t _ => ?_) fun ℓ => ?_
      · refine ContinuousAt.sub ?_ continuousAt_const
        exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) a)
          (continuousAt_extChartAt' (P.chart p hp)) (huc.continuousAt.comp (hsc p hp))
      · simp only [(p1wi_sg_per ψ s t).1]
      · refine memH_congr (p1wi_memH_zero hδ (h ℓ)) (Eventually.of_forall fun p => ?_)
        by_cases hp : s₀ ≤ p.1
        · exact congrArg (fun x => β (p.1 - s₀) * ℓ (extChartAt 𝓘(ℝ, E2) a (u x) -
            extChartAt 𝓘(ℝ, E2) a a)) (P.pol p hp).symm
        · push Not at hp
          simp only [Real.smoothTransition.zero_of_nonpos (show p.1 - s₀ ≤ 0 by linarith), zero_mul]
  have h2 := h1.comp (T := s2Inc a) (Eventually.of_forall fun y => (contDiff_s2Inc a).contDiffAt)
  have h3 : s2Inc a (extChartAt 𝓘(ℝ, E2) a a) = (a : E3) := by
    rw [s2Inc, extChartAt_to_inv]
  rw [h3] at h2
  refine ⟨fun U hU => ?_, h2.cls.congr (s₁ := s₀) fun p hp => ?_⟩
  · obtain ⟨s, hs⟩ := h2.lim U hU
    refine ⟨max s s₀, fun p hp => ?_⟩
    have h4 := hs p ((le_max_left _ _).trans hp)
    simp only [s2Inc] at h4
    rwa [(extChartAt 𝓘(ℝ, E2) a).left_inv (P.chart p ((le_max_right _ _).trans hp))] at h4
  · simp only [s2Inc]
    rw [(extChartAt 𝓘(ℝ, E2) a).left_inv (P.chart p hp)]

variable (hC)

include hC hJ in
/-- **The map of a stable map is of the class of the calculus.** -/
theorem p1wi_base_of (hu : Continuous u) (hδ : 0 ≤ δ)
    (hn : ∀ x ∈ X.nodalPts, X.IsClassNear (E := E2) 3 δ u x)
    (hr : ∀ x ∉ X.nodalPts, X.IsHlocNear (E := E2) 3 u x) : P1WiBase c u := by
  refine ⟨hu, fun w z hz => p1wi_U_of_isHlocNear (hu.comp (hC.cmp w).oe.continuous)
    ((hC.cmp w).hloc 3 (hr _ hz)), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨φ, hφ, s₀, h1, h2⟩ := hn _ hz
  have P := p1wi_pc_of hC hJ hφ h1
  exact p1wi_mu_change (f := fun y => (u (c w y) : E3)) P.hol hψ P.src hs P.zero h0
    (continuous_subtype_val.comp (hu.comp (hC.cmp w).oe.continuous)).continuousAt (P.mu hu hδ h2)

theorem p1wi_base_of_stable {d : ℝ} (hd : 0 ≤ d) {α : StableMap omS2 m 3 d} {c : ι → S2 → α.dom.S}
    (hC : P1WiComps c) (hJ : ∀ w z, α.dom.j.J (c w z) = jStdMap z) : P1WiBase c α.u :=
  p1wi_base_of hC hJ α.continuous hd (fun x hx => by
      obtain ⟨q, hq, h⟩ := hx
      exact α.nodal q hq x h)
    fun x hx => α.regular x fun q hq h => hx ⟨q, hq, h⟩

include hC hJ in
/-- **On a surface with components the class of the memoir is the class of the calculus.** -/
theorem p1wi_class_iff (hB : P1WiBase c u) (hδ : 0 ≤ δ) :
    P1WiClass X u δ ξ ↔ P1WiOn c u δ ξ ∧ ∀ x ∈ X.nodalPts, ξ x = 0 := by
  have hcu : ∀ w, Continuous (u ∘ c w) := fun w => hB.cont.comp (hC.cmp w).oe.continuous
  have hreg : ∀ w z, c w z ∉ X.nodalPts → ((P1WiF (u ∘ c w) (fun y => ξ (c w y)) z ∧
      ∀ᶠ x in 𝓝 z, ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) x) ↔
      (∀ᶠ x in 𝓝 z, ContinuousAt (formAt u (c w x) ξ) (c w x)) ∧
        X.IsFormHlocNear 2 u ξ (c w z)) := fun w z hz => by
    rw [(hC.cmp w).formHloc]
    refine (p1wi_F_iff (ξ := fun y => ξ (c w y)) (Eventually.of_forall fun x =>
      (hcu w).continuousAt) (hB.reg w z hz)).trans (and_congr_left fun _ => ?_)
    exact eventually_congr (Eventually.of_forall fun x => ((hC.cmp w).formAt_cont).symm)
  have hanti : ∀ w z, ξ (c w z) ∈ X.antiLinearForms jStd (u (c w z)) (c w z) ↔
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)) := fun w z => by
    rw [NodalSurface.mem_antiLinearForms, hJ]
    exact ⟨fun h => ContinuousLinearMap.ext h, fun h v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h⟩
  -- the readings
  have hT : ∀ w z, c w z ∈ X.nodalPts → ∀ φ s₀, P1WiPc hC u w z φ s₀ →
      P1WiMu (fun p => p1wiT1 (u (c w z)) (u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p))))
        (p1wiT1 (u (c w z)) (u (c w z))) ∧
      P1WiMu (fun p => p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z))
        (retr (u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p)) : E3))))
        (p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr (u (c w z) : E3)))) :=
    fun w z hz φ s₀ P => by
      have h1 := hB.node w z hz _ P.hol P.src P.zero
      exact ⟨h1.comp (p1wiT1_smooth (mem_extChartAt_source _)), h1.comp
        (T := fun e => p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr e)))
        ((p1wi_chart_retr (mem_extChartAt_source _)).mono fun e he =>
          (contDiff_p1wiT2 _).contDiffAt.comp e he)⟩
  constructor
  · intro h
    have hon : ∀ w z, c w z ∉ X.nodalPts → P1WiF (u ∘ c w) (fun y => ξ (c w y)) z ∧
        ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z := fun w z hz => by
      have h1 := (hreg w z hz).2 ⟨(p1wi_near hC hz).mono fun y hy => h.cont _ hy, h.reg _ hz⟩
      exact ⟨h1.1, h1.2.self_of_nhds⟩
    refine ⟨⟨fun w z hz => (hanti w z).1 (h.anti _ hz), hon, fun w z hz ψ hψ hs h0 => ?_⟩, h.zero⟩
    obtain ⟨φ, hφ, s₀, h1, h2⟩ := h.node _ hz
    have P := p1wi_pc_of hC hJ hφ h1
    refine p1wi_node_change P.hol hψ P.src hs P.zero h0 (hcu w).continuousAt
      (hB.node w z hz _ P.hol P.src P.zero)
      ((p1wi_near_nodal hC w z).mono fun y hy => (hanti w y).1 (h.anti _ hy)) ?_
    obtain ⟨s₁, hs₁⟩ := p1wi_sg_near P.src P.zero (p1wi_near_nodal hC w z)
    set ψ₀ := p1wiCc (hC.cmp w) φ with hψ₀
    set s₂ := max s₁ (s₀ + 1) with hs₂
    have h12 : s₁ ≤ s₂ := le_max_left _ _
    have h02 : s₀ + 1 ≤ s₂ := le_max_right _ _
    -- the reading is continuous for large `s`
    have hRc : ∀ p : ℝ × ℝ, s₂ ≤ p.1 →
        ContinuousAt (p1wiRd ψ₀ (u ∘ c w) fun y => ξ (c w y)) p := fun p hp => by
      have h3 := P.tgt p (by linarith)
      have h4 := (hon w _ (hs₁ p (h12.trans hp)).2).2
      have h5 : ContinuousAt (p1wiSg ψ₀) p :=
        (ψ₀.continuousAt_symm h3).comp p1wi_contDiff_expPolar.continuous.continuousAt
      exact (ContinuousAt.comp (g := p1wiHF (u ∘ c w) fun y => ξ (c w y)) (f := p1wiSg ψ₀) h4
        h5).clm_apply (p1wi_sg_smooth P.hol h3).2.self_of_nhds.continuousAt
    -- the reading in the chart of the target
    let G : ℝ × ℝ → E2 := fun p => p1wiT1 (u (c w z)) (u (c w (p1wiSg ψ₀ p)))
      (p1wiRd ψ₀ (u ∘ c w) (fun y => ξ (c w y)) p)
    have hG : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → X.formInPolar u ξ φ (c w z) p = G p := fun p hp =>
      p1wi_polar_T1 (hC.cmp w) P.hol (c w z) (P.tgt p hp) (P.chart p hp)
    have hGc : ∀ p : ℝ × ℝ, s₂ ≤ p.1 → ContinuousAt G p := fun p hp => by
      have h3 := P.tgt p (by linarith)
      have h5 : ContinuousAt (p1wiSg ψ₀) p :=
        (ψ₀.continuousAt_symm h3).comp p1wi_contDiff_expPolar.continuous.continuousAt
      have h6 : ContinuousAt (fun p => (u (c w (p1wiSg ψ₀ p)) : E3)) p :=
        continuous_subtype_val.continuousAt.comp ((hcu w).continuousAt.comp h5)
      have h7 : ContinuousAt (p1wiT1 (u (c w z))) (u (c w (p1wiSg ψ₀ p)) : E3) :=
        (p1wiT1_smooth (P.chart p (by linarith))).self_of_nhds.continuousAt
      exact (ContinuousAt.comp (g := p1wiT1 (u (c w z)))
        (f := fun p => (u (c w (p1wiSg ψ₀ p)) : E3)) h7 h6).clm_apply (hRc p hp)
    have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
      simp only [G, (p1wi_sg_per ψ₀ s t).1, p1wi_rd_per']
    have h4 : P1WiEnd 2 δ G := by
      refine p1wi_end_of hδ hGc (fun s t _ => hGp s t) fun ℓ => ?_
      refine (p1wi_H_recut hδ h02 (f := fun p => ℓ (G p)) (memH_congr (h2 ℓ)
        (Eventually.of_forall fun p => ?_)) (fun p hp => ℓ.continuous.continuousAt.comp (hGc p hp))
        fun s t _ => congrArg ℓ (hGp s t)).memH
      by_cases hp : s₀ ≤ p.1
      · exact congrArg (fun x => β (p.1 - s₀) * ℓ x) (hG p hp)
      · push Not at hp
        simp only [Real.smoothTransition.zero_of_nonpos (show p.1 - s₀ ≤ 0 by linarith), zero_mul]
    refine ((hT w z hz φ s₀ P).2.bilin h4 (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3))).congr
      (s₁ := s₀) fun p hp => ?_
    rw [← hG p hp, p1wi_polar_T2 (hC.cmp w) P.hol (c w z) (P.tgt p hp) (P.chart p hp), retr_coe]
    rfl
  · rintro ⟨h, hz0⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hz0⟩
    · obtain ⟨w, z, rfl⟩ := hC.surj x
      exact (hanti w z).2 (h.anti w z hx)
    · obtain ⟨w, z, rfl⟩ := hC.surj x
      exact ((hreg w z hx).1 ⟨(h.reg w z hx).1, (p1wi_near hC hx).mono fun y hy =>
        (h.reg w y hy).2⟩).2
    · obtain ⟨w, z, rfl⟩ := hC.surj x
      exact ((hreg w z hx).1 ⟨(h.reg w z hx).1, (p1wi_near hC hx).mono fun y hy =>
        (h.reg w y hy).2⟩).1.self_of_nhds
    · obtain ⟨w, z, rfl⟩ := hC.surj x
      obtain ⟨φ, s₀, hφ, P, hs₀⟩ := p1wi_exists_pc hC hJ hB.cont w z
      have h1 := h.node w z hx _ P.hol P.src P.zero
      have h2 := (hT w z hx φ s₀ P).1.bilin h1 (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))
      obtain ⟨s₁, -, -, h3⟩ := h2
      refine ⟨φ, hφ, max s₀ s₁, fun p hp => hs₀ p ((le_max_left _ _).trans hp), fun ℓ => ?_⟩
      refine ((h3 (max s₀ s₁) (le_max_right _ _) ℓ).congr' fun p => ?_).memH
      by_cases hp : max s₀ s₁ ≤ p.1
      · rw [p1wi_polar_T1 (hC.cmp w) P.hol (c w z) (P.tgt p ((le_max_left _ _).trans hp))
          (P.chart p ((le_max_left _ _).trans hp))]
        rfl
      · push Not at hp
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

end Comp

end GWMemoir
