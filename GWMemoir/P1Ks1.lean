import GWMemoir.P1WId24
import GWMemoir.P1Jc5

/-!
# The `(0,1)`-forms of class `(2, δ)` for an almost complex structure `J` on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.3 (pp. 3–8), for the
target `(S², J)`.

* **`P1ksClass J X u δ ξ`**: the forms of class `(2, δ)` along `u` for `J`: the definition of
  `GWMemoir.P1WiClass` with `J` in place of `jStd` (`p1ks_class_jStd`);
* `P1ksReg`: its conditions other than the anti-linearity; they do not contain `J`;
* **`p1ks_reg_map`**: for a smooth map `g : S² → S²` the form `dg ∘ ξ` along `g ∘ u` satisfies the
  conditions `P1ksReg` if `ξ` does along `u`; the surface consists of spheres;
* **`P1ksClass.iso`**: isomorphisms of stable maps preserve the class, for every `J`.

In `GWMemoir.P1Ks2` this gives `p1ks_class_post`: for a biholomorphic map
`ψ : (S², jStd) → (S², J)`, `ξ` is of class `(2, δ₀)` along `u` for `jStd` if and only if `dψ ∘ ξ`
is along `ψ ∘ u` for `J`.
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

/-! ## 1. The class -/

/-- **The forms of class `(2, δ)` along `u` for `J`** (memoir p. 7): anti-linear for `j` and `J`,
`H²_loc` and continuous off the nodal points, of class `(2, δ)` at the nodal points, with the value
`0` there. -/
structure P1ksClass (J : AlmostComplexStructure E2 S2) {m : ℕ} (X : NodalSurface m) (u : X.S → S2)
    (δ : ℝ) (ξ : Form E2 X) : Prop where
  anti : ∀ x ∉ X.nodalPts, ξ x ∈ X.antiLinearForms J (u x) x
  reg : ∀ x ∉ X.nodalPts, X.IsFormHlocNear 2 u ξ x
  cont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt u x ξ) x
  node : ∀ x ∈ X.nodalPts, X.IsFormClassNear 2 δ u ξ x
  zero : ∀ x ∈ X.nodalPts, ξ x = 0

/-- **The conditions of the class `(2, δ)` which do not contain `J`.** -/
structure P1ksReg {m : ℕ} (X : NodalSurface m) (u : X.S → S2) (δ : ℝ) (ξ : Form E2 X) : Prop where
  reg : ∀ x ∉ X.nodalPts, X.IsFormHlocNear 2 u ξ x
  cont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt u x ξ) x
  node : ∀ x ∈ X.nodalPts, X.IsFormClassNear 2 δ u ξ x
  zero : ∀ x ∈ X.nodalPts, ξ x = 0

section Basic

variable {J : AlmostComplexStructure E2 S2} {m : ℕ} {X Y : NodalSurface m} {u : X.S → S2} {δ : ℝ}
  {ξ : Form E2 X}

/-- For `jStd` the class is `P1WiClass`. -/
theorem p1ks_class_jStd : P1ksClass jStd X u δ ξ ↔ P1WiClass X u δ ξ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
    fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩

theorem p1ks_class_iff : P1ksClass J X u δ ξ ↔
    (∀ x ∉ X.nodalPts, ξ x ∈ X.antiLinearForms J (u x) x) ∧ P1ksReg X u δ ξ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩, fun h => ⟨h.1, h.2.reg, h.2.cont, h.2.node,
    h.2.zero⟩⟩

variable (f : X.Iso Y) {v : Y.S → S2} {ζ : Form E2 Y}

/-- **The pull-back `ξ ∘ Tf`** satisfies the conditions `P1ksReg`. -/
theorem P1ksReg.pull (hv : Continuous v) (h : P1ksReg Y v δ ζ) :
    P1ksReg X (v ∘ f.φ) δ (f.pullbackForm ζ) := by
  have hn : ∀ x ∉ X.nodalPts, f.φ x ∉ Y.nodalPts := fun x hx h => hx ((p1wi_nodal_iso f x).1 h)
  have hvf : Continuous (v ∘ f.φ) := hv.comp f.φ.continuous
  have hS : ∀ x ∉ X.nodalPts, SobInvHloc 2 (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x := by
    intro x hx
    refine p1wi_formHloc_iso f ((p1wi_formHloc_iff hv.continuousAt ?_).1 (h.reg _ (hn x hx)))
    refine p1wi_formAt_near hv ?_
    filter_upwards [Y.finite_nodalPts.isClosed.isOpen_compl.mem_nhds (hn x hx)] with y hy
    exact h.cont y hy
  have hcont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x :=
    fun x hx => (hS x hx).continuousAt
  refine ⟨fun x hx => ?_, hcont,
    fun x hx => p1wi_formNear_iso f (h.node _ ((p1wi_nodal_iso f x).2 hx)), fun x hx => ?_⟩
  · refine (p1wi_formHloc_iff hvf.continuousAt ?_).2 (hS x hx)
    refine p1wi_formAt_near hvf ?_
    filter_upwards [X.finite_nodalPts.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hcont y hy
  · change (ζ (f.φ x)).comp (f.T x) = 0
    rw [h.zero _ ((p1wi_nodal_iso f x).2 hx), ContinuousLinearMap.zero_comp]

/-- **The pull-back `ξ ∘ Tf` of a form of class `(2, δ)` for `J`** is of class `(2, δ)` for `J`. -/
theorem P1ksClass.pull (hv : Continuous v) (h : P1ksClass J Y v δ ζ) :
    P1ksClass J X (v ∘ f.φ) δ (f.pullbackForm ζ) :=
  p1ks_class_iff.2 ⟨fun x hx => f.pullbackForm_mem J
    (h.anti _ fun h => hx ((p1wi_nodal_iso f x).1 h)), (p1ks_class_iff.1 h).2.pull f hv⟩

end Basic

/-- **Isomorphisms of stable maps preserve the forms of class `(2, δ)` for `J`.** -/
theorem P1ksClass.iso {J : AlmostComplexStructure E2 S2} {m k : ℕ} {d δ : ℝ}
    {α α' : StableMap omS2 m k d} (f : α.Iso α') {ζ : Form E2 α.dom}
    (h : P1ksClass J α.dom α.u δ ζ) : P1ksClass J α'.dom α'.u δ (f.symm.φ.pullbackForm ζ) := by
  have h1 := h.pull f.symm.φ α.continuous
  have h2 : α.u ∘ f.symm.φ.φ = α'.u := funext fun y => f.symm.comm y
  rwa [h2] at h1

/-- Isomorphisms of stable maps preserve the conditions `P1ksReg`. -/
theorem P1ksReg.iso {m k : ℕ} {d δ : ℝ} {α α' : StableMap omS2 m k d} (f : α.Iso α')
    {ζ : Form E2 α.dom} (h : P1ksReg α.dom α.u δ ζ) :
    P1ksReg α'.dom α'.u δ (f.symm.φ.pullbackForm ζ) := by
  have h1 := h.pull f.symm.φ α.continuous
  have h2 : α.u ∘ f.symm.φ.φ = α'.u := funext fun y => f.symm.comm y
  rwa [h2] at h1

/-! ## 2. Composition with the derivative of a smooth map -/

section Map

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {δ : ℝ} {ξ : Form E2 X}

/-- **The derivative of a smooth map along `u`** is a family of class `3` with limits at the
nodes. -/
theorem p1ks_trs_d {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (hu : P1WiBase c u) :
    P1WiTrs c u (g ∘ u) fun y => p1jcD g (u y) := by
  refine ⟨fun w z hz => p1wi_L_smooth hg (hu.reg w z hz), fun w z hz => ?_⟩
  exact p1wi_LN_of (T := fun e => fderiv ℝ (fun e : E3 => (g (retr e) : E3)) e)
    (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0) (p1wi_d_smooth hg (u (c w z)))
    (Eventually.of_forall fun y => p1wi_hat_d hg (u (c w y)))

include hC hJ in
/-- The conditions off the nodal points on the components. -/
lemma p1ks_reg_iff (hB : P1WiBase c u) {w : ι} {z : S2} (hz : c w z ∉ X.nodalPts) :
    (P1WiF (u ∘ c w) (fun y => ξ (c w y)) z ∧
      ∀ᶠ x in 𝓝 z, ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) x) ↔
      (∀ᶠ x in 𝓝 z, ContinuousAt (formAt u (c w x) ξ) (c w x)) ∧
        X.IsFormHlocNear 2 u ξ (c w z) := by
  have hcu : Continuous (u ∘ c w) := hB.cont.comp (hC.cmp w).oe.continuous
  rw [(hC.cmp w).formHloc]
  refine (p1wi_F_iff (ξ := fun y => ξ (c w y)) (Eventually.of_forall fun x =>
    hcu.continuousAt) (hB.reg w z hz)).trans (and_congr_left fun _ => ?_)
  exact eventually_congr (Eventually.of_forall fun x => ((hC.cmp w).formAt_cont).symm)

include hC hJ in
/-- **`dg ∘ ξ` along `g ∘ u` satisfies the conditions `P1ksReg`** if `ξ` does along `u`, for a
smooth map `g : S² → S²`. -/
theorem p1ks_reg_map (hB : P1WiBase c u) (hδ : 0 ≤ δ) {g : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) (h : P1ksReg X u δ ξ) :
    P1ksReg X (g ∘ u) δ fun y => (p1jcD g (u y)).comp (ξ y) := by
  have hB' : P1WiBase c (g ∘ u) := hB.map hg
  have hL := p1ks_trs_d hg hB
  have hcu : ∀ w, Continuous (u ∘ c w) := fun w => hB.cont.comp (hC.cmp w).oe.continuous
  have hcu' : ∀ w, Continuous ((g ∘ u) ∘ c w) := fun w => hB'.cont.comp (hC.cmp w).oe.continuous
  -- off the nodal points
  have hon : ∀ w z, c w z ∉ X.nodalPts → P1WiR (u ∘ c w) (fun y => ξ (c w y)) z := fun w z hz => by
    have h1 := (p1ks_reg_iff hC hJ hB hz).2
      ⟨(p1wi_near hC hz).mono fun y hy => h.cont _ hy, h.reg _ hz⟩
    exact ⟨h1.1, h1.2.self_of_nhds⟩
  have hon' : ∀ w z, c w z ∉ X.nodalPts → P1WiR ((g ∘ u) ∘ c w)
      (fun y => (p1jcD g (u (c w y))).comp (ξ (c w y))) z := fun w z hz =>
    P1WiR.mul' (hL.reg w z hz) (hon w z hz)
  have hoff : ∀ w z, c w z ∉ X.nodalPts → _ := fun w z hz =>
    (p1ks_reg_iff hC hJ hB' (ξ := fun y => (p1jcD g (u y)).comp (ξ y)) hz).1
      ⟨(hon' w z hz).1, (p1wi_near hC hz).mono fun y hy => (hon' w y hy).2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, z, rfl⟩ := hC.surj x
    exact (hoff w z hx).2
  · obtain ⟨w, z, rfl⟩ := hC.surj x
    exact (hoff w z hx).1.self_of_nhds
  · obtain ⟨w, z, rfl⟩ := hC.surj x
    obtain ⟨φ, hφ, s₀, h1, h2⟩ := h.node _ hx
    have P := p1wi_pc_of hC hJ hφ h1
    set ψ₀ := p1wiCc (hC.cmp w) φ with hψ₀
    -- the reading of `ξ` in the coordinates of `ℝ³`
    obtain ⟨s₁, hs₁⟩ := p1wi_sg_near P.src P.zero (p1wi_near_nodal hC w z)
    set s₂ := max s₁ (s₀ + 1) with hs₂
    have h12 : s₁ ≤ s₂ := le_max_left _ _
    have h02 : s₀ + 1 ≤ s₂ := le_max_right _ _
    have hRc : ∀ p : ℝ × ℝ, s₂ ≤ p.1 →
        ContinuousAt (p1wiRd ψ₀ (u ∘ c w) fun y => ξ (c w y)) p := fun p hp => by
      have h3 := P.tgt p (by linarith)
      have h4 := (hon w _ (hs₁ p (h12.trans hp)).2).2
      have h5 : ContinuousAt (p1wiSg ψ₀) p :=
        (ψ₀.continuousAt_symm h3).comp p1wi_contDiff_expPolar.continuous.continuousAt
      exact (ContinuousAt.comp (g := p1wiHF (u ∘ c w) fun y => ξ (c w y)) (f := p1wiSg ψ₀) h4
        h5).clm_apply (p1wi_sg_smooth P.hol h3).2.self_of_nhds.continuousAt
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
    have hT2 : P1WiMu (fun p => p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z))
        (retr (u (c w (p1wiSg ψ₀ p)) : E3))))
        (p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr (u (c w z) : E3)))) :=
      (hB.node w z hx _ P.hol P.src P.zero).comp
        (T := fun e => p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr e)))
        ((p1wi_chart_retr (mem_extChartAt_source _)).mono fun e he =>
          (contDiff_p1wiT2 _).contDiffAt.comp e he)
    have h5 : P1WiEnd 2 δ (p1wiRd ψ₀ (u ∘ c w) fun y => ξ (c w y)) := by
      refine (hT2.bilin h4 (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3))).congr
        (s₁ := s₀) fun p hp => ?_
      rw [← hG p hp, p1wi_polar_T2 (hC.cmp w) P.hol (c w z) (P.tgt p hp) (P.chart p hp), retr_coe]
      rfl
    -- the reading of `dg ∘ ξ`
    have h6 : P1WiEnd 2 δ (p1wiRd ψ₀ ((g ∘ u) ∘ c w)
        fun y => (p1jcD g (u (c w y))).comp (ξ (c w y))) := by
      refine ((hL.node w z hx ψ₀ P.hol P.src P.zero).bilin h5
        (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))).congr (s₁ := 0) fun p _ => ?_
      exact (congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ₀ p)) (p1wi_HF_mul (u := u ∘ c w)
        (v := (g ∘ u) ∘ c w) (ξ := fun y => ξ (c w y)) (L := fun y => p1jcD g (u (c w y)))
        (p1wiSg ψ₀ p))).symm
    -- the chart of the target at `g(u(x))`
    obtain ⟨s₃, hs₃⟩ : ∃ s₃ : ℝ, ∀ p : ℝ × ℝ, s₃ ≤ p.1 → expPolar p ∈ φ.target ∧
        (g ∘ u) (X.polar φ p) ∈ (extChartAt 𝓘(ℝ, E2) ((g ∘ u) (c w z))).source := by
      have ht0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
      have hs0 : φ.symm 0 = c w z := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
      have hc : ContinuousAt (fun w => (g ∘ u) (φ.symm w)) 0 :=
        hB'.cont.continuousAt.comp (φ.continuousAt_symm ht0)
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ φ.target := φ.open_target.mem_nhds ht0
      exact areaR_exists_s_mem (h1.and (hc.preimage_mem_nhds (by
        rw [hs0]; exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) ((g ∘ u) (c w z)))))
    have P' := p1wi_pc_of hC hJ (u := g ∘ u) hφ hs₃
    have hT1 := (hB'.node w z hx _ P'.hol P'.src P'.zero).comp
      (p1wiT1_smooth (mem_extChartAt_source ((g ∘ u) (c w z))))
    obtain ⟨s₄, -, -, h7⟩ := hT1.bilin h6 (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))
    refine ⟨φ, hφ, max s₃ s₄, fun p hp => hs₃ p ((le_max_left _ _).trans hp), fun ℓ => ?_⟩
    refine ((h7 (max s₃ s₄) (le_max_right _ _) ℓ).congr' fun p => ?_).memH
    by_cases hp : max s₃ s₄ ≤ p.1
    · rw [p1wi_polar_T1 (hC.cmp w) P'.hol (c w z) (P'.tgt p ((le_max_left _ _).trans hp))
        (P'.chart p ((le_max_left _ _).trans hp))]
      rfl
    · push Not at hp
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · rw [h.zero x hx, ContinuousLinearMap.comp_zero]

end Map

end GWMemoir
