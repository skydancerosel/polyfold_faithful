import GWMemoir.P1WId12

/-!
# From forms to block representatives; the classes of the memoir

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(pp. 66–67).

* `p1wi_H_glue`: a function on `s ≥ s₀` which is locally of class `2` and of class `H^{2,δ}` for
  large `s` gives an element of `H^{2,δ}`;
* **`p1wi_rep_of_on`**: every form of class `(2, δ₀)` along `u` has block representatives.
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

/-! ## 1. Gluing the local class and the class at the end -/

lemma p1wi_beta_smooth (a : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (p.1 - a) :=
  Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)

/-- **The local class and the class at the end** give an element of `H^{2,δ}`. -/
theorem p1wi_H_glue {F : ℝ × ℝ → ℝ} {s₀ δ : ℝ} (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → SobInvAt saGL 2 F p)
    (hp : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t)) (he : P1WiEnd 2 δ F) :
    P1WiH 2 δ fun p => β (p.1 - s₀) * F p := by
  have hδ := he.nonneg
  obtain ⟨s₁, -, -, h3⟩ := he
  set s := max s₁ (s₀ + 1) with hs
  have hs1 : s₁ ≤ s := le_max_left _ _
  have hs0 : s₀ + 1 ≤ s := le_max_right _ _
  have h4 := h3 s hs1 (ContinuousLinearMap.id ℝ ℝ)
  set G : ℝ × ℝ → ℝ := fun p => (β (p.1 - s₀) - β (p.1 - s)) * F p with hG
  have h5 : P1WiH 2 δ G := by
    have h6 := gwIsoIL_good_per (k := 2) (F := G) (a := s₀) (b := s + 1) (fun a t n => ?_)
      (fun x hx => ?_) (fun z => ?_) hδ
    · exact ⟨hδ, h6⟩
    · simp only [hG]
      by_cases ha : s₀ ≤ a
      · have hper : Function.Periodic (fun t => F (a, t)) 1 := fun t => hp a t ha
        have h7 := hper.int_mul n t
        rw [mul_one] at h7
        have h7 : F (a, t + n) = F (a, t) := h7
        rw [h7]
      · push Not at ha
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul, zero_mul]
    · simp only [hG]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
      · rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
    · by_cases hz : s₀ ≤ z.1
      · exact p1wi_mul (p1wi_smooth (Eventually.of_forall fun p =>
          ((p1wi_beta_smooth s₀).sub (p1wi_beta_smooth s)).contDiffAt)) (hc z hz)
      · push Not at hz
        refine (sobInvAt_const saGL (0 : ℝ) z).congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hz)] with q hq
        have hq : q.1 < s₀ := hq
        simp only [hG]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
  refine (h5.add h4).congr' fun p => ?_
  simp only [hG, ContinuousLinearMap.id_apply]; ring

/-! ## 2. Representatives -/

section Main

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hC hJ in
/-- The representative of a form of class `(2, δ)` in a neck. -/
theorem p1wi_neck_rep (hB : P1WiBase c u) (hA : P1WiAtl A) {σ : ℝ} {ξ : Form E2 X}
    (hξ : P1WiOn c u σ ξ) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    P1WiH 2 σ (formNeckRep A j k ξ) := by
  obtain ⟨w, z, hz⟩ := hC.surj (A.node j)
  obtain ⟨hψ, hzs, hz0, hd⟩ := p1wi_neck_data hC hJ hz
  set ψ := p1wiPs hC A j w with hψd
  have hnod : c w z ∈ X.nodalPts := by rw [hz]; exact A.node_nodal j
  have hEq : ∀ p : ℝ × ℝ, expPolar p ∈ ψ.target →
      u (c w (p1wiSg ψ p)) ∈ (extChartAt 𝓘(ℝ, E2) (u (A.node j))).source →
      crdL k (p1wiT1 (u (A.node j)) (u (c w (p1wiSg ψ p)))
        (p1wiRd ψ (u ∘ c w) (fun y => ξ (c w y)) p)) =
        crdL k (X.formInPolar u ξ (A.hol j) (A.node j) p) := fun p h1 h2 => by
    rw [p1wi_polar_T1 (hC.cmp w) hψ (A.node j) h1 h2]
  rw [hz] at hd
  refine p1wi_H_glue (F := fun p => crdL k (X.formInPolar u ξ (A.hol j) (A.node j) p))
    (fun p hp => ?_) (fun s t hs => ?_) ?_
  · obtain ⟨h2, h3, h4⟩ := hd p hp
    have hn : c w (p1wiSg ψ p) ∉ X.nodalPts := by rw [h3]; exact hA.pol j p hp
    have h5 := p1wi_sg_class (f := fun y => (u (c w y) : E3)) hψ h2 (hB.reg w _ hn)
    have h6 := p1wi_sg_class hψ h2 (hξ.reg w _ hn).1
    have h7 : SobInvAt saGL 2 (p1wiRd ψ (u ∘ c w) fun y => ξ (c w y)) p :=
      p1wi_bilin (ContinuousLinearMap.apply ℝ E3 (E := E3)) (p1wi_smooth (k := 3)
        (p1wi_sg_smooth hψ h2).2) h6
    have h8 := p1wi_bilin (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))
      (p1wi_comp h5 (T := p1wiT1 (u (A.node j))) (p1wiT1_smooth h4)) h7
    refine (gwIsoIR_sobInvAt_clm h8 (crdL k)).congr ?_
    have hsc : ContinuousAt (fun q => u (c w (p1wiSg ψ q))) p :=
      (hB.cont.comp (hC.cmp w).oe.continuous).continuousAt.comp
        ((hψ.smooth_symm _ h2).continuousAt.comp
          p1wi_contDiff_expPolar.continuous.continuousAt)
    filter_upwards [p1wi_contDiff_expPolar.continuous.continuousAt.preimage_mem_nhds
      (ψ.open_target.mem_nhds h2), hsc.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds h4)] with q hq hq'
    exact hEq q hq hq'
  · obtain ⟨h2, h3, h4⟩ := hd (s, t) hs
    obtain ⟨h2', h3', h4'⟩ := hd (s, t + 1) hs
    rw [← hEq _ h2 h4, ← hEq _ h2' h4', p1wi_rd_per', (p1wi_sg_per ψ s t).1]
  · have h1 := hB.node w z hnod _ hψ hzs hz0
    have h2 := h1.comp (T := p1wiT1 (u (c w z))) (p1wiT1_smooth (mem_extChartAt_source _))
    refine ((h2.bilin (hξ.node w z hnod ψ hψ hzs hz0)
      (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))).clm (crdL k)).congr (s₁ := A.s0 j) fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := hd p hp
    rw [← hEq p h2 h4, ← hz]
    rfl

include hC hJ in
/-- **Every form of class `(2, δ₀)` has block representatives.** -/
theorem p1wi_rep_of_on (hB : P1WiBase c u) (hA : P1WiAtl A) {ξ : Form E2 X}
    (hξ : P1WiOn c u (δ 0) ξ) : ∃ v : (fibreBlocks A δ h0 hmono) 0, IsFormRep ξ v := by
  have h1 : ∀ e : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2),
      ∃ a : H 2 (Neck.δ_nonneg δ h0 hmono 0),
        (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A e.1 e.2.1 e.2.2 ξ := fun e => by
    obtain ⟨w, z, hz⟩ := hC.surj (A.center e.1)
    have hn : ∀ p ∈ sobInv_K, c w (p1wiDi z (A.ε e.1) p) ∉ X.nodalPts := fun p hp => by
      rw [← hC.disc, hz]; exact hA.disc e.1 p hp
    exact p1wi_disc_rep hC hz (hA.src e.1) (fun p hp => hB.reg w _ (hn p hp))
      (fun p hp => (hξ.reg w _ (hn p hp)).1) _ _ _
  have h2 : ∀ e : Fin A.nn × Fin (Module.finrank ℝ E2),
      ∃ a : H 2 (Neck.δ_nonneg δ h0 hmono 0),
        (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] formNeckRep A e.1 e.2 ξ := fun e =>
    (p1wi_neck_rep hC hJ hB hA hξ e.1 e.2).choose_spec
  choose a ha using h1
  choose b hb using h2
  exact ⟨(a, b), fun i d k => ha (i, d, k), fun j k => hb (j, k)⟩

end Main

end GWMemoir
