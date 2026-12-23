import GWMemoir.P1WId13

/-!
# The classes on `S²`: products and pull-back

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8).

* `P1WiR u ξ z`, `P1WiN δ u ξ z`: the class of a form along `u : S² → S²` at a regular point and
  at a nodal point `z`; `P1WiLN`: a family of linear maps with a limit of class `H³` at `z`;
* `P1WiR.mul`, `P1WiN.mul`: composition with families of linear maps of class `3`;
* `P1WiR.pull`, `P1WiN.pull`, `P1WiV.pull`: pull-back by holomorphic automorphisms;
* `p1wi_L_of`, `p1wi_LN_of`: families of linear maps given by smooth functions of maps of class `3`.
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

/-! ## 1. The classes at one point -/

/-- The form `ξ` along `u` is of class `2` at `z` and continuous there. -/
def P1WiR (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  P1WiF u ξ z ∧ ContinuousAt (p1wiHF u ξ) z

/-- The form `ξ` along `u` is of class `(2, δ)` at the nodal point `z`. -/
def P1WiN (δ : ℝ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source → ψ z = 0 →
    P1WiEnd 2 δ (p1wiRd ψ u ξ)

/-- The map `f` has at `z` a limit of class `H³`. -/
def P1WiV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : S2 → V) (z : S2) : Prop :=
  ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source → ψ z = 0 →
    P1WiMu (fun p => f (p1wiSg ψ p)) (f z)

/-- The family `L(y) : T_{u(y)} → T_{v(y)}` has at `z` a limit of class `H³`. -/
def P1WiLN (u v : S2 → S2) (L : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  P1WiV (fun y => p1wiHat (u y) (v y) (L y)) z

section Calc

variable {u v : S2 → S2} {ξ ζ : S2 → E2 →L[ℝ] E2} {L : S2 → E2 →L[ℝ] E2} {z : S2} {δ : ℝ}

lemma p1wi_HF_mul (y : S2) : p1wiHF v (fun y => (L y).comp (ξ y)) y =
    (p1wiHat (u y) (v y) (L y)).comp (p1wiHF u ξ y) := p1wiHat_comp _ _ _ _ _

theorem P1WiR.mul (hL : P1WiL u v L z) (hLc : ContinuousAt (fun y => p1wiHat (u y) (v y) (L y)) z)
    (h : P1WiR u ξ z) : P1WiR v (fun y => (L y).comp (ξ y)) z := by
  refine ⟨SobInvAt.congr (p1wi_clm32 hL h.1) (Eventually.of_forall fun a => ?_), ?_⟩
  · exact (p1wi_HF_mul _).symm
  · exact (hLc.clm_comp h.2).congr (Eventually.of_forall fun y => (p1wi_HF_mul y).symm)

theorem P1WiN.mul (hL : P1WiLN u v L z) (h : P1WiN δ u ξ z) :
    P1WiN δ v (fun y => (L y).comp (ξ y)) z := fun ψ hψ hz h0 => by
  refine ((hL ψ hψ hz h0).bilin (h ψ hψ hz h0) (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))).congr
    (s₁ := 0) fun p _ => ?_
  exact (congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wi_HF_mul (u := u) (v := v)
    (ξ := ξ) (L := L) (p1wiSg ψ p))).symm

theorem P1WiR.add (h : P1WiR u ξ z) (h' : P1WiR u ζ z) : P1WiR u (fun y => ξ y + ζ y) z := by
  have e : p1wiHF u (fun y => ξ y + ζ y) = fun x => p1wiHF u ξ x + p1wiHF u ζ x :=
    funext fun x => p1wiHat_add _ _ _ _
  refine ⟨?_, by rw [e]; exact h.2.add h'.2⟩
  change SobInvHloc 2 (p1wiHF u (fun y => ξ y + ζ y)) z
  rw [e]
  exact SobInvAt.add h.1 h'.1

theorem p1wi_R_zero : P1WiR u (fun _ => 0) z := by
  have e : p1wiHF u (fun _ => 0) = fun _ => 0 := funext fun x => by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [p1wiHF, p1wiHat_apply, zero_apply, map_zero, zero_apply]
  refine ⟨?_, by rw [e]; exact continuousAt_const⟩
  change SobInvHloc 2 (p1wiHF u (fun _ => 0)) z
  rw [e]
  exact sobInvAt_const _ _ _

theorem P1WiR.congr {u' : S2 → S2} (h : P1WiR u ξ z) (hu : u =ᶠ[𝓝 z] u') (hξ : ξ =ᶠ[𝓝 z] ζ) :
    P1WiR u' ζ z := by
  have e : p1wiHF u ξ =ᶠ[𝓝 z] p1wiHF u' ζ := by
    filter_upwards [hu, hξ] with y h1 h2
    rw [p1wiHF, p1wiHF, h1, h2]
  exact ⟨p1wi_hloc_congr h.1 e, h.2.congr e⟩

/-- Near `z`, the polar coordinates at `z` leave out `z`. -/
lemma p1wi_sg_near {ψ : OpenPartialHomeomorph S2 ℂ} (hz : z ∈ ψ.source) (h0 : ψ z = 0)
    {q : S2 → Prop} (hq : ∀ᶠ y in 𝓝[≠] z, q y) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ ψ.target ∧ q (p1wiSg ψ p) := by
  have ht0 : (0 : ℂ) ∈ ψ.target := by rw [← h0]; exact ψ.map_source hz
  have hs0 : ψ.symm 0 = z := by rw [← h0, ψ.left_inv hz]
  have hc : Tendsto ψ.symm (𝓝 0) (𝓝 z) := by
    have := (ψ.continuousAt_symm ht0).tendsto; rwa [hs0] at this
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ψ.target := ψ.open_target.mem_nhds ht0
  obtain ⟨s, hs⟩ := areaR_exists_s_mem
    (h1.and (hc.eventually (eventually_nhdsWithin_iff.1 hq)))
  refine ⟨s, fun p hp => ⟨(hs p hp).1, (hs p hp).2 fun h => p1wi_expPolar_ne p ?_⟩⟩
  have h1 : ψ.symm (expPolar p) = z := h
  rw [← ψ.right_inv (hs p hp).1, h1, h0]

theorem P1WiN.congr {u' : S2 → S2} (h : P1WiN δ u ξ z) (hu : ∀ᶠ y in 𝓝[≠] z, u y = u' y)
    (hξ : ∀ᶠ y in 𝓝[≠] z, ξ y = ζ y) : P1WiN δ u' ζ z := fun ψ hψ hz h0 => by
  obtain ⟨s, hs⟩ := p1wi_sg_near hz h0 (hu.and hξ)
  refine (h ψ hψ hz h0).congr (s₁ := s) fun p hp => ?_
  rw [p1wiRd, p1wiRd, p1wiHF, p1wiHF, (hs p hp).2.1, (hs p hp).2.2]

theorem p1wi_N_zero (hδ : 0 ≤ δ) : P1WiN δ u (fun _ => 0) z := fun ψ hψ hz h0 => by
  have e : p1wiRd ψ u (fun _ => 0) = fun _ => 0 := funext fun p => by
    rw [p1wiRd, p1wiHF, p1wiHat_apply, zero_apply, map_zero]
  rw [e]
  refine ⟨0, fun p _ => continuousAt_const, fun _ _ _ => rfl, fun s _ ℓ => ?_⟩
  exact (p1wi_H_zero hδ).congr' fun p => by rw [map_zero, mul_zero]

/-! ## 2. Families given by smooth functions of maps -/

theorem P1WiV.comp {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : S2 → V} (hf : P1WiV f z) {T : V → G}
    (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e) : P1WiV (fun y => T (f y)) z :=
  fun ψ hψ hz h0 => (hf ψ hψ hz h0).comp hT

theorem P1WiV.pair {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : S2 → V} {g : S2 → W}
    (hf : P1WiV f z) (hg : P1WiV g z) : P1WiV (fun y => (f y, g y)) z :=
  fun ψ hψ hz h0 => (hf ψ hψ hz h0).pair (hg ψ hψ hz h0)

/-- Smooth maps have limits of class `H³`. -/
theorem p1wi_V_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f y) : P1WiV f z :=
  fun ψ hψ hz h0 => by
    have ht0 : (0 : ℂ) ∈ ψ.target := by rw [← h0]; exact ψ.map_source hz
    have hs0 : ψ.symm 0 = z := by rw [← h0, ψ.left_inv hz]
    have hc : Tendsto ψ.symm (𝓝 0) (𝓝 z) := by
      have := (ψ.continuousAt_symm ht0).tendsto; rwa [hs0] at this
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun w => f (ψ.symm w)) w := by
      filter_upwards [ψ.open_target.mem_nhds ht0, hc.eventually hf] with w hw hw'
      exact contMDiffAt_iff_contDiffAt.1 (hw'.comp w (hψ.smooth_symm w hw))
    have h2 := p1wi_mu_smooth h1
    rw [hs0] at h2
    exact h2

theorem P1WiV.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : S2 → V}
    (h : P1WiV f z) (e : f =ᶠ[𝓝 z] g) : P1WiV g z := fun ψ hψ hz h0 => by
  obtain ⟨s, hs⟩ := p1wi_sg_near hz h0 (e.filter_mono nhdsWithin_le_nhds)
  have h1 := h ψ hψ hz h0
  rw [e.self_of_nhds] at h1
  refine ⟨fun U hU => ?_, h1.cls.congr (s₁ := s) fun p hp => by rw [(hs p hp).2]⟩
  obtain ⟨a, ha⟩ := h1.lim U hU
  exact ⟨max a s, fun p hp => by
    rw [← (hs p ((le_max_right _ _).trans hp)).2]; exact ha p ((le_max_left _ _).trans hp)⟩

/-- A family given by a smooth function of a map of class `3`. -/
theorem p1wi_L_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : SobInvHloc 3 f z) {T : V → E3 →L[ℝ] E3}
    (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e)
    (e : ∀ᶠ y in 𝓝 z, p1wiHat (u y) (v y) (L y) = T (f y)) : P1WiL u v L z := by
  refine p1wi_hloc_congr (f := fun y => T (f y)) (p1wi_comp hf (T := T) ?_)
    (e.mono fun y hy => hy.symm)
  change ∀ᶠ e in 𝓝 (f ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z))), _
  rw [extChartAt_to_inv]
  exact hT

theorem p1wi_LN_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : P1WiV f z) {T : V → E3 →L[ℝ] E3} (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e)
    (e : ∀ᶠ y in 𝓝 z, p1wiHat (u y) (v y) (L y) = T (f y)) : P1WiLN u v L z :=
  (hf.comp hT).congr (e.mono fun _ h => h.symm)

/-- The class `3` gives continuity. -/
lemma p1wi_hloc_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {f : S2 → E}
    (h : SobInvHloc k f z) : ContinuousAt f z := by
  have h1 : ContinuousAt (f ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (extChartAt 𝓘(ℝ, E2) z z) := h.1
  have h2 : ContinuousAt (fun y => f ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y))) z :=
    ContinuousAt.comp (g := f ∘ (extChartAt 𝓘(ℝ, E2) z).symm) h1 (continuousAt_extChartAt z)
  refine h2.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z] with y hy
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hy]

theorem P1WiR.mul' (hL : P1WiL u v L z) (h : P1WiR u ξ z) :
    P1WiR v (fun y => (L y).comp (ξ y)) z := h.mul hL (p1wi_hloc_cont hL)

/-- Multiplication by a smooth function. -/
theorem P1WiR.fmul {g : S2 → ℝ} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g) (h : P1WiR u ξ z) :
    P1WiR u (fun y => g y • ξ y) z := by
  have e : p1wiHF u (fun y => g y • ξ y) = fun y => g y • p1wiHF u ξ y :=
    funext fun y => p1wiHat_smul _ _ _ _
  refine ⟨?_, by rw [e]; exact hg.continuous.continuousAt.smul h.2⟩
  change SobInvHloc 2 (p1wiHF u (fun y => g y • ξ y)) z
  rw [e]
  refine SobInvAt.congr (SobInvAt.smul h.1 (h := fun a => g ((extChartAt 𝓘(ℝ, E2) z).symm a))
    (Eventually.of_forall fun a => ?_)) (Eventually.of_forall fun a => rfl)
  exact contMDiffAt_iff_contDiffAt.1 ((hg.comp (contMDiff_s2_symm z)).contMDiffAt)

theorem P1WiN.fmul {g : S2 → ℝ} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g) (h : P1WiN δ u ξ z) :
    P1WiN δ u (fun y => g y • ξ y) z := fun ψ hψ hz h0 => by
  have h1 := p1wi_V_smooth (z := z) (f := g) (Eventually.of_forall fun y => hg.contMDiffAt)
  refine ((h1 ψ hψ hz h0).bilin (h ψ hψ hz h0) (ContinuousLinearMap.lsmul ℝ ℝ)).congr
    (s₁ := 0) fun p _ => ?_
  exact (congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wiHat_smul (p1wiSg ψ p)
    (u (p1wiSg ψ p)) (g (p1wiSg ψ p)) (ξ (p1wiSg ψ p)))).symm

theorem P1WiN.add (h : P1WiN δ u ξ z) (h' : P1WiN δ u ζ z) : P1WiN δ u (fun y => ξ y + ζ y) z :=
  fun ψ hψ hz h0 => ((h ψ hψ hz h0).add (h' ψ hψ hz h0)).congr (s₁ := 0) fun p _ => by
    rw [p1wiRd, p1wiRd, p1wiRd, ← add_apply]
    exact congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wiHat_add _ _ _ _).symm

/-- The transport `T_{q₀} → T_{u(y)}` in the charts of `S²`. -/
theorem p1wi_tcc_out {q₀ : S2} {y : S2} (h : u y ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    p1wiHat q₀ (u y) (tangentCoordChange 𝓘(ℝ, E2) q₀ (u y) (u y)) =
      (p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr (u y : E3)))).comp (retrD q₀) := by
  rw [retr_coe, p1wiT2_chart h]; rfl

/-- The transport `T_{u(y)} → T_{q₀}` in the charts of `S²`. -/
theorem p1wi_tcc_in {q₀ : S2} {y : S2} (h : u y ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    p1wiHat (u y) q₀ (tangentCoordChange 𝓘(ℝ, E2) (u y) q₀ (u y)) =
      (incD q₀).comp (p1wiT1 q₀ (u y : E3)) := by
  rw [p1wiT1_eq h]; rfl

lemma p1wi_tcc_out_smooth {q₀ q : S2} (h : q ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    ∀ᶠ e in 𝓝 (q : E3), ContDiffAt ℝ ∞
      (fun e => (p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr e))).comp (retrD q₀)) e :=
  (p1wi_chart_retr h).mono fun _ he =>
    ((contDiff_p1wiT2 q₀).contDiffAt.comp _ he).clm_comp contDiffAt_const

lemma p1wi_tcc_in_smooth {q₀ q : S2} (h : q ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    ∀ᶠ e in 𝓝 (q : E3), ContDiffAt ℝ ∞ (fun e => (incD q₀).comp (p1wiT1 q₀ e)) e :=
  (p1wiT1_smooth h).mono fun _ he => contDiffAt_const.clm_comp he

end Calc

/-! ## 3. Pull-back by holomorphic automorphisms -/

section Pull

/-- `N` is holomorphic. -/
def P1WiHd (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) : Prop :=
  ∀ y v, jStdMap (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) =
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y (jStdMap y v)

variable {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} {z : S2} {δ : ℝ}
  (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- The chart `ψ ∘ N⁻¹`. -/
def p1wiCn (ψ : OpenPartialHomeomorph S2 ℂ) : OpenPartialHomeomorph S2 ℂ :=
  N.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ

lemma p1wiCn_apply (ψ : OpenPartialHomeomorph S2 ℂ) (y : S2) : p1wiCn N ψ y = ψ (N.symm y) := rfl

lemma p1wiCn_symm (ψ : OpenPartialHomeomorph S2 ℂ) (w : ℂ) :
    (p1wiCn N ψ).symm w = N (ψ.symm w) := rfl

lemma p1wiCn_source (ψ : OpenPartialHomeomorph S2 ℂ) (y : S2) :
    y ∈ (p1wiCn N ψ).source ↔ N.symm y ∈ ψ.source := by
  rw [p1wiCn, OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
  rfl

lemma p1wiCn_target (ψ : OpenPartialHomeomorph S2 ℂ) (w : ℂ) :
    w ∈ (p1wiCn N ψ).target ↔ w ∈ ψ.target := by
  rw [p1wiCn, OpenPartialHomeomorph.trans_target]
  simp

lemma p1wi_hat_holo {y q : S2} {L : E2 →L[ℝ] E2} (h : ∀ v, jStdMap q (L v) = L (jStdMap y v))
    (w : E3) : p1wiHat y q L (crossL (y : E3) w) = crossL (q : E3) (p1wiHat y q L w) := by
  rw [p1wiHat_apply, p1wiHat_apply, p1wi_retrD_cross, ← h]
  exact incD_retrD_of_perp _ (inner_crossL_self _ _)

/-- The derivative of the composition. -/
lemma p1wiCn_dh {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) {w : ℂ} (hw : w ∈ ψ.target)
    (v : ℂ) : p1wiDh (p1wiCn N ψ) w v = p1wiHat (ψ.symm w) (N (ψ.symm w))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (ψ.symm w)) (p1wiDh ψ w v) := by
  have h1 := hψ.smooth_symm w hw
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (p1wiCn N ψ).symm w := N.contMDiff.contMDiffAt.comp w h1
  rw [p1wi_dh_eq h2, p1wi_dh_eq h1]
  have h3 := mfderiv_comp w (N.contMDiff.mdifferentiable (by simp) (ψ.symm w))
    (h1.mdifferentiableAt (by simp))
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (p1wiCn N ψ).symm w v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (ψ.symm w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm w v) :=
    congrArg (fun T : ℂ →L[ℝ] E2 => T v) h3
  refine (congrArg (incD (N (ψ.symm w))) h4).trans ?_
  exact (congrArg (fun a => incD (N (ψ.symm w)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (ψ.symm w) a))
    (retrD_incD _ _).symm).trans (p1wiHat_apply _ _ _ _).symm

theorem p1wi_hol_cn (hN : P1WiHd N) {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) :
    P1WiHol (p1wiCn N ψ) := by
  refine ⟨fun y hy =>
      (hψ.smooth _ ((p1wiCn_source N ψ y).1 hy)).comp y N.symm.contMDiff.contMDiffAt,
    fun w hw => N.contMDiff.contMDiffAt.comp w (hψ.smooth_symm w ((p1wiCn_target N ψ w).1 hw)),
    fun w hw v => ?_⟩
  have hw' := (p1wiCn_target N ψ w).1 hw
  rw [p1wiCn_dh N hψ hw', p1wiCn_dh N hψ hw', hψ.holo w hw']
  exact p1wi_hat_holo (hN (ψ.symm w)) _

/-- **The reading of the pull-back.** -/
lemma p1wi_rd_pull {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) {p : ℝ × ℝ}
    (hp : expPolar p ∈ ψ.target) :
    p1wiRd (p1wiCn N ψ) u ξ p = p1wiRd ψ (u ∘ N) (zwPull N ξ) p := by
  have h1 : p1wiVe (p1wiCn N ψ) p = p1wiHat (p1wiSg ψ p) (N (p1wiSg ψ p))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (p1wiSg ψ p)) (p1wiVe ψ p) := p1wiCn_dh N hψ hp _
  have h2 : p1wiHF (u ∘ N) (zwPull N ξ) (p1wiSg ψ p) = (p1wiHF u ξ (N (p1wiSg ψ p))).comp
      (p1wiHat (p1wiSg ψ p) (N (p1wiSg ψ p)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (p1wiSg ψ p))) :=
    p1wiHat_comp _ _ _ _ _
  change p1wiHF u ξ (N (p1wiSg ψ p)) (p1wiVe (p1wiCn N ψ) p) =
    p1wiHF (u ∘ N) (zwPull N ξ) (p1wiSg ψ p) (p1wiVe ψ p)
  rw [h1, h2]
  rfl

theorem P1WiR.pull (h : P1WiR u ξ (N z)) : P1WiR (u ∘ N) (zwPull N ξ) z := by
  refine ⟨h.1.pull N, ?_⟩
  have e : p1wiHF (u ∘ N) (zwPull N ξ) = fun y => (p1wiHF u ξ (N y)).comp
      (p1wiHat y (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)) := funext fun y => p1wiHat_comp _ _ _ _ _
  rw [e]
  refine (h.2.comp N.contMDiff.continuous.continuousAt).clm_comp ?_
  exact p1wi_hloc_cont (p1wi_L_smooth N.contMDiff (p1wi_hloc_id 3) : P1WiL id (N ∘ id)
    (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y) z)

theorem P1WiN.pull (hN : P1WiHd N) (h : P1WiN δ u ξ (N z)) :
    P1WiN δ (u ∘ N) (zwPull N ξ) z := fun ψ hψ hz h0 => by
  have hs : N.symm (N z) = z := N.symm_apply_apply z
  have h1 := h (p1wiCn N ψ) (p1wi_hol_cn N hN hψ) ((p1wiCn_source N ψ _).2 (by rwa [hs]))
    (by rw [p1wiCn_apply, hs, h0])
  obtain ⟨s, hs'⟩ := p1wi_sg_near (q := fun _ => True) hz h0 (Eventually.of_forall fun _ => trivial)
  exact h1.congr (s₁ := s) fun p hp => p1wi_rd_pull N hψ (hs' p hp).1

theorem P1WiV.pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S2 → V}
    (hN : P1WiHd N) (h : P1WiV f (N z)) : P1WiV (f ∘ N) z := fun ψ hψ hz h0 => by
  have hs : N.symm (N z) = z := N.symm_apply_apply z
  exact h (p1wiCn N ψ) (p1wi_hol_cn N hN hψ) ((p1wiCn_source N ψ _).2 (by rwa [hs]))
    (by rw [p1wiCn_apply, hs, h0])

end Pull

end GWMemoir
