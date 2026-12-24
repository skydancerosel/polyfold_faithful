import GWMemoir.P1WId9
import GWMemoir.P1Kt2
import GWMemoir.P1UnA1
import GWMemoir.CompletenessNodes

/-!
# The local classes `H^k_loc` and `H^{k,δ}` at the end of a half-cylinder under smooth maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4: a map
is of class `H^k_loc` at a point off the nodes, and of class `(k, δ)` at a nodal point, in
holomorphic polar coordinates.  For `k ≥ 3` both classes are preserved by smooth maps of the
target, so they do not depend on the charts of the target.

* `LocClass.comp`, `LocClass.pair`, `LocClass.clm`, `LocClass.of_smooth`, `LocClass.congr`,
  `LocClass.mono`: the class `H^k_loc` of functions on a surface (`SobInvHloc`);
  `LocClass.iff_hol`: it can be read in any smooth holomorphic chart.
* `EndClass k δ F c`: `F(s, t) - c` is of class `H^{k,δ}` for large `s`;
  `EndClass.eventually`: `F → c` uniformly for `s → ∞`;
  **`EndClass.comp`**: `T ∘ F` is of class `(k, δ)` with the limit `T(c)`, for `T` smooth near `c`;
  `EndClass.pair`, `EndClass.clm`, `EndClass.of_smooth`.
* **`EndClass.change`**: the class does not depend on the holomorphic coordinate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

local notation "β" => Real.smoothTransition

variable {F F₂ G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## 1. The class `H^k_loc` -/

section Loc

variable {m : ℕ} {X : NodalSurface m} {k : ℕ} {y : X.S}

namespace LocClass

lemma congr {f g : X.S → F} (hf : SobInvHloc k f y) (h : f =ᶠ[𝓝 y] g) : SobInvHloc k g y := by
  refine SobInvAt.congr hf ?_
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y) :=
    continuousAt_extChartAt_symm y
  have h' : ∀ᶠ z in 𝓝 ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)), f z = g z := by
    rw [extChartAt_to_inv]; exact h
  filter_upwards [hc.eventually h'] with x hx
  exact hx

/-- `T ∘ f` is of class `H^k_loc` for `f` of class `H^k_loc`, `k ≥ 3`, and `T` smooth near the
value. -/
theorem comp [FiniteDimensional ℝ F] (hk : 3 ≤ k) {f : X.S → F} (hf : SobInvHloc k f y) {T : F → G}
    (hT : ∀ᶠ w in 𝓝 (f y), ContDiffAt ℝ ∞ T w) : SobInvHloc k (fun z => T (f z)) y := by
  obtain ⟨U, hU, hUo, hw⟩ := _root_.eventually_nhds_iff.1 hT
  exact nodeQH_sobInvAt_comp hk hf hUo (by
    rw [Function.comp_apply, extChartAt_to_inv]; exact hw) hU

lemma clm {f : X.S → F} (hf : SobInvHloc k f y) (L : F →L[ℝ] G) :
    SobInvHloc k (fun z => L (f z)) y := p1sr_sobInvAt_clm hf L

lemma add {f g : X.S → F} (hf : SobInvHloc k f y) (hg : SobInvHloc k g y) :
    SobInvHloc k (fun z => f z + g z) y := SobInvAt.add hf hg

lemma pair {f : X.S → F} {g : X.S → F₂} (hf : SobInvHloc k f y) (hg : SobInvHloc k g y) :
    SobInvHloc k (fun z => (f z, g z)) y := by
  refine congr (add (clm hf (ContinuousLinearMap.inl ℝ F F₂))
    (clm hg (ContinuousLinearMap.inr ℝ F F₂))) (Eventually.of_forall fun z => ?_)
  simp

lemma const (c : F) : SobInvHloc k (fun _ : X.S => c) y := sobInvAt_const _ c _

lemma sum {ι : Type*} (s : Finset ι) {f : ι → X.S → F} (hf : ∀ i ∈ s, SobInvHloc k (f i) y) :
    SobInvHloc k (fun z => ∑ i ∈ s, f i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (k := k) (y := y) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma mono {k' : ℕ} (hk : k' ≤ k) {f : X.S → F} (hf : SobInvHloc k f y) : SobInvHloc k' f y := by
  refine ⟨hf.1, hf.2.mono fun ε h ℓ => ?_⟩
  obtain ⟨a, ha⟩ := h ℓ
  exact ⟨inclL le_rfl le_rfl hk le_rfl a, ha⟩

/-- The class in a smooth holomorphic chart. -/
theorem iff_hol {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (hy : y ∈ φ.source)
    (f : X.S → F) : SobInvHloc k f y ↔ SobInvAt sobInv_Lℂ k (f ∘ φ.symm) (φ y) :=
  sobInvHloc_iff_chart sobInv_Lℂ φ hφ.smooth hφ.smooth_symm hy f

/-- A map which is smooth near `y` is of class `H^k_loc`. -/
theorem of_smooth (hk : 3 ≤ k) {f : X.S → F}
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z) : SobInvHloc k f y := by
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y) :=
    continuousAt_extChartAt_symm y
  have h1 : ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E2) y y),
      ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E2) y).symm) x := by
    have h' : ∀ᶠ z in 𝓝 ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)),
        ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z := by rw [extChartAt_to_inv]; exact hf
    filter_upwards [hc.eventually h', extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) y] with x hx hxt
    rw [← contMDiffAt_iff_contDiffAt]
    exact hx.comp x ((contMDiffOn_extChartAt_symm y x hxt).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hxt))
  obtain ⟨U, hU, hUo, hw⟩ := _root_.eventually_nhds_iff.1 h1
  exact nodeQH_sobInvAt_comp hk (p1sr_sobInvAt_id (k := k) (extChartAt 𝓘(ℝ, E2) y y)) hUo hw hU

end LocClass

end Loc

/-! ## 2. The class `(k, δ)` at the end of a half-cylinder -/

/-- **`F(s, t) → c` for `s → ∞`, with `F - c` of class `H^{k,δ}` for large `s`.** -/
def EndClass (k : ℕ) (δ : ℝ) (F' : ℝ × ℝ → F) (c : F) : Prop := P1WiEnd k δ fun p => F' p - c

namespace EndClass

variable {k : ℕ} {δ : ℝ} {f : ℝ × ℝ → F} {c : F}

lemma nonneg (h : EndClass k δ f c) : 0 ≤ δ := P1WiEnd.nonneg h

lemma mono {k' : ℕ} (hk : k' ≤ k) (h : EndClass k δ f c) : EndClass k' δ f c := P1WiEnd.mono hk h

lemma mono_weight {δ' : ℝ} (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) (h : EndClass k δ f c) :
    EndClass k δ' f c := by
  obtain ⟨s₀, h1, h2, h3⟩ := h
  refine ⟨s₀, h1, h2, fun s hs ℓ => ?_⟩
  obtain ⟨hd, a, ha⟩ := h3 s hs ℓ
  exact ⟨h0, inclL h0 hd le_rfl hδ a, ha⟩

lemma congr (h : EndClass k δ f c) {g : ℝ × ℝ → F} {s₁ : ℝ}
    (hg : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f p = g p) : EndClass k δ g c :=
  P1WiEnd.congr h (s₁ := s₁) fun p hp => by rw [hg p hp]

lemma add {g : ℝ × ℝ → F} {d : F} (hf : EndClass k δ f c) (hg : EndClass k δ g d) :
    EndClass k δ (fun p => f p + g p) (c + d) :=
  P1WiEnd.congr (P1WiEnd.add hf hg) (s₁ := 0) fun _ _ =>
    (add_sub_add_comm _ _ _ _).symm

lemma clm (h : EndClass k δ f c) (L : F →L[ℝ] G) : EndClass k δ (fun p => L (f p)) (L c) :=
  P1WiEnd.congr (P1WiEnd.clm h L) (s₁ := 0) fun _ _ => map_sub L _ _

lemma pair {g : ℝ × ℝ → F₂} {d : F₂} (hf : EndClass k δ f c) (hg : EndClass k δ g d) :
    EndClass k δ (fun p => (f p, g p)) (c, d) := by
  refine P1WiEnd.congr (P1WiEnd.add (P1WiEnd.clm hf (ContinuousLinearMap.inl ℝ F F₂))
    (P1WiEnd.clm hg (ContinuousLinearMap.inr ℝ F F₂))) (s₁ := 0) fun p _ => ?_
  simp

lemma const (hδ : 0 ≤ δ) (c : F) : EndClass k δ (fun _ => c) c := by
  refine ⟨0, fun p _ => by simpa using continuousAt_const, fun s t _ => rfl, fun s _ ℓ => ?_⟩
  simpa using p1wi_H_zero (k := k) hδ

lemma sum {ι : Type*} (s : Finset ι) (hδ : 0 ≤ δ) {f : ι → ℝ × ℝ → F} {c : ι → F}
    (hf : ∀ i ∈ s, EndClass k δ (f i) (c i)) :
    EndClass k δ (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (k := k) hδ (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma continuousAt_of (h : EndClass k δ f c) :
    ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt f p := by
  obtain ⟨s₀, h1, -⟩ := h
  refine ⟨s₀, fun p hp => ?_⟩
  exact ((h1 p hp).add (continuousAt_const (y := c))).congr
    (Eventually.of_forall fun q => sub_add_cancel _ _)

/-- **The limit is uniform in `t`.** -/
theorem eventually [FiniteDimensional ℝ F] (hk : 3 ≤ k) (h : EndClass k δ f c) {U : Set F}
    (hU : U ∈ 𝓝 c) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → f p ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨s₀, h1, h2, h3⟩ := h
  set L := nodeQH_L F
  set C : ℝ := ‖(L.symm : (Fin (Module.finrank ℝ F) → ℝ) →L[ℝ] F)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  set ℓ : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ))
  have key : ∀ l, ∃ R, ∀ p : ℝ × ℝ, R < p.1 → |β (p.1 - s₀) * ℓ l (f p - c)| < ε / (2 * C) := by
    intro l
    obtain ⟨hδ, a, ha⟩ := (h3 s₀ le_rfl (ℓ l)).mono hk
    refine exists_abs_lt_of_ae_eq_half a (a := s₀) ?_ ?_ ha (by positivity)
    · exact (p1wi_rd_cont (f := fun p => ℓ l (f p - c))
        (fun p hp => (ℓ l).continuous.continuousAt.comp (h1 p hp)) le_rfl).continuousOn
    · exact p1wi_rd_per (F := fun p => f p - c) h2 le_rfl (ℓ l)
  choose R hR using key
  obtain ⟨S, hS⟩ := (Set.finite_range R).bddAbove
  refine ⟨max S s₀ + 1, fun p hp => hb ?_⟩
  have hp1 : s₀ + 1 ≤ p.1 := by linarith [le_max_right S s₀]
  have hp2 : ∀ l, R l < p.1 := fun l => by
    linarith [hS ⟨l, rfl⟩, le_max_left S s₀]
  have h4 : ‖L (f p - c)‖ ≤ ε / (2 * C) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    have := hR l p (hp2 l)
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul] at this
    exact this.le
  rw [mem_ball_iff_norm]
  calc ‖f p - c‖ = ‖L.symm (L (f p - c))‖ := by rw [L.symm_apply_apply]
    _ ≤ ‖(L.symm : (Fin (Module.finrank ℝ F) → ℝ) →L[ℝ] F)‖ * ‖L (f p - c)‖ :=
        (L.symm : (Fin (Module.finrank ℝ F) → ℝ) →L[ℝ] F).le_opNorm _
    _ ≤ C * (ε / (2 * C)) := mul_le_mul (by linarith) h4 (norm_nonneg _) hC0.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **`T ∘ F → T(c)` in the class `(k, δ)`**, for `T` smooth near `c`, `k ≥ 3`. -/
theorem comp [FiniteDimensional ℝ F] (hk : 3 ≤ k) (h : EndClass k δ f c) {T : F → G}
    (hT : ∀ᶠ w in 𝓝 c, ContDiffAt ℝ ∞ T w) : EndClass k δ (fun p => T (f p)) (T c) := by
  obtain ⟨U, hUT, hU, hFU⟩ := _root_.eventually_nhds_iff.1 hT
  have hδ := h.nonneg
  set L := nodeQH_L F with hL
  obtain ⟨ε, hε, hεU, hext⟩ := nodeQH_exists_ext L hU hFU
  obtain ⟨s₂, hs₂⟩ := h.eventually hk (Metric.ball_mem_nhds c hε)
  obtain ⟨s₀, h1, h2, h3⟩ := h
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt f p := fun p hp =>
    ((h1 p hp).add (continuousAt_const (y := c))).congr
      (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → f (s, t + 1) = f (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set s₁ := max (s₀ + 1) s₂ with hs₁
  have ha0 : s₀ + 1 ≤ s₁ := le_max_left _ _
  have ha1 : s₂ ≤ s₁ := le_max_right _ _
  have hsm : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖f p - c‖ < ε := fun p hp => by
    have := hs₂ p (by linarith)
    rwa [Metric.mem_ball, dist_eq_norm] at this
  have hFU' : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → f p ∈ U := fun p hp => by
    have := hεU _ (hsm p hp)
    rwa [add_sub_cancel] at this
  refine ⟨s₁, fun p hp => ((hUT _ (hFU' p hp)).continuousAt.comp (hF1 p (by linarith))).sub
    continuousAt_const, fun s t hs => by simp only [hF2 s t (by linarith)], fun s hs ℓ => ?_⟩
  obtain ⟨g, hg, hg0, -, hgw⟩ := hext (fun y => ℓ (T y)) fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (hUT y hy)
  set ℓl : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ))
  set Fl : Fin (Module.finrank ℝ F) → ℝ × ℝ → ℝ := fun l p =>
    β (p.1 - s₀) * ℓl l (f p - c) with hFl
  have hFlH : ∀ l, P1WiH k δ (Fl l) := fun l => h3 s₀ le_rfl (ℓl l)
  have hFlc : ∀ l, Continuous (Fl l) := fun l => p1wi_rd_cont (f := fun p => ℓl l (f p - c))
    (fun p hp => (ℓl l).continuous.continuousAt.comp (h1 p hp)) le_rfl
  have hFlp : ∀ l, ∀ s t, Fl l (s, t + 1) = Fl l (s, t) := fun l =>
    p1wi_rd_per (F := fun p => f p - c) h2 le_rfl (ℓl l)
  have hcomp := nodeQH_memH_comp hk hδ hg hg0 hFlc
    (fun l => ((hFlH l).mono (by omega)).bdd (hFlc l) (hFlp l)) fun l => (hFlH l).memH
  have hH := p1wi_H_of_cont hδ (hg.continuous.comp (continuous_pi hFlc))
    (fun a t => congrArg g (funext fun l => hFlp l a t)) hcomp
  refine (hH.cut s).congr' fun p => ?_
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => Fl l p) = L (f p - c) := by
      funext l
      simp only [hFl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    congr 1
    change g (fun l => Fl l p) = _
    rw [hF1, hgw _ (hsm p (by linarith)), add_sub_cancel, map_sub]

/-- **The change of the holomorphic coordinate.** -/
theorem change (h : EndClass k δ f c) {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hd : deriv ψ 0 ≠ 0) {f' : ℝ × ℝ → F} {s₂ : ℝ}
    (hf' : ∀ p q : ℝ × ℝ, s₂ ≤ p.1 → expPolar q = ψ (expPolar p) → f' p = f q) :
    EndClass k δ f' c :=
  p1wi_end_transfer h hψ hψ0 hd fun p q hp hq => by rw [hf' p q hp hq]

/-- **A smooth function of `e^{-2π(s+it)}`** is of class `(k, δ)` for `0 ≤ δ < 2π`. -/
theorem of_smooth (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {g : ℂ → F}
    (hg : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g w) :
    EndClass k δ (fun p => g (expPolar p)) (g 0) := by
  obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff_ball.1 hg
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun w => b w • g w := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ Metric.ball (0 : ℂ) r
    · exact b.contDiff.contDiffAt.smul (hrh w hw)
    · have hz : (fun w => b w • g w) =ᶠ[𝓝 w] fun _ => 0 := by
        have h1 : w ∈ (Metric.closedBall (0 : ℂ) (r / 2))ᶜ := fun h2 =>
          hw (Metric.closedBall_subset_ball (by linarith) h2)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
        rw [b.zero_of_le_dist (by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz; exact hz.le), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨s₁, hs₁⟩ := AreaR.areaR_exists_s_mem
    (Metric.ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity))
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) (r / 4), b w = 1 := fun w hw =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  have hb0 : b 0 = 1 := hb 0 (Metric.mem_ball_self (by positivity))
  have key : P1WiEnd k δ fun p => (b (expPolar p) • g (expPolar p)) - (b 0 • g 0) := by
    refine p1wi_end_of hδ (s₀ := 0)
      (fun p _ => (hsm.continuous.comp continuous_expPolar).continuousAt.sub continuousAt_const)
      (fun s t _ => by simp only [expPolar_add_one]) fun ℓ => ?_
    have h1 := nodeSec_memH_neck (E := ℝ) (ℓ.contDiff.comp hsm) (ContinuousLinearMap.id ℝ ℝ) k
      (δ := δ) hδ'
    convert h1 using 1
    funext p
    simp only [sub_zero, comp_apply, ContinuousLinearMap.id_apply, map_sub]
  refine P1WiEnd.congr key (s₁ := s₁) fun p hp => ?_
  rw [hb _ (hs₁ p hp), hb0, one_smul, one_smul]

/-- The class from one cut-off representative of each coordinate. -/
theorem of_rep [FiniteDimensional ℝ F] (hδ : 0 ≤ δ) {s₀ : ℝ}
    (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt f p)
    (hp : ∀ s t, s₀ ≤ s → f (s, t + 1) = f (s, t))
    (h : ∀ i, P1WiH k δ fun p => β (p.1 - s₀) * p1wiCo F i (f p - c)) : EndClass k δ f c := by
  refine p1wi_end_of hδ (s₀ := s₀) (fun p hps => (hc p hps).sub continuousAt_const)
    (fun s t hs => by simp only [hp s t hs]) fun ℓ => ?_
  refine P1WiH.memH ((P1WiH.sum Finset.univ hδ fun i _ =>
    (h i).smul (ℓ (Module.finBasis ℝ F i))).congr' fun p => ?_)
  conv_rhs => rw [← p1wiCo_sum (f p - c)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; ring

end EndClass

end GWMemoir.General
