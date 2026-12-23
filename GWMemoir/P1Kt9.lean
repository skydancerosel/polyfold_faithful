import GWMemoir.P1Kt8

/-!
# The classes `(K, δ)` of maps and `(r, δ)` of forms on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8): the forms of
class `(k + 2, δ_k)` along the maps of class `(m + 3, δ_m)`, `k ≤ m + 1`.

`K ≥ 3` is the class of the maps and `2 ≤ r ≤ K` the class of the forms (`P1ktKr K r`).  These are the
statements of the files `P1WId12`–`P1WId17`, made there for `K = 3`, `r = 2`.

* `P1ktwBase K c u`: the map `u` is of class `K` off the nodal points, with limits of class `H^K` at
  the nodal points; `p1ktw_base_of`: this holds for the maps of class `(K, δ)`;
* `P1ktwTrs K c u v L`: families of linear maps `T_{u(y)} → T_{v(y)}` of class `K`; the transports of
  the two local additions, and `dN`;
* `P1ktwOn r c u δ ξ`: the forms of class `(r, δ)` read on the components;
* **`P1ktForm r X u δ ξ`**: the forms of class `(r, δ)` along `u` on a noded surface, in the notions of
  the library; for `r = 2` this is `P1WiClass` (`p1kt_form_two`);
* **`p1ktw_class_iff`**: the two notions agree;
* **`p1ktw_val_back`**, **`p1ktw_val_forth`**: a complex linear family of class `K` with an inverse
  carries the forms of class `(r, δ)` along `u₀` to the ones along `u`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.AreaR

noncomputable section

namespace GWMemoir

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-! ## 1. The classes at one point of `S²` -/

section Calc

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]

/-- The form `ξ` along `u` is of class `r` at `z` and continuous there. -/
def P1ktwR (r : ℕ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  P1ktwF r u ξ z ∧ ContinuousAt (p1wiHF u ξ) z

/-- The form `ξ` along `u` is of class `(r, δ)` at the nodal point `z`. -/
def P1ktwN (r : ℕ) (δ : ℝ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source → ψ z = 0 →
    P1WiEnd r δ (p1wiRd ψ u ξ)

/-- The map `f` has at `z` a limit of class `H^K`. -/
def P1ktwV (K : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : S2 → V) (z : S2) : Prop :=
  ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source → ψ z = 0 →
    P1ktwMu K (fun p => f (p1wiSg ψ p)) (f z)

/-- The family `L(y) : T_{u(y)} → T_{v(y)}` has at `z` a limit of class `H^K`. -/
def P1ktwLN (K : ℕ) (u v : S2 → S2) (L : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  P1ktwV K (fun y => p1wiHat (u y) (v y) (L y)) z

variable {u v w : S2 → S2} {ξ ζ : S2 → E2 →L[ℝ] E2} {L K' : S2 → E2 →L[ℝ] E2} {z : S2} {δ : ℝ}

theorem P1ktwR.mul (hL : P1ktwL K u v L z) (hLc : ContinuousAt (fun y => p1wiHat (u y) (v y) (L y)) z)
    (h : P1ktwR r u ξ z) : P1ktwR r v (fun y => (L y).comp (ξ y)) z := by
  refine ⟨SobInvAt.congr (p1ktw_clm32 hL h.1) (Eventually.of_forall fun a => ?_), ?_⟩
  · exact (p1wi_HF_mul _).symm
  · exact (hLc.clm_comp h.2).congr (Eventually.of_forall fun y => (p1wi_HF_mul y).symm)

theorem P1ktwN.mul (hL : P1ktwLN K u v L z) (h : P1ktwN r δ u ξ z) :
    P1ktwN r δ v (fun y => (L y).comp (ξ y)) z := fun ψ hψ hz h0 => by
  refine ((hL ψ hψ hz h0).bilin (h ψ hψ hz h0) (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))).congr
    (s₁ := 0) fun p _ => ?_
  exact (congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wi_HF_mul (u := u) (v := v)
    (ξ := ξ) (L := L) (p1wiSg ψ p))).symm

theorem P1ktwV.comp {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : S2 → V} (hf : P1ktwV K f z) {T : V → G}
    (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e) : P1ktwV K (fun y => T (f y)) z :=
  fun ψ hψ hz h0 => (hf ψ hψ hz h0).comp hT

theorem P1ktwV.pair {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : S2 → V} {g : S2 → W}
    (hf : P1ktwV K f z) (hg : P1ktwV K g z) : P1ktwV K (fun y => (f y, g y)) z :=
  fun ψ hψ hz h0 => (hf ψ hψ hz h0).pair (hg ψ hψ hz h0)

/-- Smooth maps have limits of class `H^K`. -/
theorem p1ktw_V_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f y) : P1ktwV K f z :=
  fun ψ hψ hz h0 => by
    have ht0 : (0 : ℂ) ∈ ψ.target := by rw [← h0]; exact ψ.map_source hz
    have hs0 : ψ.symm 0 = z := by rw [← h0, ψ.left_inv hz]
    have hc : Tendsto ψ.symm (𝓝 0) (𝓝 z) := by
      have := (ψ.continuousAt_symm ht0).tendsto; rwa [hs0] at this
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun w => f (ψ.symm w)) w := by
      filter_upwards [ψ.open_target.mem_nhds ht0, hc.eventually hf] with w hw hw'
      exact contMDiffAt_iff_contDiffAt.1 (hw'.comp w (hψ.smooth_symm w hw))
    have h2 := p1ktw_mu_smooth (K := K) h1
    rw [hs0] at h2
    exact h2

theorem P1ktwV.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : S2 → V}
    (h : P1ktwV K f z) (e : f =ᶠ[𝓝 z] g) : P1ktwV K g z := fun ψ hψ hz h0 => by
  obtain ⟨s, hs⟩ := p1wi_sg_near hz h0 (e.filter_mono nhdsWithin_le_nhds)
  have h1 := h ψ hψ hz h0
  rw [e.self_of_nhds] at h1
  refine ⟨fun U hU => ?_, h1.cls.congr (s₁ := s) fun p hp => by rw [(hs p hp).2]⟩
  obtain ⟨a, ha⟩ := h1.lim U hU
  exact ⟨max a s, fun p hp => by
    rw [← (hs p ((le_max_right _ _).trans hp)).2]; exact ha p ((le_max_left _ _).trans hp)⟩

/-- A family given by a smooth function of a map of class `K`. -/
theorem p1ktw_L_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : SobInvHloc K f z) {T : V → E3 →L[ℝ] E3}
    (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e)
    (e : ∀ᶠ y in 𝓝 z, p1wiHat (u y) (v y) (L y) = T (f y)) : P1ktwL K u v L z := by
  refine p1wi_hloc_congr (f := fun y => T (f y)) (p1ktw_comp hf (T := T) ?_)
    (e.mono fun y hy => hy.symm)
  change ∀ᶠ e in 𝓝 (f ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z))), _
  rw [extChartAt_to_inv]
  exact hT

theorem p1ktw_LN_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : S2 → V} (hf : P1ktwV K f z) {T : V → E3 →L[ℝ] E3} (hT : ∀ᶠ e in 𝓝 (f z), ContDiffAt ℝ ∞ T e)
    (e : ∀ᶠ y in 𝓝 z, p1wiHat (u y) (v y) (L y) = T (f y)) : P1ktwLN K u v L z :=
  (hf.comp hT).congr (e.mono fun _ h => h.symm)

theorem P1ktwR.mul' (hL : P1ktwL K u v L z) (h : P1ktwR r u ξ z) :
    P1ktwR r v (fun y => (L y).comp (ξ y)) z := h.mul hL (p1wi_hloc_cont hL)

theorem P1ktwLN.comp (hK : P1ktwLN K v w K' z) (hL : P1ktwLN K u v L z) :
    P1ktwLN K u w (fun y => (K' y).comp (L y)) z := by
  have h := (P1ktwV.pair hK hL).comp (T := fun p : (E3 →L[ℝ] E3) × (E3 →L[ℝ] E3) => p.1.comp p.2)
    (Eventually.of_forall fun e => (contDiff_fst.clm_comp contDiff_snd).contDiffAt)
  exact h.congr (Eventually.of_forall fun y => (p1wiHat_comp _ _ _ _ _).symm)

theorem P1ktwLN.inv (hu : P1ktwV K (fun y => (u y : E3)) z) (hv : P1ktwV K (fun y => (v y : E3)) z)
    (hL : P1ktwLN K u v L z) (h : ∀ x, (K' x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K' x) = ContinuousLinearMap.id ℝ E2) : P1ktwLN K v u K' z := by
  have hF : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => p1wiFl p.2.1 p.2.2 p.1 :=
    contDiff_fst.add (((innerSL ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)).smulRight
      (contDiff_snd.comp contDiff_snd))
  have hG : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 =>
      (innerSL ℝ p.2.2).smulRight p.2.1 :=
    ((innerSL ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)).smulRight
      (contDiff_fst.comp contDiff_snd)
  have h1 := (P1ktwV.pair hL (P1ktwV.pair hu hv)).comp
    (T := fun p : (E3 →L[ℝ] E3) × E3 × E3 => Ring.inverse (p1wiFl p.2.1 p.2.2 p.1) -
      (innerSL ℝ p.2.2).smulRight p.2.1) ?_
  · exact h1.congr (Eventually.of_forall fun y => (p1wi_inv (h y) (h' y)).2.symm)
  · obtain ⟨U, hU⟩ := (p1wi_inv (h z) (h' z)).1
    have h2 : ∀ᶠ p in 𝓝 (p1wiHat (u z) (v z) (L z), (u z : E3), (v z : E3)),
        IsUnit (p1wiFl p.2.1 p.2.2 p.1) :=
      hF.continuous.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ⟨U, hU⟩)
    filter_upwards [h2] with p hp
    obtain ⟨U', hU'⟩ := hp
    refine ContDiffAt.sub ?_ hG.contDiffAt
    have h3 : ContDiffAt ℝ ∞ Ring.inverse (p1wiFl p.2.1 p.2.2 p.1) := by
      rw [← hU']; exact contDiffAt_ringInverse ℝ U'
    exact h3.comp p hF.contDiffAt

/-- A smooth function of two maps. -/
theorem p1ktw_V_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : P1ktwV K (fun y => (u y : E3)) z) (hv : P1ktwV K (fun y => (v y : E3)) z) {T : E3 × E3 → E}
    (hT : ∀ᶠ p in 𝓝 ((u z : E3), (v z : E3)), ContDiffAt ℝ ∞ T p) :
    P1ktwV K (fun y => T (u y, v y)) z := (P1ktwV.pair hu hv).comp hT

end Calc

/-! ## 2. Surfaces with components -/

section Trs

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {m : ℕ} {X : NodalSurface m} {ι : Type}

section Def

/-- **A map of class `K` off the nodal points, with limits of class `H^K` at the nodal points.** -/
structure P1ktwBase (K : ℕ) (c : ι → S2 → X.S) (u : X.S → S2) : Prop where
  cont : Continuous u
  reg : ∀ w z, c w z ∉ X.nodalPts → P1ktwU K (u ∘ c w) z
  node : ∀ w z, c w z ∈ X.nodalPts → ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source →
    ψ z = 0 → P1ktwMu K (fun p => (u (c w (p1wiSg ψ p)) : E3)) (u (c w z))

/-- **The `(0,1)`-forms along `u` of class `(r, δ)`.** -/
structure P1ktwOn (r : ℕ) (c : ι → S2 → X.S) (u : X.S → S2) (δ : ℝ) (ξ : Form E2 X) : Prop where
  anti : ∀ w z, c w z ∉ X.nodalPts →
    (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z))
  reg : ∀ w z, c w z ∉ X.nodalPts →
    P1ktwF r (u ∘ c w) (fun y => ξ (c w y)) z ∧ ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z
  node : ∀ w z, c w z ∈ X.nodalPts → ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source →
    ψ z = 0 → P1WiEnd r δ (p1wiRd ψ (u ∘ c w) fun y => ξ (c w y))

/-- **The family `L(y) : T_{u(y)} → T_{v(y)}` is of class `K`**, with limits at the nodes. -/
structure P1ktwTrs (K : ℕ) (c : ι → S2 → X.S) (u v : X.S → S2) (L : X.S → E2 →L[ℝ] E2) : Prop where
  reg : ∀ w z, c w z ∉ X.nodalPts → P1ktwL K (u ∘ c w) (v ∘ c w) (fun y => L (c w y)) z
  node : ∀ w z, c w z ∈ X.nodalPts → P1ktwLN K (u ∘ c w) (v ∘ c w) (fun y => L (c w y)) z

end Def

variable {c : ι → S2 → X.S} {u v e : X.S → S2} {L K' : X.S → E2 →L[ℝ] E2} {δ : ℝ} {ξ : Form E2 X}

theorem P1ktwTrs.comp (hK : P1ktwTrs K c v e K') (hL : P1ktwTrs K c u v L) :
    P1ktwTrs K c u e fun y => (K' y).comp (L y) :=
  ⟨fun w z hz => (hK.reg w z hz).comp (hL.reg w z hz),
    fun w z hz => (hK.node w z hz).comp (hL.node w z hz)⟩

theorem P1ktwTrs.inv (hu : P1ktwBase K c u) (hv : P1ktwBase K c v) (hL : P1ktwTrs K c u v L)
    (h : ∀ x, (K' x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K' x) = ContinuousLinearMap.id ℝ E2) : P1ktwTrs K c v u K' :=
  ⟨fun w z hz => P1ktwL.inv (hu.reg w z hz) (hv.reg w z hz) (hL.reg w z hz) (fun _ => h _)
      fun _ => h' _,
    fun w z hz => P1ktwLN.inv (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0)
      (fun ψ hψ hs h0 => hv.node w z hz ψ hψ hs h0) (hL.node w z hz) (fun _ => h _) fun _ => h' _⟩

theorem p1ktw_trs_N (hu : P1ktwBase K c u) (hv : P1ktwBase K c v) (η : X.S → E2)
    (he : ∀ y, v y = p1NLoc.ex ⟨u y, η y⟩) :
    P1ktwTrs K c u v fun y => p1NLoc.transport jStd (u y) (η y) := by
  have h1 : ∀ x, p1wiHat (u x) (v x) (p1NLoc.transport jStd (u x) (η x)) =
      p1wiTrN ((u x : E3), (v x : E3)) := fun x => by
    rw [he x]; exact (p1wi_trN (u x) (η x)).1
  have h2 : ∀ x, 1 + inner ℝ (p1lCen (u x)) (v x : E3) ≠ 0 := fun x => by
    rw [he x]; exact (p1wi_trN (u x) (η x)).2
  constructor
  · intro w z hz
    have h3 := p1ktw_hloc_two (u := u ∘ c w) (v := v ∘ c w) (T := p1wiTrN) (hu.reg w z hz)
      (hv.reg w z hz) (contDiffAt_p1wiTrN (h2 (c w z)))
    exact p1wi_hloc_congr h3 (Eventually.of_forall fun y => (h1 (c w y)).symm)
  · intro w z hz
    have h3 := p1ktw_V_two (u := u ∘ c w) (v := v ∘ c w) (z := z) (T := p1wiTrN) (hu.node w z hz)
      (hv.node w z hz) (contDiffAt_p1wiTrN (h2 (c w z)))
    exact P1ktwV.congr h3 (Eventually.of_forall fun y => (h1 (c w y)).symm)

theorem p1ktw_trs_M (hu : P1ktwBase K c u) (hv : P1ktwBase K c v) (η : X.S → E2)
    (he : ∀ y, v y = ncM_localAddition.ex ⟨u y, η y⟩) :
    P1ktwTrs K c u v fun y => ncM_localAddition.transport jStd (u y) (η y) := by
  obtain rfl : v = fun y => ncM_localAddition.ex ⟨u y, η y⟩ := funext he
  refine ⟨fun w z hz => p1ktw_L_trM (η := fun y => η (c w y)) (hu.reg w z hz) (hv.reg w z hz),
    fun w z hz => ?_⟩
  exact (p1ktw_V_two (T := p1wiTrM) (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0)
    (fun ψ hψ hs h0 => hv.node w z hz ψ hψ hs h0)
      (Eventually.of_forall fun _ => contDiff_p1wiTrM.contDiffAt)).congr
    (Eventually.of_forall fun y => (p1wi_trM (u (c w y)) (η (c w y))).symm)

theorem p1ktw_trs_d (N : HolAutS2) (hu : P1ktwBase K c u) :
    P1ktwTrs K c u (N.φ ∘ u) fun y => N.d (u y) := by
  refine ⟨fun w z hz => p1ktw_L_smooth N.smooth_φ (hu.reg w z hz), fun w z hz => ?_⟩
  exact p1ktw_LN_of (T := fun e => fderiv ℝ (fun e : E3 => (N.φ (retr e) : E3)) e)
    (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0) (p1wi_d_smooth N.smooth_φ (u (c w z)))
    (Eventually.of_forall fun y => p1wi_hat_d N.smooth_φ (u (c w y)))

/-- Smooth maps of `S²` preserve the class of the maps. -/
theorem P1ktwBase.map {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1ktwBase K c u) :
    P1ktwBase K c (N ∘ u) := by
  refine ⟨hN.continuous.comp hu.cont, fun w z hz => p1ktw_U_smooth hN (hu.reg w z hz),
    fun w z hz ψ hψ hs h0 => ?_⟩
  have h1 : ∀ᶠ e in 𝓝 (u (c w z) : E3), e ≠ 0 :=
    isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere _)
  have h2 := (hu.node w z hz ψ hψ hs h0).comp (T := fun e => (N (retr e) : E3))
    (h1.mono fun e he => contMDiffAt_iff_contDiffAt.1
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hN).contMDiffAt.comp e
        (ncM_contMDiffAt_retr he)))
  simpa only [retr_coe, Function.comp_apply] using h2

/-- Maps which are smooth on every component. -/
theorem p1ktw_base_smooth (hu : Continuous u)
    (h : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u ∘ c w)) : P1ktwBase K c u := by
  have h1 : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y => (u (c w y) : E3)) := fun w =>
    (contMDiff_coe_sphere (m := ∞) (n := 2)).comp (h w)
  exact ⟨hu, fun w z _ => p1wi_hloc_contMDiff (h1 w), fun w z _ ψ hψ hs h0 =>
    p1ktw_V_smooth (Eventually.of_forall fun y => (h1 w).contMDiffAt) ψ hψ hs h0⟩

/-- **Composition with a complex linear family of class `K`** preserves the class `(r, δ)`. -/
theorem P1ktwOn.map (hL : P1ktwTrs K c u v L)
    (hJ : ∀ y, (L y).comp (jStd.J (u y)) = (jStd.J (v y)).comp (L y)) (h : P1ktwOn r c u δ ξ) :
    P1ktwOn r c v δ fun y => (L y).comp (ξ y) := by
  refine ⟨fun w z hz => ?_, fun w z hz => P1ktwR.mul' (hL.reg w z hz) (h.reg w z hz),
    fun w z hz => P1ktwN.mul (hL.node w z hz) (h.node w z hz)⟩
  have h1 : (jStdMap (v (c w z))).comp (L (c w z)) = (L (c w z)).comp (jStdMap (u (c w z))) :=
    (hJ (c w z)).symm
  rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc, h.anti w z hz,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]

end Trs

/-! ## 3. The class of the memoir -/

/-- **The forms of class `(r, δ)` along `u`** (memoir p. 7): anti-linear, `H^r_loc` and continuous
off the nodal points, of class `(r, δ)` at the nodal points, with the value `0` there. -/
structure P1ktForm (r : ℕ) {m : ℕ} (X : NodalSurface m) (u : X.S → S2) (δ : ℝ) (ξ : Form E2 X) :
    Prop where
  anti : ∀ x ∉ X.nodalPts, ξ x ∈ X.antiLinearForms jStd (u x) x
  reg : ∀ x ∉ X.nodalPts, X.IsFormHlocNear r u ξ x
  cont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt u x ξ) x
  node : ∀ x ∈ X.nodalPts, X.IsFormClassNear r δ u ξ x
  zero : ∀ x ∈ X.nodalPts, ξ x = 0

/-- For `r = 2` this is the class `P1WiClass`. -/
theorem p1kt_form_two {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {δ : ℝ} {ξ : Form E2 X} :
    P1ktForm 2 X u δ ξ ↔ P1WiClass X u δ ξ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩, fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩

section Comp

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {δ : ℝ} {ξ : Form E2 X}

variable {hC}

/-- The map in the chart of the target is of class `H^K` at the end. -/
lemma p1ktw_pc_mu {w : ι} {z : S2} {φ : OpenPartialHomeomorph X.S ℂ} {s₀ : ℝ}
    (P : P1WiPc hC u w z φ s₀) (hu : Continuous u) (hδ : 0 ≤ δ)
    (h : ∀ ℓ : E2 →L[ℝ] ℝ, MemH K δ fun p => β (p.1 - s₀) * ℓ (extChartAt 𝓘(ℝ, E2) (u (c w z))
      (u (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) (u (c w z)) (u (c w z)))) :
    P1ktwMu K (fun p => (u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p)) : E3)) (u (c w z)) := by
  set ψ := p1wiCc (hC.cmp w) φ with hψ
  set a := u (c w z)
  have huc : Continuous (u ∘ c w) := hu.comp (hC.cmp w).oe.continuous
  have ht0 : (0 : ℂ) ∈ ψ.target := by rw [← P.zero]; exact ψ.map_source P.src
  have hs0 : ψ.symm 0 = z := by rw [← P.zero, ψ.left_inv P.src]
  have hsc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt (p1wiSg ψ) p := fun p hp =>
    (ψ.continuousAt_symm (P.tgt p hp)).comp p1wi_contDiff_expPolar.continuous.continuousAt
  have h1 : P1ktwMu K (fun p => extChartAt 𝓘(ℝ, E2) a (u (c w (p1wiSg ψ p))))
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
theorem p1ktw_base_of (hu : Continuous u) (hδ : 0 ≤ δ)
    (hn : ∀ x ∈ X.nodalPts, X.IsClassNear (E := E2) K δ u x)
    (hr : ∀ x ∉ X.nodalPts, X.IsHlocNear (E := E2) K u x) : P1ktwBase K c u := by
  refine ⟨hu, fun w z hz => p1ktw_U_of_isHlocNear (hu.comp (hC.cmp w).oe.continuous)
    ((hC.cmp w).hloc K (hr _ hz)), fun w z hz ψ hψ hs h0 => ?_⟩
  obtain ⟨φ, hφ, s₀, h1, h2⟩ := hn _ hz
  have P := p1wi_pc_of hC hJ hφ h1
  exact p1ktw_mu_change (f := fun y => (u (c w y) : E3)) P.hol hψ P.src hs P.zero h0
    (continuous_subtype_val.comp (hu.comp (hC.cmp w).oe.continuous)).continuousAt (p1ktw_pc_mu P hu hδ h2)

include hC hJ in
/-- **The maps of class `(K, δ)`** are of the class of the calculus. -/
theorem p1kt_base_of_reg {d : ℝ} (hd : 0 ≤ d) (h : P1jcReg X K d u) : P1ktwBase K c u :=
  p1ktw_base_of hC hJ h.1 hd (fun x ⟨q, hq, hx⟩ => h.2 q hq x hx) fun x hx => h.3 x fun q hq hq' => hx ⟨q, hq, hq'⟩

include hC hJ in
/-- **On a surface with components the class of the memoir is the class of the calculus.** -/
theorem p1ktw_class_iff (hB : P1ktwBase K c u) (hδ : 0 ≤ δ) :
    P1ktForm r X u δ ξ ↔ P1ktwOn r c u δ ξ ∧ ∀ x ∈ X.nodalPts, ξ x = 0 := by
  have hcu : ∀ w, Continuous (u ∘ c w) := fun w => hB.cont.comp (hC.cmp w).oe.continuous
  have hreg : ∀ w z, c w z ∉ X.nodalPts → ((P1ktwF r (u ∘ c w) (fun y => ξ (c w y)) z ∧
      ∀ᶠ x in 𝓝 z, ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) x) ↔
      (∀ᶠ x in 𝓝 z, ContinuousAt (formAt u (c w x) ξ) (c w x)) ∧
        X.IsFormHlocNear r u ξ (c w z)) := fun w z hz => by
    rw [(hC.cmp w).formHloc]
    refine (p1ktw_F_iff (ξ := fun y => ξ (c w y)) (Eventually.of_forall fun x =>
      (hcu w).continuousAt) (hB.reg w z hz)).trans (and_congr_left fun _ => ?_)
    exact eventually_congr (Eventually.of_forall fun x => ((hC.cmp w).formAt_cont).symm)
  have hanti : ∀ w z, ξ (c w z) ∈ X.antiLinearForms jStd (u (c w z)) (c w z) ↔
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)) := fun w z => by
    rw [NodalSurface.mem_antiLinearForms, hJ]
    exact ⟨fun h => ContinuousLinearMap.ext h, fun h v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h⟩
  -- the readings
  have hT : ∀ w z, c w z ∈ X.nodalPts → ∀ φ s₀, P1WiPc hC u w z φ s₀ →
      P1ktwMu K (fun p => p1wiT1 (u (c w z)) (u (c w (p1wiSg (p1wiCc (hC.cmp w) φ) p))))
        (p1wiT1 (u (c w z)) (u (c w z))) ∧
      P1ktwMu K (fun p => p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z))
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
    have hon : ∀ w z, c w z ∉ X.nodalPts → P1ktwF r (u ∘ c w) (fun y => ξ (c w y)) z ∧
        ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z := fun w z hz => by
      have h1 := (hreg w z hz).2 ⟨(p1wi_near hC hz).mono fun y hy => h.cont _ hy, h.reg _ hz⟩
      exact ⟨h1.1, h1.2.self_of_nhds⟩
    refine ⟨⟨fun w z hz => (hanti w z).1 (h.anti _ hz), hon, fun w z hz ψ hψ hs h0 => ?_⟩, h.zero⟩
    obtain ⟨φ, hφ, s₀, h1, h2⟩ := h.node _ hz
    have P := p1wi_pc_of hC hJ hφ h1
    refine p1ktw_node_change P.hol hψ P.src hs P.zero h0 (hcu w).continuousAt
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
    have h4 : P1WiEnd r δ G := by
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

/-! ## 4. Forms read by a transport -/

section Val

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u₀ u : X.S → S2} {𝓛 𝓛i : X.S → E2 →L[ℝ] E2}

variable (hB₀ : P1ktwBase K c u₀) (hB : P1ktwBase K c u)
  (hL : ∀ y, (𝓛 y).comp (𝓛i y) = ContinuousLinearMap.id ℝ E2)
  (hL' : ∀ y, (𝓛i y).comp (𝓛 y) = ContinuousLinearMap.id ℝ E2)
  (hLJ : ∀ y, (𝓛 y).comp (jStd.J (u₀ y)) = (jStd.J (u y)).comp (𝓛 y)) (hT : P1ktwTrs K c u₀ u 𝓛)

include hC hJ hB₀ hB hL hL' hLJ hT in
/-- **`𝓛⁻¹` on the forms of class `(r, δ)`.** -/
theorem p1ktw_val_back {d : ℝ} (hd : 0 ≤ d) {ζ : Form E2 X} (h : P1ktForm r X u d ζ) :
    P1ktForm r X u₀ d fun y => (𝓛i y).comp (ζ y) := by
  rw [p1ktw_class_iff hC hJ hB hd] at h
  rw [p1ktw_class_iff hC hJ hB₀ hd]
  exact ⟨h.1.map (hT.inv hB₀ hB hL' hL) (p1wi_Li_J hL hL' hLJ), fun x hx => by
    rw [h.2 x hx, ContinuousLinearMap.comp_zero]⟩

include hC hJ hB₀ hB hLJ hT in
/-- **`𝓛` on the forms of class `(r, δ)`.** -/
theorem p1ktw_val_forth {d : ℝ} (hd : 0 ≤ d) {ζ : Form E2 X} (h : P1ktForm r X u₀ d ζ) :
    P1ktForm r X u d fun y => (𝓛 y).comp (ζ y) := by
  rw [p1ktw_class_iff hC hJ hB₀ hd] at h
  rw [p1ktw_class_iff hC hJ hB hd]
  exact ⟨h.1.map hT hLJ, fun x hx => by rw [h.2 x hx, ContinuousLinearMap.comp_zero]⟩

end Val

end GWMemoir
