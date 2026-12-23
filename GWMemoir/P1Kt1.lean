import GWMemoir.P1Hi2

/-!
# Sections and maps of class `(k, δ)`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3),
Theorem 1.7 and §3.1 (p. 66).  `GWMemoir.P1Hi2` treats maps `w` of class `(3, δ₀)` near a centre
`u₀` and the sections `ξ = ex_{u₀}⁻¹ ∘ w`, `ex = p1NLoc`.  This file has the same statements for
the classes `(k, δ)` with any `k ≥ 3`, which give the levels `m = k - 3`:

* **`p1kt_end_comp`**, **`p1kt_end_map`**: the class `(k, δ)` at an end is preserved by smooth maps,
  and may be read in any holomorphic coordinate and any chart of `S²`;
* **`p1kt_sec_hloc`**, **`p1kt_neck_end`**: if `u₀` and `w` are of class `(k, δ)`, so is the section
  `ex_{u₀}⁻¹ ∘ w`;
* **`p1kt_disc`**, **`p1kt_neck`**: the representatives of the atlas then lie in
  `H^{k,δ}(ℝ × S¹)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR (areaR_exists_s_mem)

variable {K : ℕ} (hK : 3 ≤ K)

/-! ## 1. The local class `H^k_loc` -/

section Hloc

variable {m : ℕ} {X : NodalSurface m}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

lemma p1kt_sobInvHloc_congr {f g : X.S → F} {y₀ : X.S} (hf : SobInvHloc K f y₀)
    (h : f =ᶠ[𝓝 y₀] g) : SobInvHloc K g y₀ := by
  refine SobInvAt.congr hf ?_
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y₀) :=
    continuousAt_extChartAt_symm y₀
  have h' : ∀ᶠ y in 𝓝 ((extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y₀)), f y = g y := by
    rw [extChartAt_to_inv]; exact h
  filter_upwards [hc.eventually h'] with x hx
  exact hx

include hK in
/-- A map which is smooth near `y₀` is of class `H^k_loc` at `y₀`. -/
lemma p1kt_sobInvHloc_of_smooth {f : X.S → F} {y₀ : X.S} {O : Set X.S} (hO : IsOpen O)
    (hy : y₀ ∈ O) (hf : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y) : SobInvHloc K f y₀ := by
  set κ := extChartAt 𝓘(ℝ, E2) y₀ with hκ
  set U : Set E2 := κ.target ∩ κ.symm ⁻¹' O with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hO
  have hκU : κ y₀ ∈ U := ⟨mem_extChartAt_target y₀, by
    rw [mem_preimage, extChartAt_to_inv]; exact hy⟩
  have hT : ∀ x ∈ U, ContDiffAt ℝ ∞ (f ∘ κ.symm) x := fun x hx =>
    contMDiffAt_iff_contDiffAt.1 ((hf _ hx.2).comp x
      (((contMDiffOn_extChartAt_symm y₀) x hx.1).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hx.1)))
  exact nodeQH_sobInvAt_comp hK (p1sr_sobInvAt_id (k := K) (κ y₀)) hUo hκU hT

/-- The pair of two maps of class `H^k_loc`. -/
lemma p1kt_sobInvHloc_pair {a : X.S → F} {b : X.S → F₂} {y₀ : X.S} (ha : SobInvHloc K a y₀)
    (hb : SobInvHloc K b y₀) : SobInvHloc K (fun y => (a y, b y)) y₀ := by
  have h1 := p1sr_sobInvAt_clm ha (ContinuousLinearMap.inl ℝ F F₂)
  have h2 := p1sr_sobInvAt_clm hb (ContinuousLinearMap.inr ℝ F F₂)
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp

include hK in
/-- Composition with a map smooth on an open set. -/
lemma p1kt_sobInvHloc_smooth_comp [FiniteDimensional ℝ F] {G : X.S → F} {y₀ : X.S}
    (hG : SobInvHloc K G y₀) {T : F → F₂} {U : Set F} (hU : IsOpen U) (hGU : G y₀ ∈ U)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) : SobInvHloc K (fun y => T (G y)) y₀ :=
  nodeQH_sobInvAt_comp hK hG hU (by
    rw [Function.comp_apply, extChartAt_to_inv]; exact hGU) hT

include hK in
/-- **The class `H^k_loc` of a continuous map to `S²`** in charts. -/
theorem p1kt_hloc_of_isHlocNear {u : X.S → S2} (hu : Continuous u) {x : X.S}
    (h : X.IsHlocNear (E := E2) K u x) : SobInvHloc K (fun y => (u y : E3)) x := by
  have h1 := p1jc_sobInvHloc hu h
  have h2 := p1kt_sobInvHloc_smooth_comp hK h1 isOpen_univ (mem_univ _) (T := s2Inc (u x))
    fun _ _ => (contDiff_s2Inc _).contDiffAt
  refine p1kt_sobInvHloc_congr h2 ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (u x))] with y hy
  exact congrArg Subtype.val ((extChartAt 𝓘(ℝ, E2) (u x)).left_inv hy)

end Hloc

/-! ## 2. The class `(k, δ)` at a nodal point -/

section End

local notation "β" => Real.smoothTransition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {δ : ℝ}

include hK in
/-- **The class `(k, δ)` at the end of a half cylinder is preserved by smooth maps.** -/
theorem p1kt_end_comp {F : ℝ × ℝ → V} {F₀ : V}
    (hlim : ∀ U ∈ 𝓝 F₀, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → F p ∈ U)
    (hF : P1WiEnd K δ fun p => F p - F₀) {T : V → G}
    (hT : ∀ᶠ y in 𝓝 F₀, ContDiffAt ℝ ∞ T y) : P1WiEnd K δ fun p => T (F p) - T F₀ := by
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
  have hFlH : ∀ l, P1WiH K δ (Fl l) := fun l => h3 s₀ le_rfl (ℓl l)
  have hFlc : ∀ l, Continuous (Fl l) := fun l => p1wi_rd_cont (f := fun p => ℓl l (F p - F₀))
    (fun p hp => (ℓl l).continuous.continuousAt.comp (h1 p hp)) le_rfl
  have hFlp : ∀ l, ∀ s t, Fl l (s, t + 1) = Fl l (s, t) := fun l =>
    p1wi_rd_per (F := fun p => F p - F₀) h2 le_rfl (ℓl l)
  have hcomp := nodeQH_memH_comp hK hδ hg hg0 hFlc
    (fun l => ((hFlH l).mono (by omega)).bdd (hFlc l) (hFlp l)) fun l => (hFlH l).memH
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

include hK in
/-- **The map at a nodal point, in any holomorphic coordinate and any chart of `S²`**, is of class
`(k, δ)`. -/
theorem p1kt_end_map (hδ : 0 ≤ δ) (hf : P1jcReg X K δ f) {x : X.S} (hx : x ∈ X.nodalPts)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {Z : S2}
    (hZ : f x ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    P1WiEnd K δ fun p => extChartAt 𝓘(ℝ, E2) Z (f (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) Z (f x) := by
  obtain ⟨q, hq, hxq⟩ := hx
  obtain ⟨φ', hφ', s₀, hs, hH⟩ := hf.nodal q hq x hxq
  set ψa := extChartAt 𝓘(ℝ, E2) (f x) with hψa
  have h1 : P1WiEnd K δ fun p => ψa (f (X.polar φ' p)) - ψa (f x) := by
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
  have h2 : P1WiEnd K δ fun p => ψa (f (X.polar φ p)) - ψa (f x) := by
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
  have h4 := p1kt_end_comp hK (F := fun p => ψa (f (X.polar φ p))) (F₀ := ψa (f x))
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

/-! ## 3. The section `ex_{u₀}⁻¹ ∘ w` and its blocks -/

section Sec

local notation "β" => Real.smoothTransition

variable {m : ℕ} {X : NodalSurface m} {u₀ w : X.S → S2} {δ : ℝ}
  {A : SectionAtlas (E := E2) X u₀} (hA : P1hiAt A)
variable (hu : P1jcReg X K δ u₀) (hr : P1jcReg X K δ w) (hw : ∀ y, w y ∈ p1NLocImg (u₀ y))

include hK in
include hu hr hw in
/-- **The section is of class `H^k_loc` off the nodal points.** -/
theorem p1kt_sec_hloc {x : X.S} (hx : x ∉ X.nodalPts) {Z : S2}
    (hZ : u₀ x ∈ (extChartAt 𝓘(ℝ, E2) Z).source) :
    SobInvHloc K (fun y => tangentCoordChange 𝓘(ℝ, E2) (u₀ y) Z (u₀ y) (p1hiSec u₀ w y)) x := by
  have hx' : ∀ p ∈ X.nodes, x ∉ p := fun p hp h => hx ⟨p, hp, h⟩
  have h1 := p1kt_sobInvHloc_pair (p1kt_hloc_of_isHlocNear hK hu.continuous (hu.regular x hx'))
    (p1kt_hloc_of_isHlocNear hK hr.continuous (hr.regular x hx'))
  refine p1kt_sobInvHloc_congr (p1kt_sobInvHloc_smooth_comp hK h1 (isOpen_p1hiDm Z)
    (p1hi_mem_dm hZ (hw x)) fun p hp => p1hiR_smooth hp) ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) Z).mem_nhds hZ)] with y hy
  exact (p1hi_read hy (hw y)).symm

/-- The local class read in a disc of the strip. -/
lemma p1kt_disc_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hT : ChartsOnto X)
    {f : X.S → V} {c : X.S} {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ} (h : SobInvHloc K f (X.discPt c ε p)) :
    SobInvAt saGL K (fun p => f (X.discPt c ε p)) p := by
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
lemma p1kt_polar_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X.S → V} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {s₀ : ℝ} {p : ℝ × ℝ}
    (hp : expPolar (p.1 + s₀, p.2) ∈ φ.target) (h : SobInvHloc K f (X.polar φ (p.1 + s₀, p.2))) :
    SobInvAt saGL K (fun p => f (X.polar φ (p.1 + s₀, p.2))) p := by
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

include hK hA hu hr hw in
/-- **The disc representatives lie in `H^{k,δ'}`.** -/
theorem p1kt_disc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) {δ' : ℝ} (hδ : 0 ≤ δ') :
    ∃ v : H K hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k (p1hiSec u₀ w) := by
  refine gwIsoIL_good (k := K) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp only [discRep, discCut_eq_zero hx, zero_mul]) (fun p hp => ?_) hδ
  have h1 := p1kt_sec_hloc hK hu hr hw (hA.avoid i p hp) (hA.disc i p (closedDisc_sub_KP hp))
  have h2 := gwIsoIR_sobInvAt_clm (p1kt_disc_read hA.onto (A.ε_pos i).ne' h1) (crdL k)
  exact (h2.smul (h := discCut) (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)).congr
    (Eventually.of_forall fun q => rfl)

include hK in
include hA hu hr hw in
/-- **The neck reading is of class `(k, δ)` at the end.** -/
theorem p1kt_neck_end (hδ : 0 ≤ δ) (j : Fin A.nn) : P1WiEnd K δ (p1hiNk A w j) := by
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
  have h1 := p1kt_end_map hK hδ hu hx hφ (Z := pt 2) (by rw [hu2]; exact hs2)
  have h2 := p1kt_end_map hK hδ hr hx hφ (Z := pt 2) hwx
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
  have h4 : P1WiEnd K δ fun q => tangentCoordChange 𝓘(ℝ, E2) (u₀ (X.polar φ q)) (pt 2 : S2)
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

include hK hA hu hr hw in
/-- **The neck representatives lie in `H^{k,δ}`.** -/
theorem p1kt_neck (hδ : 0 ≤ δ) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    ∃ v : H K hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep A j k (p1hiSec u₀ w) := by
  obtain ⟨s₀, -, -, h3⟩ := p1kt_neck_end hK hA hu hr hw hδ j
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
  have hloc : ∀ p, SobInvAt saGL K F p := by
    intro p
    by_cases hp : 0 ≤ p.1
    · have hp' : A.s0 j ≤ (p.1 + A.s0 j, p.2).1 := by simpa using hp
      obtain ⟨h4, h5⟩ := A.neck_chart j _ hp'
      rw [hA.node2 j] at h5
      have h6 := p1kt_sec_hloc hK hu hr hw (hA.neck j _ hp') h5
      have h7 := gwIsoIR_sobInvAt_clm (p1kt_polar_read (p1jc_holChart (A.isHol j)) h4 h6) (crdL k)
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

end Sec

end GWMemoir
