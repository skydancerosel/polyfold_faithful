import GWMemoir.P1WId16

/-!
# Transports of class `3` on a surface with components, and the fibres as spaces of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8) and
Section 4.

* `P1WiTrs c u v L`: the family `L(y) : T_{u(y)} S² → T_{v(y)} S²` is of class `3` off the nodal
  points and has limits of class `H³` at the nodal points; `.comp`, `.inv`; `p1wi_trs_N`,
  `p1wi_trs_M`: the transports of the two local additions; `p1wi_trs_d`: `dN`;
* `P1WiOn.map`: composition with such a family preserves the class `(2, δ)`;
* **`P1WiAt X u δ Rep`**: the relation `Rep` between the vectors of a fibre `L` and the forms along
  `u` is, on the forms of class `(2, δ)`, the graph of a linear bijection;
* **`p1wi_at_val`**: this holds for the forms read by a transport in a fibre of block spaces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Limits of class `H³` -/

section V

variable {z : S2} {u v w : S2 → S2} {L K : S2 → E2 →L[ℝ] E2}

theorem P1WiLN.comp (hK : P1WiLN v w K z) (hL : P1WiLN u v L z) :
    P1WiLN u w (fun y => (K y).comp (L y)) z := by
  have h := (P1WiV.pair hK hL).comp (T := fun p : (E3 →L[ℝ] E3) × (E3 →L[ℝ] E3) => p.1.comp p.2)
    (Eventually.of_forall fun e => (contDiff_fst.clm_comp contDiff_snd).contDiffAt)
  exact h.congr (Eventually.of_forall fun y => (p1wiHat_comp _ _ _ _ _).symm)

theorem P1WiLN.inv (hu : P1WiV (fun y => (u y : E3)) z) (hv : P1WiV (fun y => (v y : E3)) z)
    (hL : P1WiLN u v L z) (h : ∀ x, (K x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K x) = ContinuousLinearMap.id ℝ E2) : P1WiLN v u K z := by
  have hF : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => p1wiFl p.2.1 p.2.2 p.1 :=
    contDiff_fst.add (((innerSL ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)).smulRight
      (contDiff_snd.comp contDiff_snd))
  have hG : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 =>
      (innerSL ℝ p.2.2).smulRight p.2.1 :=
    ((innerSL ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)).smulRight
      (contDiff_fst.comp contDiff_snd)
  have h1 := (P1WiV.pair hL (P1WiV.pair hu hv)).comp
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
theorem p1wi_V_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : P1WiV (fun y => (u y : E3)) z) (hv : P1WiV (fun y => (v y : E3)) z) {T : E3 × E3 → E}
    (hT : ∀ᶠ p in 𝓝 ((u z : E3), (v z : E3)), ContDiffAt ℝ ∞ T p) :
    P1WiV (fun y => T (u y, v y)) z := (P1WiV.pair hu hv).comp hT

end V

/-! ## 2. Transports on a surface with components -/

section Trs

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S}

/-- **The family `L(y) : T_{u(y)} → T_{v(y)}` is of class `3`**, with limits at the nodes. -/
structure P1WiTrs (c : ι → S2 → X.S) (u v : X.S → S2) (L : X.S → E2 →L[ℝ] E2) : Prop where
  reg : ∀ w z, c w z ∉ X.nodalPts → P1WiL (u ∘ c w) (v ∘ c w) (fun y => L (c w y)) z
  node : ∀ w z, c w z ∈ X.nodalPts → P1WiLN (u ∘ c w) (v ∘ c w) (fun y => L (c w y)) z

variable {u v e : X.S → S2} {L K : X.S → E2 →L[ℝ] E2} {δ : ℝ} {ξ : Form E2 X}

theorem P1WiTrs.comp (hK : P1WiTrs c v e K) (hL : P1WiTrs c u v L) :
    P1WiTrs c u e fun y => (K y).comp (L y) :=
  ⟨fun w z hz => (hK.reg w z hz).comp (hL.reg w z hz),
    fun w z hz => (hK.node w z hz).comp (hL.node w z hz)⟩

theorem P1WiTrs.inv (hu : P1WiBase c u) (hv : P1WiBase c v) (hL : P1WiTrs c u v L)
    (h : ∀ x, (K x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K x) = ContinuousLinearMap.id ℝ E2) : P1WiTrs c v u K :=
  ⟨fun w z hz => P1WiL.inv (hu.reg w z hz) (hv.reg w z hz) (hL.reg w z hz) (fun _ => h _)
      fun _ => h' _,
    fun w z hz => P1WiLN.inv (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0)
      (fun ψ hψ hs h0 => hv.node w z hz ψ hψ hs h0) (hL.node w z hz) (fun _ => h _) fun _ => h' _⟩

theorem p1wi_trs_N (hu : P1WiBase c u) (hv : P1WiBase c v) (η : X.S → E2)
    (he : ∀ y, v y = p1NLoc.ex ⟨u y, η y⟩) :
    P1WiTrs c u v fun y => p1NLoc.transport jStd (u y) (η y) := by
  have h1 : ∀ x, p1wiHat (u x) (v x) (p1NLoc.transport jStd (u x) (η x)) =
      p1wiTrN ((u x : E3), (v x : E3)) := fun x => by
    rw [he x]; exact (p1wi_trN (u x) (η x)).1
  have h2 : ∀ x, 1 + inner ℝ (p1lCen (u x)) (v x : E3) ≠ 0 := fun x => by
    rw [he x]; exact (p1wi_trN (u x) (η x)).2
  constructor
  · intro w z hz
    have h3 := p1wi_hloc_two (u := u ∘ c w) (v := v ∘ c w) (T := p1wiTrN) (hu.reg w z hz)
      (hv.reg w z hz) (contDiffAt_p1wiTrN (h2 (c w z)))
    exact p1wi_hloc_congr h3 (Eventually.of_forall fun y => (h1 (c w y)).symm)
  · intro w z hz
    have h3 := p1wi_V_two (u := u ∘ c w) (v := v ∘ c w) (z := z) (T := p1wiTrN) (hu.node w z hz)
      (hv.node w z hz) (contDiffAt_p1wiTrN (h2 (c w z)))
    exact P1WiV.congr h3 (Eventually.of_forall fun y => (h1 (c w y)).symm)

theorem p1wi_trs_M (hu : P1WiBase c u) (hv : P1WiBase c v) (η : X.S → E2)
    (he : ∀ y, v y = ncM_localAddition.ex ⟨u y, η y⟩) :
    P1WiTrs c u v fun y => ncM_localAddition.transport jStd (u y) (η y) := by
  obtain rfl : v = fun y => ncM_localAddition.ex ⟨u y, η y⟩ := funext he
  refine ⟨fun w z hz => p1wi_L_trM (η := fun y => η (c w y)) (hu.reg w z hz) (hv.reg w z hz),
    fun w z hz => ?_⟩
  exact (p1wi_V_two (T := p1wiTrM) (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0)
    (fun ψ hψ hs h0 => hv.node w z hz ψ hψ hs h0)
      (Eventually.of_forall fun _ => contDiff_p1wiTrM.contDiffAt)).congr
    (Eventually.of_forall fun y => (p1wi_trM (u (c w y)) (η (c w y))).symm)

theorem p1wi_trs_d (N : HolAutS2) (hu : P1WiBase c u) :
    P1WiTrs c u (N.φ ∘ u) fun y => N.d (u y) := by
  refine ⟨fun w z hz => p1wi_L_smooth N.smooth_φ (hu.reg w z hz), fun w z hz => ?_⟩
  exact p1wi_LN_of (T := fun e => fderiv ℝ (fun e : E3 => (N.φ (retr e) : E3)) e)
    (fun ψ hψ hs h0 => hu.node w z hz ψ hψ hs h0) (p1wi_d_smooth N.smooth_φ (u (c w z)))
    (Eventually.of_forall fun y => p1wi_hat_d N.smooth_φ (u (c w y)))

/-- Smooth maps of `S²` preserve the class of the maps. -/
theorem P1WiBase.map {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1WiBase c u) :
    P1WiBase c (N ∘ u) := by
  refine ⟨hN.continuous.comp hu.cont, fun w z hz => p1wi_U_smooth hN (hu.reg w z hz),
    fun w z hz ψ hψ hs h0 => ?_⟩
  have h1 : ∀ᶠ e in 𝓝 (u (c w z) : E3), e ≠ 0 :=
    isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere _)
  have h2 := (hu.node w z hz ψ hψ hs h0).comp (T := fun e => (N (retr e) : E3))
    (h1.mono fun e he => contMDiffAt_iff_contDiffAt.1
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hN).contMDiffAt.comp e
        (ncM_contMDiffAt_retr he)))
  simpa only [retr_coe, Function.comp_apply] using h2

/-- Maps which are smooth on every component. -/
theorem p1wi_base_smooth (hu : Continuous u)
    (h : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u ∘ c w)) : P1WiBase c u := by
  have h1 : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y => (u (c w y) : E3)) := fun w =>
    (contMDiff_coe_sphere (m := ∞) (n := 2)).comp (h w)
  exact ⟨hu, fun w z _ => p1wi_hloc_contMDiff (h1 w), fun w z _ ψ hψ hs h0 =>
    p1wi_V_smooth (Eventually.of_forall fun y => (h1 w).contMDiffAt) ψ hψ hs h0⟩

/-- **Composition with a complex linear family of class `3`** preserves the class `(2, δ)`. -/
theorem P1WiOn.map (hL : P1WiTrs c u v L)
    (hJ : ∀ y, (L y).comp (jStd.J (u y)) = (jStd.J (v y)).comp (L y)) (h : P1WiOn c u δ ξ) :
    P1WiOn c v δ fun y => (L y).comp (ξ y) := by
  refine ⟨fun w z hz => ?_, fun w z hz => P1WiR.mul' (hL.reg w z hz) (h.reg w z hz),
    fun w z hz => P1WiN.mul (hL.node w z hz) (h.node w z hz)⟩
  have h1 : (jStdMap (v (c w z))).comp (L (c w z)) = (L (c w z)).comp (jStdMap (u (c w z))) :=
    (hJ (c w z)).symm
  rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc, h.anti w z hz,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]

end Trs

/-! ## 3. The fibres as spaces of forms -/

section At

variable {L : Type*} [AddCommGroup L] [Module ℝ L] {m : ℕ}

/-- **A relation `Rep` between `L` and `V` which is the graph of a linear bijection** onto the
subspace `{ζ | K ζ}`. -/
structure P1WiBij {V : Type} [AddCommGroup V] [Module ℝ V] (K : V → Prop) (Rep : L → V → Prop) :
    Prop where
  cadd : ∀ {ζ ζ'}, K ζ → K ζ' → K (ζ + ζ')
  csmul : ∀ (r : ℝ) {ζ}, K ζ → K (r • ζ)
  exi : ∀ v, ∃ ζ, K ζ ∧ Rep v ζ
  sur : ∀ ζ, K ζ → ∃ v, Rep v ζ
  inj : ∀ {v ζ ζ'}, K ζ → K ζ' → Rep v ζ → Rep v ζ' → ζ = ζ'
  add : ∀ {v w ζ ζ'}, K ζ → K ζ' → Rep v ζ → Rep w ζ' → Rep (v + w) (ζ + ζ')
  smul : ∀ (r : ℝ) {v ζ}, K ζ → Rep v ζ → Rep (r • v) (r • ζ)

/-- **The relation `Rep` between a fibre `L` and the forms along `u` is a linear bijection** onto
the forms of class `(2, δ)`. -/
abbrev P1WiAt (X : NodalSurface m) (u : X.S → S2) (δ : ℝ) (Rep : L → Form E2 X → Prop) : Prop :=
  P1WiBij (V := Form E2 X) (P1WiClass X u δ) Rep

variable {X : NodalSurface m} {u : X.S → S2} {δ : ℝ} {Rep : L → Form E2 X → Prop}

lemma P1WiBij.congr {V : Type} [AddCommGroup V] [Module ℝ V] {K K' : V → Prop}
    {Rep Rep' : L → V → Prop} (h : P1WiBij K Rep) (hK : ∀ ζ, K ζ ↔ K' ζ)
    (e : ∀ v ζ, Rep v ζ ↔ Rep' v ζ) : P1WiBij K' Rep' := by
  obtain rfl : Rep = Rep' := funext fun v => funext fun ζ => propext (e v ζ)
  obtain rfl : K = K' := funext fun ζ => propext (hK ζ)
  exact h

/-- **Transport along an invertible linear map** `E : V → V'`. -/
theorem P1WiBij.map {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {K : V → Prop} {K' : V' → Prop} {Rep : L → V → Prop} {Rep' : L → V' → Prop}
    (h : P1WiBij K' Rep') (E : V → V') (E' : V' → V) (hE : ∀ ζ, E' (E ζ) = ζ)
    (hE' : ∀ ζ, E (E' ζ) = ζ) (ha : ∀ ζ ζ', E (ζ + ζ') = E ζ + E ζ')
    (hs : ∀ (r : ℝ) ζ, E (r • ζ) = r • E ζ) (hK : ∀ ζ, K ζ → K' (E ζ))
    (hK' : ∀ ζ, K' ζ → K (E' ζ)) (e : ∀ v ζ, Rep v ζ ↔ Rep' v (E ζ)) : P1WiBij K Rep := by
  have hk : ∀ ζ, K' (E ζ) → K ζ := fun ζ h => hE ζ ▸ hK' _ h
  refine ⟨fun {ζ ζ'} h1 h2 => hk _ ?_, fun r {ζ} h1 => hk _ ?_, fun v => ?_, fun ζ h1 => ?_,
    fun {v ζ ζ'} h1 h2 h3 h4 => ?_, fun {v w ζ ζ'} h1 h2 h3 h4 => (e _ _).2 ?_,
    fun r {v ζ} h1 h2 => (e _ _).2 ?_⟩
  · rw [ha]; exact h.cadd (hK _ h1) (hK _ h2)
  · rw [hs]; exact h.csmul r (hK _ h1)
  · obtain ⟨ζ, h1, h2⟩ := h.exi v
    exact ⟨E' ζ, hK' _ h1, (e _ _).2 (by rwa [hE'])⟩
  · obtain ⟨v, hv⟩ := h.sur _ (hK _ h1)
    exact ⟨v, (e _ _).2 hv⟩
  · have h5 := h.inj (hK _ h1) (hK _ h2) ((e _ _).1 h3) ((e _ _).1 h4)
    rw [← hE ζ, h5, hE]
  · rw [ha]; exact h.add (hK _ h1) (hK _ h2) ((e _ _).1 h3) ((e _ _).1 h4)
  · rw [hs]; exact h.smul r (hK _ h1) ((e _ _).1 h2)

/-- **A second fibre with maps in both directions** which respect the relations. -/
theorem P1WiBij.fib {V : Type} [AddCommGroup V] [Module ℝ V] {K : V → Prop} {M : Type*}
    [AddCommGroup M] [Module ℝ M] {Rep : L → V → Prop} {Rep' : M → V → Prop} (h : P1WiBij K Rep')
    (A : L → M) (B : M → L) (hBa : ∀ v w, B (v + w) = B v + B w)
    (hBs : ∀ (r : ℝ) v, B (r • v) = r • B v) (hA : ∀ v ζ, Rep v ζ → Rep' (A v) ζ)
    (hB : ∀ w ζ, Rep' w ζ → Rep (B w) ζ) (hex : ∀ v, ∃ ζ, Rep v ζ)
    (huniq : ∀ v w ζ, Rep v ζ → Rep w ζ → v = w) : P1WiBij K Rep := by
  have hBA : ∀ v, B (A v) = v := fun v => by
    obtain ⟨ζ, hζ⟩ := hex v
    exact huniq _ _ ζ (hB _ _ (hA _ _ hζ)) hζ
  refine ⟨h.cadd, h.csmul, fun v => ?_, fun ζ h1 => ?_,
    fun h1 h2 h3 h4 => h.inj h1 h2 (hA _ _ h3) (hA _ _ h4), fun {v w ζ ζ'} h1 h2 h3 h4 => ?_,
    fun r {v ζ} h1 h2 => ?_⟩
  · obtain ⟨ζ, h1, h2⟩ := h.exi (A v)
    exact ⟨ζ, h1, hBA v ▸ hB _ _ h2⟩
  · obtain ⟨w, hw⟩ := h.sur ζ h1
    exact ⟨B w, hB _ _ hw⟩
  · have h5 := hB _ _ (h.add h1 h2 (hA _ _ h3) (hA _ _ h4))
    rwa [hBa, hBA, hBA] at h5
  · have h5 := hB _ _ (h.smul r h1 (hA _ _ h2))
    rwa [hBs, hBA] at h5

lemma P1WiAt.congr {Rep' : L → Form E2 X → Prop} (h : P1WiAt X u δ Rep)
    (e : ∀ v ζ, Rep v ζ ↔ Rep' v ζ) : P1WiAt X u δ Rep' :=
  P1WiBij.congr h (fun _ => Iff.rfl) e

/-- **The linear isomorphism of the fibre with the forms of class `(2, δ)`.** -/
theorem P1WiAt.equiv (h : P1WiAt X u δ Rep) (S : Submodule ℝ (Form E2 X))
    (hS : ∀ ζ, ζ ∈ S ↔ P1WiClass X u δ ζ) (huniq : ∀ v w ζ, Rep v ζ → Rep w ζ → v = w) :
    ∃ e : L ≃ₗ[ℝ] S, ∀ v, Rep v (e v).1 := by
  choose f hf hr using h.exi
  let e₀ : L →ₗ[ℝ] S :=
    { toFun := fun v => ⟨f v, (hS _).2 (hf v)⟩
      map_add' := fun v w => Subtype.ext (h.inj (hf _) (h.cadd (hf v) (hf w)) (hr _)
        (h.add (hf v) (hf w) (hr v) (hr w)))
      map_smul' := fun r v => Subtype.ext (h.inj (hf _) (h.csmul r (hf v)) (hr _)
        (h.smul r (hf v) (hr v))) }
  refine ⟨LinearEquiv.ofBijective e₀ ⟨fun v w hvw => ?_, fun ζ => ?_⟩, hr⟩
  · have h1 : f v = f w := congrArg Subtype.val hvw
    exact huniq v w (f v) (hr v) (by rw [h1]; exact hr w)
  · obtain ⟨v, hv⟩ := h.sur ζ.1 ((hS _).1 ζ.2)
    exact ⟨v, Subtype.ext (h.inj (hf v) ((hS _).1 ζ.2) (hr v) hv)⟩

end At

/-! ## 4. Forms read by a transport -/

section Val

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u₀ u : X.S → S2} {A : SectionAtlas (E := E2) X u₀}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {𝓛 𝓛i : X.S → E2 →L[ℝ] E2}

lemma p1wi_off_iff (x : X.S) : (∀ q ∈ X.nodes, x ∉ q) ↔ x ∉ X.nodalPts :=
  ⟨fun h ⟨q, hq, hx⟩ => h q hq hx, fun h q hq hx => h ⟨q, hq, hx⟩⟩

include hC hJ in
/-- The forms of class `(2, δ)` along the map of the class `P1WiBase` form a linear space. -/
theorem p1wi_class_add (hB : P1WiBase c u) {d : ℝ} (hd : 0 ≤ d) {ζ ζ' : Form E2 X}
    (h : P1WiClass X u d ζ) (h' : P1WiClass X u d ζ') : P1WiClass X u d (ζ + ζ') := by
  rw [p1wi_class_iff hC hJ hB hd] at h h' ⊢
  exact ⟨h.1.add h'.1, fun x hx => by rw [Pi.add_apply, h.2 x hx, h'.2 x hx, add_zero]⟩

include hC hJ in
theorem p1wi_class_smul (hB : P1WiBase c u) {d : ℝ} (hd : 0 ≤ d) (r : ℝ) {ζ : Form E2 X}
    (h : P1WiClass X u d ζ) : P1WiClass X u d (r • ζ) := by
  rw [p1wi_class_iff hC hJ hB hd] at h ⊢
  exact ⟨h.1.smul r, fun x hx => by rw [Pi.smul_apply, h.2 x hx, smul_zero]⟩

lemma P1WiClass.anti_all {d : ℝ} {ζ : Form E2 X} (h : P1WiClass X u d ζ) (y : X.S) :
    ζ y ∈ X.antiLinearForms jStd (u y) y := by
  by_cases hy : y ∈ X.nodalPts
  · rw [h.zero y hy]; exact Submodule.zero_mem _
  · exact h.anti y hy

variable (hB₀ : P1WiBase c u₀) (hB : P1WiBase c u) (hA : P1WiAtl A)
  (hL : ∀ y, (𝓛 y).comp (𝓛i y) = ContinuousLinearMap.id ℝ E2)
  (hL' : ∀ y, (𝓛i y).comp (𝓛 y) = ContinuousLinearMap.id ℝ E2)
  (hLJ : ∀ y, (𝓛 y).comp (jStd.J (u₀ y)) = (jStd.J (u y)).comp (𝓛 y)) (hT : P1WiTrs c u₀ u 𝓛)

include hL hL' hLJ in
lemma p1wi_Li_J (y : X.S) : (𝓛i y).comp (jStd.J (u y)) = (jStd.J (u₀ y)).comp (𝓛i y) := by
  have h := congrArg (fun K => (𝓛i y).comp (K.comp (𝓛i y))) (hLJ y)
  simp only [← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.id_comp] at h
  rw [h, ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.comp_id]

include hC hJ hB₀ hB hL hL' hLJ hT in
/-- **`𝓛⁻¹` on the forms of class `(2, δ)`.** -/
theorem p1wi_val_back {d : ℝ} (hd : 0 ≤ d) {ζ : Form E2 X} (h : P1WiClass X u d ζ) :
    P1WiClass X u₀ d fun y => (𝓛i y).comp (ζ y) := by
  rw [p1wi_class_iff hC hJ hB hd] at h
  rw [p1wi_class_iff hC hJ hB₀ hd]
  exact ⟨h.1.map (hT.inv hB₀ hB hL' hL) (p1wi_Li_J hL hL' hLJ), fun x hx => by
    rw [h.2 x hx, ContinuousLinearMap.comp_zero]⟩

include hC hJ hB₀ hB hLJ hT in
/-- **`𝓛` on the forms of class `(2, δ)`.** -/
theorem p1wi_val_forth {d : ℝ} (hd : 0 ≤ d) {ζ : Form E2 X} (h : P1WiClass X u₀ d ζ) :
    P1WiClass X u d fun y => (𝓛 y).comp (ζ y) := by
  rw [p1wi_class_iff hC hJ hB₀ hd] at h
  rw [p1wi_class_iff hC hJ hB hd]
  exact ⟨h.1.map hT hLJ, fun x hx => by rw [h.2 x hx, ContinuousLinearMap.comp_zero]⟩

include hC hJ hB₀ hA in
/-- **The vectors of the fibre are the forms of class `(2, δ₀)`** along the central map. -/
theorem p1wi_fib_to {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    ∃ F : Form E2 X, P1WiClass X u₀ (δ 0) F ∧ IsFormRep F v := by
  obtain ⟨F, ha, hr⟩ := p1bz9_ex_form hv
  obtain ⟨F', h1, h2, h3⟩ := p1wi_on_of_rep hC hJ hB₀ hA hr fun w z hz => by
    have h := ha (c w z) ((p1wi_off_iff _).2 hz)
    rw [NodalSurface.mem_antiLinearForms, hJ] at h
    exact ContinuousLinearMap.ext h
  exact ⟨F', (p1wi_class_iff hC hJ hB₀ h0).2 ⟨h1, h2⟩, h3⟩

include hC hJ hB₀ hA in
theorem p1wi_fib_from {F : Form E2 X} (h : P1WiClass X u₀ (δ 0) F) :
    ∃ v : (fibreBlocks A δ h0 hmono) 0, v ∈ fibreSpace jStd A δ h0 hmono ∧ IsFormRep F v := by
  obtain ⟨v, hv⟩ := p1wi_rep_of_on (hmono := hmono) (h0 := h0) hC hJ hB₀ hA
    ((p1wi_class_iff hC hJ hB₀ h0).1 h).1
  exact ⟨v, formsSub_le jStd A δ h0 hmono ⟨F, fun y hy => h.anti y ((p1wi_off_iff y).1 hy), hv⟩, hv⟩

include hC hJ hB₀ hA in
theorem p1wi_fib_inj {v : (fibreBlocks A δ h0 hmono) 0} {F F' : Form E2 X}
    (h : P1WiClass X u₀ (δ 0) F) (h' : P1WiClass X u₀ (δ 0) F') (hv : IsFormRep F v)
    (hv' : IsFormRep F' v) : F = F' := by
  rw [p1wi_class_iff hC hJ hB₀ h0] at h h'
  exact p1wi_on_unique hC hJ hA h.1 h'.1 hv hv' h.2 h'.2

include hC hJ hB₀ hB hA hL hL' hLJ hT in
/-- **The realisation by a transport `𝓛` is a linear bijection** onto the forms of class `(2, δ₀)`
along `u`. -/
theorem p1wi_at_val {L : Type*} [AddCommGroup L] [Module ℝ L]
    (rd : L →ₗ[ℝ] (fibreBlocks A δ h0 hmono) 0)
    (hrd : ∀ v, v ∈ fibreSpace jStd A δ h0 hmono ↔ ∃ l, rd l = v) :
    P1WiAt X u (δ 0) fun (l : L) ζ => (∀ y, ζ y ∈ X.antiLinearForms jStd (u y) y) ∧
      IsFormRep (fun y => (𝓛i y).comp (ζ y)) (rd l) where
  cadd h h' := p1wi_class_add hC hJ hB h0 h h'
  csmul r _ h := p1wi_class_smul hC hJ hB h0 r h
  exi l := by
    obtain ⟨F, h1, h2⟩ := p1wi_fib_to hC hJ hB₀ hA ((hrd _).2 ⟨l, rfl⟩)
    have h3 := p1wi_val_forth hC hJ hB₀ hB hLJ hT h0 h1
    refine ⟨_, h3, h3.anti_all, ?_⟩
    have e : (fun y => (𝓛i y).comp ((𝓛 y).comp (F y))) = F := funext fun y => by
      rw [← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.id_comp]
    rw [e]; exact h2
  sur ζ h := by
    obtain ⟨v, hv, hr⟩ := p1wi_fib_from (hmono := hmono) (h0 := h0) hC hJ hB₀ hA
      (p1wi_val_back hC hJ hB₀ hB hL hL' hLJ hT h0 h)
    obtain ⟨l, rfl⟩ := (hrd v).1 hv
    exact ⟨l, h.anti_all, hr⟩
  inj {l ζ ζ'} h h' hr hr' := by
    have h1 := p1wi_fib_inj hC hJ hB₀ hA (p1wi_val_back hC hJ hB₀ hB hL hL' hLJ hT h0 h)
      (p1wi_val_back hC hJ hB₀ hB hL hL' hLJ hT h0 h') hr.2 hr'.2
    funext y
    have h2 := congrArg (fun T => (𝓛 y).comp T) (congrFun h1 y)
    simp only [← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp] at h2
    exact h2
  add {v w ζ ζ'} h h' hr hr' := by
    refine ⟨(p1wi_class_add hC hJ hB h0 h h').anti_all, ?_⟩
    have e : (fun y => (𝓛i y).comp ((ζ + ζ') y)) =
        (fun y => (𝓛i y).comp (ζ y)) + fun y => (𝓛i y).comp (ζ' y) :=
      funext fun y => ContinuousLinearMap.comp_add _ _ _
    rw [e, map_add]; exact hr.2.add hr'.2
  smul r v ζ h hr := by
    refine ⟨(p1wi_class_smul hC hJ hB h0 r h).anti_all, ?_⟩
    have e : (fun y => (𝓛i y).comp ((r • ζ) y)) = r • fun y => (𝓛i y).comp (ζ y) :=
      funext fun y => ContinuousLinearMap.comp_smul _ _ _
    rw [e, map_smul]; exact hr.2.smul r

end Val

end GWMemoir
