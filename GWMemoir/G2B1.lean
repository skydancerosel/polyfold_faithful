import GWMemoir.G1YA4
import GWMemoir.P1WId23
import GWMemoir.LinearModelFredholm

/-!
# Derivatives of maps of class `H^k` on the torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8), for maps
`S¹ × S¹ → E` into a finite-dimensional vector space.

* **`g2b_fd_scalar`**, **`g2b_fd`**: the derivative of a map of class `k + 1` (`SobInvAt`), `k ≥ 2`,
  is of class `k`;
* `g2b_D v f`: the derivative of `f : S¹ × S¹ → E` in the direction `v ∈ ℝ²`; it is read on the lift
  `f ∘ g1ya_mk` (`g2b_D_mk`);
* **`g2b_D_mem`**: `f ∈ H^{k+1}(S¹ × S¹, E)` gives `∂_v f ∈ H^k(S¹ × S¹, E)`, `k ≥ 2`;
* `g2b_lift_contDiff_one`, **`g2b_lift_contDiff`**: the lifts of maps of class `H³` are `C¹`, those
  of maps which are of every class are smooth; `g2b_mem_of_smooth`: the converse;
* **`g2b_dbar τ J f`**: the operator
  `½ (∂_s f + J ∂_t f) = ½ ((1/Re τ) ∂_p f - (Im τ/Re τ) ∂_q f + J ∂_q f)`,
  where `ζ = s + it = p τ + q i`; `g2b_dbar_pi`: read on `ζ ↦ f (g1ya_pi τ ζ)` it is
  `½ (∂_s + J ∂_t)`.  For the `(0,1)`-form `∂̄_J f` it is the value on `∂_s`, which is the
  coefficient of `dζ̄`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The derivative loses one class -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : (ℝ × ℝ) ≃L[ℝ] V} {k : ℕ}

/-- The continuous periodic representative of an element of `H²` which is represented in `H^k` is
of class `k`. -/
lemma g2b_repH_class {δ : ℝ} {hδ : 0 ≤ δ} (u : H 2 hδ) (u' : H k hδ) (h : H.val u' = H.val u)
    (z : ℝ × ℝ) : SobInvAt saGL k (gwIsoQ_repH u) z :=
  gwIsoQOS_rep_sobInvAt u' (gwIsoQ_repH_continuous u) (gwIsoQ_repH_per u)
    (by rw [h]; exact gwIsoQ_repH_ae u) z

/-- **The derivative of a function of class `k + 1` is of class `k`**, `k ≥ 2`. -/
theorem g2b_fd_scalar (hk : 2 ≤ k) {g : V → ℝ} {w : V} {O : Set V} (hO : O ∈ 𝓝 w)
    (hgc : ContinuousOn g O) (h : SobInvAt L (k + 1) g w) (v : V) :
    SobInvAt L k (fun x => fderiv ℝ g x v) w := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  set c : ℝ := r / (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := nhdsWithin_le_nhds (gt_mem_nhds hcpos)
  obtain ⟨ε, ⟨hgood, hεc⟩, hε0⟩ := ((h.2.and hev).and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε := hε0
  have hpl : ∀ p ∈ areaHDisc, sobInv_pl L w ε p ∈ O := by
    intro p hp
    apply hrO
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (sobInv_norm_pl_sub L w (areaHDisc_sub_K hp) hε0'.le) ?_
    have hL := norm_nonneg (L : (ℝ × ℝ) →L[ℝ] V)
    calc ε * ‖(L : (ℝ × ℝ) →L[ℝ] V)‖ ≤ ε * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr; simp
      _ < c * (‖(L : (ℝ × ℝ) →L[ℝ] V)‖ + 1) := by gcongr
      _ = r := by rw [hc]; field_simp
  have hplc : Continuous (sobInv_pl L w ε) := (sobInv_contDiff_pl L w ε).continuous
  obtain ⟨b, hb⟩ := hgood (ContinuousLinearMap.id ℝ ℝ)
  set a : H 3 (le_refl (0 : ℝ)) := inclH le_rfl le_rfl (by omega : 3 ≤ k + 1) le_rfl b with hadef
  have ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] sobInv_cut L g (ContinuousLinearMap.id ℝ ℝ) w ε := hb
  have hstrip : areaHDisc ⊆ openStrip := areaHDisc_sub
  have hd := p1wi_H3_d a ha isOpen_areaHDisc hstrip
    ((sobInv_contDiff_χ.continuous.continuousOn).mul (hgc.comp hplc.continuousOn hpl))
  have hone : EqOn (fun p => g (sobInv_pl L w ε p))
      (sobInv_cut L g (ContinuousLinearMap.id ℝ ℝ) w ε) areaHDisc := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 := le_of_lt hp
    simp [sobInv_cut, sobInv_χ_eq_one hp']
  set M : V →L[ℝ] ℝ × ℝ := (L.symm : V →L[ℝ] ℝ × ℝ).comp (ε⁻¹ • ContinuousLinearMap.id ℝ V) with hM
  have hMd : ∀ x, HasFDerivAt (sobInv_plInv L w ε) M x := fun x => by
    have h1 : HasFDerivAt (fun v : V => ε⁻¹ • (v - w)) (ε⁻¹ • ContinuousLinearMap.id ℝ V) x :=
      ((hasFDerivAt_id x).sub_const w).const_smul ε⁻¹
    exact (((L.symm : V →L[ℝ] ℝ × ℝ).hasFDerivAt).comp x h1).add_const _
  have hz : sobInv_plInv L w ε w = ((0 : ℝ), (1 / 2 : ℝ)) := by simp [sobInv_plInv]
  have hIc : Continuous (sobInv_plInv L w ε) := (sobInv_contDiff_plInv L w ε).continuous
  have hcmp : ∀ (u : H 2 (le_refl (0 : ℝ))) (u' : H k (le_refl (0 : ℝ))), H.val u' = H.val u →
      SobInvAt L k (fun x => gwIsoQ_repH u (sobInv_plInv L w ε x)) w := fun u u' hu =>
    SobInvAt.comp (φ := sobInv_pl L w ε) (g2b_repH_class u u' hu (0, 1 / 2)) hz
      (Eventually.of_forall fun y => ⟨(sobInv_contDiff_plInv L w ε).contDiffAt,
        sobInv_pl_plInv L w hε0'.ne' y,
        (sobInv_contDiff_pl L w ε).contDiffAt.differentiableAt (by simp)⟩)
  refine ((gwIsoIR_sobInvAt_clm (hcmp (dsH 2 (le_refl (0 : ℝ)) a) (dsH k (le_refl (0 : ℝ)) b)
      (val_dsH_eq b a rfl)) ((M v).1 • ContinuousLinearMap.id ℝ ℝ)).add
    (gwIsoIR_sobInvAt_clm (hcmp (dtH 2 (le_refl (0 : ℝ)) a) (dtH k (le_refl (0 : ℝ)) b)
      (val_dtH_eq b a rfl)) ((M v).2 • ContinuousLinearMap.id ℝ ℝ))).congr ?_
  have hn : ∀ᶠ x in 𝓝 w, sobInv_plInv L w ε x ∈ areaHDisc :=
    hIc.continuousAt.preimage_mem_nhds (by
      rw [hz]; exact isOpen_areaHDisc.mem_nhds areaHDisc_center)
  filter_upwards [hn] with x hx
  have h1 := ((hd _ hx).congr_of_eventuallyEq
    (hone.eventuallyEq_of_mem (isOpen_areaHDisc.mem_nhds hx))).comp x (hMd x)
  have e : (fun p => g (sobInv_pl L w ε p)) ∘ sobInv_plInv L w ε = g := by
    funext y; simp [sobInv_pl_plInv L w hε0'.ne']
  rw [e] at h1
  rw [h1.fderiv]
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- **The derivative of a map of class `k + 1` in a fixed direction is of class `k`**, `k ≥ 2`. -/
theorem g2b_fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hk : 2 ≤ k) {g : V → E} {w : V} {O : Set V} (hO : O ∈ 𝓝 w) (hgc : ContinuousOn g O)
    (h : SobInvAt L (k + 1) g w) (v : V) : SobInvAt L k (fun x => fderiv ℝ g x v) w := by
  have hC : ∀ᶠ x in 𝓝 w, DifferentiableAt ℝ g x :=
    ((areaH_contDiffAt_of_sobInvAt L (by omega) hO hgc h).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  refine p1wi_of_coord fun i => ?_
  refine (g2b_fd_scalar hk hO ((p1wiCo E i).continuous.comp_continuousOn hgc)
    (p1wi_coord h i) v).congr (hC.mono fun x hx => ?_)
  exact congrArg (fun T : V →L[ℝ] ℝ => T v)
    ((p1wiCo E i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv

end Plane

/-! ## 2. Derivatives on `S¹ × S¹` -/

section Torus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `f : S¹ × S¹ → F` in the direction `v ∈ ℝ²`. -/
def g2b_D (v : ℝ × ℝ) (f : G1yaT → F) (t : G1yaT) : F :=
  fderiv ℝ (fun q : ℝ × ℝ => f (t + g1ya_mk q)) 0 v

/-- `∂_v f` is read on the lift. -/
lemma g2b_D_mk (v : ℝ × ℝ) (f : G1yaT → F) (p : ℝ × ℝ) :
    g2b_D v f (g1ya_mk p) = fderiv ℝ (fun q => f (g1ya_mk q)) p v := by
  have e : (fun q : ℝ × ℝ => f (g1ya_mk p + g1ya_mk q)) = fun q => f (g1ya_mk (p + q)) := by
    funext q; simp only [g1ya_mk_add]
  have h := fderiv_comp_add_left (𝕜 := ℝ) (f := fun q => f (g1ya_mk q)) (x := (0 : ℝ × ℝ)) p
  rw [add_zero] at h
  rw [g2b_D, e, h]

/-- The lift of `f` is `C¹`. -/
def G2bC1 (f : G1yaT → F) : Prop := ContDiff ℝ 1 fun q => f (g1ya_mk q)

/-- The lift of `f` is smooth. -/
def G2bSm (f : G1yaT → F) : Prop := ContDiff ℝ ∞ fun q => f (g1ya_mk q)

lemma G2bSm.c1 {f : G1yaT → F} (h : G2bSm f) : G2bC1 f := ContDiff.of_le h (by simp)

lemma G2bC1.diff {f : G1yaT → F} (h : G2bC1 f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => f (g1ya_mk q)) p := ContDiff.differentiable h (by simp) p

lemma g2b_continuous_of_lift {f : G1yaT → F} (h : Continuous fun q => f (g1ya_mk q)) :
    Continuous f :=
  (g1ya_mk_isOpenMap.isQuotientMap g1ya_mk_continuous g1ya_mk_surjective).continuous_iff.2 h

lemma G2bC1.cont {f : G1yaT → F} (h : G2bC1 f) : Continuous f :=
  g2b_continuous_of_lift (ContDiff.continuous h)

lemma G2bC1.D_cont {f : G1yaT → F} (h : G2bC1 f) (v : ℝ × ℝ) : Continuous (g2b_D v f) := by
  refine g2b_continuous_of_lift ?_
  simp only [g2b_D_mk]
  exact (ContDiff.continuous_fderiv h (by simp)).clm_apply continuous_const

lemma G2bSm.D {f : G1yaT → F} (h : G2bSm f) (v : ℝ × ℝ) : G2bSm (g2b_D v f) := by
  unfold G2bSm
  simp only [g2b_D_mk]
  exact (ContDiff.fderiv_right h (m := ∞) (by simp)).clm_apply contDiff_const

lemma g2b_D_add {f g : G1yaT → F} (hf : G2bC1 f) (hg : G2bC1 g) (v : ℝ × ℝ) :
    g2b_D v (f + g) = g2b_D v f + g2b_D v g := by
  funext t
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  simp only [Pi.add_apply, g2b_D_mk]
  rw [fderiv_fun_add (hf.diff p) (hg.diff p)]
  rfl

lemma g2b_D_smul {f : G1yaT → F} (hf : G2bC1 f) (c : ℝ) (v : ℝ × ℝ) :
    g2b_D v (c • f) = c • g2b_D v f := by
  funext t
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  simp only [Pi.smul_apply, g2b_D_mk]
  rw [fderiv_fun_const_smul (hf.diff p)]
  rfl

lemma g2b_D_const (e : F) (v : ℝ × ℝ) : g2b_D v (fun _ => e) = 0 := by
  funext t
  simp [g2b_D]

/-- `∂_v` is linear in `v`. -/
lemma g2b_D_dir (a b : ℝ) (f : G1yaT → F) (t : G1yaT) :
    g2b_D (a, b) f t = a • g2b_D (1, 0) f t + b • g2b_D (0, 1) f t := by
  unfold g2b_D
  rw [← map_smul, ← map_smul, ← map_add]
  simp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `∂_v` commutes with fixed linear maps. -/
lemma g2b_D_clm {f : G1yaT → F} (hf : G2bC1 f) (T : F →L[ℝ] G) (v : ℝ × ℝ) (t : G1yaT) :
    g2b_D v (fun t => T (f t)) t = T (g2b_D v f t) := by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  rw [g2b_D_mk, g2b_D_mk]
  exact congrArg (fun S : (ℝ × ℝ) →L[ℝ] G => S v)
    (T.hasFDerivAt.comp p (hf.diff p).hasFDerivAt).fderiv

lemma G2bC1.clm {f : G1yaT → F} (hf : G2bC1 f) (T : F →L[ℝ] G) : G2bC1 fun t => T (f t) :=
  T.contDiff.comp hf

lemma G2bSm.clm {f : G1yaT → F} (hf : G2bSm f) (T : F →L[ℝ] G) : G2bSm fun t => T (f t) :=
  T.contDiff.comp hf

/-- **The derivatives along a linear covering**: for `ψ : W → ℝ²` linear,
`D(f ∘ [ψ])(x) w = ∂_{ψ w} f ([ψ x])`. -/
lemma g2b_D_lin {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : G1yaT → F}
    (hf : G2bC1 f) (ψ : W →L[ℝ] ℝ × ℝ) (x : W) :
    HasFDerivAt (fun x => f (g1ya_mk (ψ x)))
      ((fderiv ℝ (fun q => f (g1ya_mk q)) (ψ x)).comp ψ) x :=
  (hf.diff (ψ x)).hasFDerivAt.comp x ψ.hasFDerivAt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

lemma g2b_Hk_mono {m : ℕ} (h : m ≤ k) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E k) :
    f ∈ g1ya_Hk E m := fun p => p1wi_mono h (hf p)

/-- **`H³(S¹ × S¹) ⊂ C¹`.** -/
theorem g2b_lift_contDiff_one (hk : 3 ≤ k) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E k) : G2bC1 f :=
  contDiff_iff_contDiffAt.2 fun p => areaH_contDiffAt_of_sobInvAt saGL hk univ_mem
    ((g1ya_Hk_continuous hf).comp g1ya_mk_continuous).continuousOn (hf p)

/-- **The derivatives of a map of class `H^{k+1}` are of class `H^k`**, `k ≥ 2`. -/
theorem g2b_D_mem (hk : 2 ≤ k) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E (k + 1)) (v : ℝ × ℝ) :
    g2b_D v f ∈ g1ya_Hk E k := fun p => by
  refine (g2b_fd hk univ_mem ((g1ya_Hk_continuous hf).comp g1ya_mk_continuous).continuousOn
    (hf p) v).congr (Eventually.of_forall fun q => ?_)
  exact (g2b_D_mk v f q).symm

/-- A map with smooth lift is of every class. -/
theorem g2b_mem_of_smooth {f : G1yaT → E} (hf : G2bSm f) (k : ℕ) : f ∈ g1ya_Hk E k :=
  fun _ => p1wi_smooth (Eventually.of_forall fun _ => ContDiff.contDiffAt hf)

lemma g2b_clm_mem (T : E →L[ℝ] E) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E k) :
    (fun t => T (f t)) ∈ g1ya_Hk E k := fun p => gwIsoIR_sobInvAt_clm (hf p) T

lemma g2b_const_mem (e : E) : (fun _ => e) ∈ g1ya_Hk E k := fun p => sobInvAt_const saGL e p

/-- **A map of every class `H^k` has a smooth lift.** -/
theorem g2b_lift_contDiff {f : G1yaT → E} (hf : ∀ k, f ∈ g1ya_Hk E k) : G2bSm f := by
  have key : ∀ (n : ℕ) (f : G1yaT → E), (∀ k, f ∈ g1ya_Hk E k) →
      ContDiff ℝ n fun q => f (g1ya_mk q) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      exact contDiff_zero.2 ((g1ya_Hk_continuous (hf 3)).comp g1ya_mk_continuous)
    | succ n ih =>
      intro f hf
      have h1 := g2b_lift_contDiff_one le_rfl (hf 3)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨ContDiff.differentiable h1 (by simp), by simp, fun v => ?_⟩
      have h2 := ih (g2b_D v f) fun k => g2b_Hk_mono (le_max_left k 2)
        (g2b_D_mem (le_max_right k 2) (hf _) v)
      simpa only [g2b_D_mk] using h2
  exact contDiff_infty.2 fun n => key n f hf

end Torus

/-! ## 3. The operator `½ (∂_s + J ∂_t)` for the shape `τ` -/

section Dbar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The operator `∂̄_J` on the torus of shape `τ`**, read on `S¹ × S¹`: with
`ζ = p τ + q i = s + it` it is `½ (∂_s f + J ∂_t f)`, where
`∂_s = (1/Re τ) ∂_p - (Im τ/Re τ) ∂_q` and `∂_t = ∂_q`. -/
def g2b_dbar (τ : ℂ) (J : F →L[ℝ] F) (f : G1yaT → F) (t : G1yaT) : F :=
  (1 / 2 : ℝ) • (τ.re⁻¹ • g2b_D (1, 0) f t - (τ.im / τ.re) • g2b_D (0, 1) f t +
    J (g2b_D (0, 1) f t))

/-- The lift of the covering `g1ya_pi τ` to `ℝ²`, as a linear map. -/
def g2b_uv (τ : ℂ) : ℂ →L[ℝ] ℝ × ℝ :=
  (τ.re⁻¹ • Complex.reCLM).prod (Complex.imCLM - (τ.im / τ.re) • Complex.reCLM)

lemma g2b_uv_mk (τ ζ : ℂ) : g1ya_mk (g2b_uv τ ζ) = g1ya_pi τ ζ := by
  unfold g1ya_pi
  congr 1
  refine Prod.ext ?_ ?_
  · change τ.re⁻¹ * ζ.re = _; rw [div_eq_inv_mul]
  · change ζ.im - τ.im / τ.re * ζ.re = _; ring

lemma g2b_uv_one (τ : ℂ) : g2b_uv τ 1 = (τ.re⁻¹, -(τ.im / τ.re)) := by
  refine Prod.ext ?_ ?_
  · change τ.re⁻¹ * (1 : ℂ).re = _; simp
  · change (1 : ℂ).im - τ.im / τ.re * (1 : ℂ).re = _; simp

lemma g2b_uv_I (τ : ℂ) : g2b_uv τ Complex.I = (0, 1) := by
  refine Prod.ext ?_ ?_
  · change τ.re⁻¹ * Complex.I.re = _; simp
  · change Complex.I.im - τ.im / τ.re * Complex.I.re = _; simp

lemma g2b_hasFDerivAt_pi (τ : ℂ) {f : G1yaT → F} (hf : G2bC1 f) (ζ : ℂ) :
    HasFDerivAt (fun ζ => f (g1ya_pi τ ζ))
      ((fderiv ℝ (fun q => f (g1ya_mk q)) (g2b_uv τ ζ)).comp (g2b_uv τ)) ζ := by
  have := g2b_D_lin hf (g2b_uv τ) ζ
  simpa only [g2b_uv_mk] using this

/-- **`∂̄_J` in the flat coordinate**: `(D_τ f)(π_τ ζ) = ½ (∂_s + J ∂_t) (f ∘ π_τ)(ζ)`. -/
theorem g2b_dbar_pi (τ : ℂ) (J : F →L[ℝ] F) {f : G1yaT → F} (hf : G2bC1 f) (ζ : ℂ) :
    g2b_dbar τ J f (g1ya_pi τ ζ) = (1 / 2 : ℝ) • (fderiv ℝ (fun ζ => f (g1ya_pi τ ζ)) ζ 1 +
      J (fderiv ℝ (fun ζ => f (g1ya_pi τ ζ)) ζ Complex.I)) := by
  rw [(g2b_hasFDerivAt_pi τ hf ζ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, g2b_uv_one, g2b_uv_I]
  rw [← g2b_D_mk, ← g2b_D_mk, g2b_uv_mk, g2b_dbar, g2b_D_dir τ.re⁻¹, neg_smul, ← sub_eq_add_neg]

lemma g2b_pi_surjective {τ : ℂ} (hτ : 0 < τ.re) : Surjective (g1ya_pi τ) := fun t => by
  obtain ⟨p, rfl⟩ := g1ya_mk_surjective t
  refine ⟨⟨p.1 * τ.re, p.2 + τ.im * p.1⟩, ?_⟩
  unfold g1ya_pi
  congr 1
  refine Prod.ext ?_ ?_
  · change p.1 * τ.re / τ.re = _; field_simp
  · change p.2 + τ.im * p.1 - τ.im * (p.1 * τ.re / τ.re) = _; field_simp; ring

variable (τ : ℂ) (J : F →L[ℝ] F)

lemma g2b_dbar_add {f g : G1yaT → F} (hf : G2bC1 f) (hg : G2bC1 g) :
    g2b_dbar τ J (f + g) = g2b_dbar τ J f + g2b_dbar τ J g := by
  funext t
  simp only [g2b_dbar, g2b_D_add hf hg, Pi.add_apply, map_add, smul_add, smul_sub]
  abel

lemma g2b_dbar_smul {f : G1yaT → F} (hf : G2bC1 f) (c : ℝ) :
    g2b_dbar τ J (c • f) = c • g2b_dbar τ J f := by
  funext t
  simp only [g2b_dbar, g2b_D_smul hf, Pi.smul_apply, map_smul]
  module

lemma g2b_dbar_const (e : F) : g2b_dbar τ J (fun _ => e) = 0 := by
  funext t
  simp [g2b_dbar, g2b_D_const]

lemma G2bC1.dbar_cont {f : G1yaT → F} (hf : G2bC1 f) : Continuous (g2b_dbar τ J f) :=
  ((((hf.D_cont _).const_smul _).sub ((hf.D_cont _).const_smul _)).add
    (J.continuous.comp (hf.D_cont _))).const_smul _

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `∂̄` commutes with complex linear maps. -/
lemma g2b_dbar_clm {J' : G →L[ℝ] G} (T : F →L[ℝ] G) (hT : ∀ x, T (J x) = J' (T x))
    {f : G1yaT → F} (hf : G2bC1 f) (t : G1yaT) :
    g2b_dbar τ J' (fun t => T (f t)) t = T (g2b_dbar τ J f t) := by
  simp only [g2b_dbar, g2b_D_clm hf, map_smul, map_add, map_sub, hT]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

/-- **`∂̄_J : H^{k+1} → H^k`** on `S¹ × S¹`, `k ≥ 2`. -/
theorem g2b_dbar_mem (J : E →L[ℝ] E) (hk : 2 ≤ k) {f : G1yaT → E} (hf : f ∈ g1ya_Hk E (k + 1)) :
    g2b_dbar τ J f ∈ g1ya_Hk E k := by
  have h1 := (g1ya_Hk E k).smul_mem τ.re⁻¹ (g2b_D_mem hk hf (1, 0))
  have h2 := (g1ya_Hk E k).smul_mem (τ.im / τ.re) (g2b_D_mem hk hf (0, 1))
  exact (g1ya_Hk E k).smul_mem (1 / 2) ((g1ya_Hk E k).add_mem ((g1ya_Hk E k).sub_mem h1 h2)
    (g2b_clm_mem J (g2b_D_mem hk hf (0, 1))))

end Dbar

end GWMemoir
