import GWMemoir.General.CylinderSolution
import GWMemoir.General.SobolevMultipliers
import GWMemoir.NcFrozenRegCore
import GWMemoir.NcFrozenRegMul2

/-!
# Elliptic regularity on the cylinder for a first-order system with coefficients of class `H^k`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, the proof of Proposition 4.18: the linear
part of the argument, for functions on the cylinder `ℝ × S¹`.

* `cylH_mul_weight`, `CylClass.bilin`, `EndClass.bilin_zero`: `H^{m,ρ} · H^{k,δ} ⊂ H^{k,ρ+δ}` for `m ≥ 3`, `2 ≤ k ≤ m`.
* `CylClass.of_end`: a function which vanishes for `s ≤ a`, is of the local class `k` and of class `(k, δ)` at the end
  `s → ∞`, is of class `H^{k,δ}(ℝ × S¹)`; `CylClass.comp_sub`: compositions with smooth maps.
* `CylClass.exp_smul`, `CylClass.exp_neg_smul`: for functions which vanish for `s ≤ 0` the multiplication by `e^{δ s}`
  exchanges the classes `(k, δ)` and `(k, 0)`.
* **`cylClass_succ_of_equation`**: if `C ∂_s w + J₀ C ∂_t w = F`, `J₀² = -1`, with `w`, `F` and the coefficients
  `C - 1`, `C⁻¹ - 1` of class `H^{k,0}`, `k ≥ 3`, then `w` is of class `H^{k+1,0}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real NNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

local notation "β" => Real.smoothTransition

/-! ## 1. Products -/

section Products

variable {k m : ℕ} {ρ δ : ℝ}

/-- The product `H^{m,ρ} · H^{k,δ} ⊂ H^{k,ρ+δ}`. -/
lemma cylH_mul_weight (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {f g : ℝ × ℝ → ℝ} (hf : P1WiH m ρ f)
    (hg : P1WiH k δ g) : P1WiH k (ρ + δ) fun p => f p * g p := by
  obtain ⟨hρ, a, ha⟩ := hf
  obtain ⟨hδ, b, hb⟩ := hg
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul hm hk hkm hρ hδ a b
  exact ⟨add_nonneg hρ hδ, c, hc.trans (by filter_upwards [ha, hb] with p h1 h2; rw [h1, h2])⟩

variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma bilin_expand (B : V →L[ℝ] W →L[ℝ] G) (ℓ : G →L[ℝ] ℝ) (x : V) (y : W) :
    ∑ i, ∑ j, ℓ (B (finBasis ℝ V i) (finBasis ℝ W j)) * (p1wiCo V i x * p1wiCo W j y) =
      ℓ (B x y) := by
  conv_rhs => rw [← p1wiCo_sum x, ← p1wiCo_sum y]
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The product `B(F, g)` of functions of the classes `(m, ρ)` and `(k, δ)` on the cylinder. -/
theorem CylClass.bilin (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {F : ℝ × ℝ → V} (hF : CylClass m ρ F)
    {g : ℝ × ℝ → W} (hg : CylClass k δ g) (B : V →L[ℝ] W →L[ℝ] G) :
    CylClass k (ρ + δ) fun p => B (F p) (g p) := by
  refine ⟨(B.continuous.comp hF.cont).clm_apply hg.cont, fun s t => by simp only [hF.per, hg.per],
    fun ℓ => ?_⟩
  have h0 := add_nonneg hF.nonneg hg.nonneg
  exact (P1WiH.sum (k := k) Finset.univ h0 fun i _ => P1WiH.sum (k := k) Finset.univ h0 fun j _ =>
    (cylH_mul_weight hm hk hkm (hF.cls (p1wiCo V i)) (hg.cls (p1wiCo W j))).smul
      (ℓ (B (finBasis ℝ V i) (finBasis ℝ W j)))).congr' fun p => bilin_expand B ℓ _ _

/-- The product `B(F, g)` at the end, for `F` with the limit `0`: the weights add up. -/
theorem EndClass.bilin_zero (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) {F : ℝ × ℝ → V}
    (hF : P1WiEnd m ρ F) {g : ℝ × ℝ → W} (hg : P1WiEnd k δ g) (B : V →L[ℝ] W →L[ℝ] G) :
    P1WiEnd k (ρ + δ) fun p => B (F p) (g p) := by
  have h0 := add_nonneg hF.nonneg hg.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  obtain ⟨s₁, h4, h5, h6⟩ := hg
  set a := max (s₀ + 1) s₁ with ha
  have ha0 : s₀ + 1 ≤ a := le_max_left _ _
  have ha1 : s₁ ≤ a := le_max_right _ _
  refine ⟨a, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact (B.continuous.continuousAt.comp (h1 p (by linarith))).clm_apply (h4 p (by linarith))
  · simp only [h2 s t (by linarith), h5 s t (by linarith)]
  · refine (P1WiH.sum (k := k) Finset.univ h0 fun i _ => P1WiH.sum (k := k) Finset.univ h0
      fun j _ => (cylH_mul_weight hm hk hkm (h3 s₀ le_rfl (p1wiCo V i))
        (h6 s (by linarith) (p1wiCo W j))).smul
        (ℓ (B (finBasis ℝ V i) (finBasis ℝ W j)))).congr' fun p => ?_
    rw [← p1wi_beta_mul (a := s₀) (by linarith) (ℓ (B (F p) (g p))), ← bilin_expand B ℓ,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end Products

/-! ## 2. Functions which vanish for `s ≤ a` -/

section Half

variable {k : ℕ} {δ : ℝ} {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A periodic function of the local class `k` which vanishes for `s ≤ a` and is of class `(k, δ)` at the
end is of class `H^{k,δ}(ℝ × S¹)`. -/
theorem CylClass.of_end {F : ℝ × ℝ → V} {a : ℝ} (hp : ∀ s t, F (s, t + 1) = F (s, t))
    (h0 : ∀ p : ℝ × ℝ, p.1 ≤ a → F p = 0) (hl : ∀ p, SobInvAt saGL k F p) (he : P1WiEnd k δ F) :
    CylClass k δ F := by
  refine CylClass.of_coord (continuous_iff_continuousAt.2 fun z => (hl z).1) hp he.nonneg fun i => ?_
  refine (cylH_glue (s₀ := a - 1) (F := fun p => p1wiCo V i (F p))
    (fun p _ => gwIsoIR_sobInvAt_clm (hl p) _) (fun s t _ => by rw [hp]) (he.clm _)).congr' fun p => ?_
  by_cases h : p.1 ≤ a
  · rw [h0 p h, map_zero, mul_zero]
  · push Not at h
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **Compositions**: if `D` is of class `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`, vanishes for `s ≤ a` and has values in a set
on which `T` is smooth, then `T(D) - T(0)` is of this class. -/
theorem CylClass.comp_sub [FiniteDimensional ℝ G] (hk : 3 ≤ k) {D : ℝ × ℝ → V} (hD : CylClass k δ D) {a : ℝ}
    (h0 : ∀ p : ℝ × ℝ, p.1 ≤ a → D p = 0) {T : V → G} {U : Set V} (hU : IsOpen U) (hU0 : (0 : V) ∈ U)
    (hT : ContDiffOn ℝ ∞ T U) (hDU : ∀ p, D p ∈ U) : CylClass k δ fun p => T (D p) - T 0 := by
  refine CylClass.of_end (a := a) (fun s t => by simp only [hD.per]) (fun p hp => by rw [h0 p hp, sub_self])
    (fun p => ?_) ?_
  · have h1 : ContDiffOn ℝ ∞ (fun v => T v - T 0) U := hT.sub contDiffOn_const
    exact nodeQH_sobInvAt_comp hk (hD.loc p) hU (hDU p) (fun v hv => h1.contDiffAt (hU.mem_nhds hv))
  · have h1 : EndClass k δ D 0 := by
      have := hD.end_
      unfold EndClass; simpa using this
    exact h1.comp hk (by filter_upwards [hU.mem_nhds hU0] with v hv using hT.contDiffAt (hU.mem_nhds hv))

end Half

/-! ## 3. The change of the weight -/

section Weight

variable {k : ℕ} {δ : ℝ}

/-- **Multipliers of any weight**: `A · H^{k,δ} ⊆ H^{k,δ+ρ}` whenever `δ + ρ ≥ 0`. -/
theorem IsMultiplier.mul_of_nonneg {ρ : ℝ} (hρ : 0 ≤ δ + ρ) : ∀ {k : ℕ} {A f : ℝ × ℝ → ℝ},
    IsMultiplier ρ A → P1WiH k δ f → P1WiH k (δ + ρ) fun x => A x * f x := by
  intro k
  induction k with
  | zero =>
    intro A f hA hf
    have hw := memLp_wt_mul hA hf.memLp (cylH_zero_spec hf)
    refine p1wi_H_of hρ (memLp_of_weighted hρ hw) ?_
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨_, hasWeakDeriv_zero _, hw⟩
  | succ k ih =>
    intro A f hA hf
    have hw := memLp_wt_mul hA hf.memLp (cylH_zero_spec hf)
    obtain ⟨hδ, a, ha⟩ := id hf
    have hL := memLp_of_weighted hρ hw
    refine p1wi_H_of hρ hL ?_
    have hfk : P1WiH k δ f := hf.mono (Nat.le_succ k)
    have gs : P1WiH k δ (H.val (dsH k hδ a) : ℝ × ℝ → ℝ) := ⟨hδ, _, ae_eq_refl _⟩
    have gt : P1WiH k δ (H.val (dtH k hδ a) : ℝ × ℝ → ℝ) := ⟨hδ, _, ae_eq_refl _⟩
    have ws : HasWeakDeriv 1 0 f (H.val (dsH k hδ a) : ℝ × ℝ → ℝ) :=
      (dv_spec (H.toSub a) (idxS k)).1.congr_ae ha (coeFn_dsH a).symm
    have wt' : HasWeakDeriv 0 1 f (H.val (dtH k hδ a) : ℝ × ℝ → ℝ) :=
      (dv_spec (H.toSub a) (idxT k)).1.congr_ae ha (coeFn_dtH a).symm
    exact memH_succ hw (hasWeakDeriv_mul_s hA.smPer hf.memLp gs.memLp ws)
      (hasWeakDeriv_mul_t hA.smPer hf.memLp gt.memLp wt')
      ((ih hA gs).add (ih hA.ds hfk)).memH ((ih hA gt).add (ih hA.dt hfk)).memH

/-- The functions `g(s) e^{cs}` with `g` smooth, `g = 0` for `s ≤ -1`, `g` constant for `s ≥ 0`. -/
private def ExpFn (c : ℝ) (A : ℝ × ℝ → ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (b : ℝ), ContDiff ℝ ∞ g ∧ (∀ s ≤ -1, g s = 0) ∧ (∀ s, 0 ≤ s → g s = b) ∧
    A = fun p => g p.1 * Real.exp (c * p.1)

private lemma ExpFn.smPer {c : ℝ} {A : ℝ × ℝ → ℝ} (h : ExpFn c A) : SmPer A := by
  obtain ⟨g, b, hg, -, -, rfl⟩ := h
  exact ⟨(hg.comp contDiff_fst).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)),
    fun _ _ => rfl⟩

private lemma deriv_eq_zero_of_const {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {b : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ s ∈ S, g s = b) : ∀ s ∈ closure S, deriv g s = 0 := by
  have hcl : IsClosed {s | deriv g s = 0} :=
    isClosed_eq (hg.continuous_deriv (by simp)) continuous_const
  refine fun s hs => (closure_minimal (fun x hx => ?_) hcl) hs
  have : g =ᶠ[𝓝 x] fun _ => b := by filter_upwards [hS.mem_nhds hx] with y hy using h y hy
  change deriv g x = 0
  rw [this.deriv_eq, deriv_const]

private lemma ExpFn.ds {c : ℝ} {A : ℝ × ℝ → ℝ} (h : ExpFn c A) : ExpFn c (Ds A) := by
  obtain ⟨g, b, hg, h0, h1, rfl⟩ := h
  have hd1 : ∀ s ≤ -1, deriv g s = 0 := fun s hs =>
    deriv_eq_zero_of_const hg isOpen_Iio (fun x (hx : x < -1) => h0 x hx.le) s
      (by rw [closure_Iio]; exact hs)
  have hd2 : ∀ s, 0 ≤ s → deriv g s = 0 := fun s hs =>
    deriv_eq_zero_of_const hg isOpen_Ioi (fun x (hx : 0 < x) => h1 x hx.le) s
      (by rw [closure_Ioi]; exact hs)
  refine ⟨fun s => deriv g s + c * g s, c * b, (contDiff_infty_iff_deriv.1 hg).2.add (contDiff_const.mul hg), fun s hs => ?_,
    fun s hs => ?_, ?_⟩
  · simp only [hd1 s hs, h0 s hs]; ring
  · simp only [hd2 s hs, h1 s hs]; ring
  · funext p
    have e1 : HasDerivAt (fun s => g s * Real.exp (c * s))
        (deriv g p.1 * Real.exp (c * p.1) + g p.1 * (Real.exp (c * p.1) * c)) p.1 := by
      have k1 := (hg.differentiable (by simp) p.1).hasDerivAt
      have k2 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * p.1) * c) p.1 := by
        simpa using ((hasDerivAt_id p.1).const_mul c).exp
      exact k1.mul k2
    have e2 := (e1.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fderiv
    have e3 : fderiv ℝ (fun p : ℝ × ℝ => g p.1 * Real.exp (c * p.1)) p = _ := e2
    simp only [Ds, e3]
    simp; ring

private lemma ExpFn.dt {c : ℝ} {A : ℝ × ℝ → ℝ} (h : ExpFn c A) : Dt A = 0 := by
  obtain ⟨g, b, hg, h0, h1, rfl⟩ := h
  funext p
  have e1 : DifferentiableAt ℝ (fun s => g s * Real.exp (c * s)) p.1 :=
    (hg.differentiable (by simp) p.1).mul (by fun_prop)
  have e3 : fderiv ℝ (fun p : ℝ × ℝ => g p.1 * Real.exp (c * p.1)) p = _ :=
    (e1.hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fderiv
  simp only [Dt, e3]
  simp

private lemma ExpFn.zero (c : ℝ) : ExpFn c 0 :=
  ⟨0, 0, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, by funext p; simp⟩

private lemma ExpFn.bound {c : ℝ} {A : ℝ × ℝ → ℝ} (h : ExpFn c A) : ∃ C, ∀ x, |A x| ≤ C * wt c x := by
  obtain ⟨g, b, hg, h0, h1, rfl⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (f := fun s => g s * Real.exp (c * s) * Real.exp (-(c * |s|))) (by
      have := hg.continuous; fun_prop)
  refine ⟨max C |b|, fun x => ?_⟩
  change |g x.1 * Real.exp (c * x.1)| ≤ _
  have hw : 0 < wt c x := wt_pos _ _
  have hwe : wt c x = Real.exp (c * |x.1|) := rfl
  by_cases hx : 0 ≤ x.1
  · rw [h1 _ hx, hwe, abs_of_nonneg hx, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · push Not at hx
    by_cases hx' : x.1 ≤ -1
    · rw [h0 _ hx', zero_mul, abs_zero]
      exact mul_nonneg ((abs_nonneg b).trans (le_max_right _ _)) hw.le
    · push Not at hx'
      have h2 := hC x.1 ⟨hx'.le, hx.le⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-(c * |x.1|))),
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
      rw [hwe]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma ExpFn.isMultiplier {c : ℝ} {A : ℝ × ℝ → ℝ} (h : ExpFn c A) : IsMultiplier (-c) A := by
  refine ⟨h.smPer, fun a b => ?_⟩
  have ht : ∀ b, ExpFn c (Dt^[b] A) := fun b => by
    induction b with
    | zero => exact h
    | succ b ih => rw [Function.iterate_succ_apply', ih.dt]; exact ExpFn.zero c
  have hs : ∀ a, ExpFn c (pD a b A) := fun a => by
    induction a with
    | zero => exact ht b
    | succ a ih => rw [pD, Function.iterate_succ_apply']; exact ih.ds
  rw [neg_neg]
  exact (hs a).bound

/-- `β(s + 1) e^{cs}` is a multiplier of weight `-c`. -/
theorem isMultiplier_exp (c : ℝ) : IsMultiplier (-c) fun p => β (p.1 + 1) * Real.exp (c * p.1) :=
  ExpFn.isMultiplier ⟨fun s => β (s + 1), 1,
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun s hs => Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ × ℝ → V}

private lemma exp_smul_aux {ρ : ℝ} (hρ : 0 ≤ δ + ρ) (hF : CylClass k δ F)
    (h0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → F p = 0) : CylClass k (δ + ρ) fun p => Real.exp (-ρ * p.1) • F p := by
  refine ⟨(by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-ρ * p.1)).smul hF.cont,
    fun s t => by simp only [hF.per], fun ℓ => ?_⟩
  have h := isMultiplier_exp (-ρ)
  rw [neg_neg] at h
  refine (h.mul_of_nonneg hρ (hF.cls ℓ)).congr' fun p => ?_
  by_cases hp : p.1 ≤ 0
  · rw [h0 p hp, map_zero, smul_zero, map_zero, mul_zero]
  · push Not at hp
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, map_smul, smul_eq_mul]

/-- For `F` of class `(k, δ)` which vanishes for `s ≤ 0`, `e^{δ s} F` is of class `(k, 0)`. -/
theorem CylClass.exp_smul (hF : CylClass k δ F) (h0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → F p = 0) :
    CylClass k 0 fun p => Real.exp (δ * p.1) • F p := by
  have h := exp_smul_aux (ρ := -δ) (by simp) hF h0
  simpa using h

/-- For `F` of class `(k, 0)` which vanishes for `s ≤ 0`, `e^{-δ s} F` is of class `(k, δ)`. -/
theorem CylClass.exp_neg_smul (hδ : 0 ≤ δ) (hF : CylClass k 0 F) (h0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → F p = 0) :
    CylClass k δ fun p => Real.exp (-δ * p.1) • F p := by
  have h := exp_smul_aux (ρ := δ) (by simpa using hδ) hF h0
  simpa using h

end Weight

/-! ## 4. The regularity theorem -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def entry (i j : Fin (finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  (p1wiCo E i).comp (ContinuousLinearMap.apply ℝ E (finBasis ℝ E j))

private lemma entry_apply (A : E →L[ℝ] E) (i j : Fin (finrank ℝ E)) : entry i j A = matOf A i j := rfl

private lemma matOf_one (i j : Fin (finrank ℝ E)) : matOf (1 : E →L[ℝ] E) i j = if i = j then 1 else 0 := by
  change (finBasis ℝ E).repr (finBasis ℝ E j) i = _
  rw [Basis.repr_self, Finsupp.single_apply]; simp only [eq_comm]

private lemma matOf_comp (A B : E →L[ℝ] E) (i j : Fin (finrank ℝ E)) :
    matOf (A.comp B) i j = ∑ l, matOf A i l * matOf B l j := coord_apply_eq A i _

/-- **Local elliptic regularity**: `C ∂_s w + J₀ C ∂_t w = F` with `J₀² = -1` and coefficients, right-hand side
and `w` of class `H^{k,0}`, `k ≥ 3`; then `w` is of class `H^{k+1,0}`. -/
theorem cylClass_succ_of_equation {k : ℕ} (hk : 3 ≤ k) {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v)
    {C C' : ℝ × ℝ → E →L[ℝ] E} (hC : CylClass k 0 fun p => C p - 1) (hC' : CylClass k 0 fun p => C' p - 1)
    (h1 : ∀ p, (C p).comp (C' p) = 1) (h2 : ∀ p, (C' p).comp (C p) = 1) {w F : ℝ × ℝ → E}
    (hw : CylClass k 0 w) (hF : CylClass k 0 F)
    (heq : ∀ p, C p (fderiv ℝ w p (1, 0)) + J₀ (C p (fderiv ℝ w p (0, 1))) = F p) :
    CylClass (k + 1) 0 w := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 + n + 1 := ⟨k - 3, by omega⟩
  choose _ G hG using fun a l => hC.cls (entry a l)
  choose _ G' hG' using fun a l => hC'.cls (entry a l)
  choose _ W hW using fun l => hw.cls (p1wiCo E l)
  choose _ R hR using fun l => hF.cls (p1wiCo E l)
  have eC : ∀ (A : E →L[ℝ] E) (a l : Fin (finrank ℝ E)),
      (if a = l then (1 : ℝ) else 0) + entry a l (A - 1) = matOf A a l := fun A a l => by
    rw [map_sub, entry_apply, entry_apply, matOf_one]; ring
  have hinv : ∀ {A B : ℝ × ℝ → E →L[ℝ] E} (_ : ∀ p, (A p).comp (B p) = 1)
      {GA GB : Fin (finrank ℝ E) → Fin (finrank ℝ E) → H (2 + n + 1) (le_refl (0 : ℝ))}
      (_ : ∀ a l, (H.val (GA a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => entry a l (A p - 1))
      (_ : ∀ a l, (H.val (GB a l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => entry a l (B p - 1)) (a c),
      ∀ᵐ x ∂cyl, ∑ l, ((if a = l then (1 : ℝ) else 0) + H.val (GA a l) x) *
        ((if l = c then (1 : ℝ) else 0) + H.val (GB l c) x) = if a = c then 1 else 0 := by
    intro A B hAB GA GB hA hB a c
    filter_upwards [ae_all_iff.2 fun l => hA a l, ae_all_iff.2 fun l => hB l c] with x k1 k2
    simp only [k1, k2, eC]
    rw [← matOf_comp, hAB, matOf_one]
  have key := ncFR_core (k := 2 + n) (by omega) (ncFR_hasMul n) (matOf J₀) (isCxMat_matOf hJ) G G'
    (hinv h1 hG hG') (hinv h2 hG' hG) W R fun a => by
    have hd := fun l => CylClass.fderiv_aux (by omega : 2 ≤ 2 + n) (hw.clm (p1wiCo E l)) le_rfl (W l) (hW l)
    filter_upwards [ae_all_iff.2 fun l => (hd l).1, ae_all_iff.2 fun l => (hd l).2,
      ae_all_iff.2 fun a => ae_all_iff.2 fun l => hG a l, hR a] with x k1 k2 k3 k4
    simp only [k1, k2, k3, k4, eC, ← hw.fderiv_clm (by omega : 3 ≤ 2 + n + 1)]
    rw [← heq x, map_add, coord_apply_eq (C x), coord_apply_eq J₀]
    congr 1
    simp only [coord_apply_eq (C x), Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine CylClass.of_coord hw.cont hw.per le_rfl fun i => ?_
  obtain ⟨u, hu⟩ := key i
  exact ⟨le_rfl, u, by rw [hu]; exact hW i⟩

end Core

end GWMemoir.General
