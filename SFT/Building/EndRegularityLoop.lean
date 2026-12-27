import SFT.Building.EndRegularityCylinder
import SFT.Building.EndClass
import SFT.Fredholm.EndCalculus

/-!
# Regularity at an end of a cylinder, along a loop

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3.

Let `J : F → End(F)` be smooth, `q : ℝ → F` a smooth loop, `J² = -1` near `q`, and `G(t) : E ≅ F` a frame along `q` with `J(q) G = G J₀` and
`J(q) G' u + DJ(q)(G u) q' = G S u`, `S` a loop of symmetric endomorphisms (`FrameLoop`).  Let `h` be of class `(k, δ)` at the end, `k ≥ 3`, and
`∂_s h + J(q + h) ∂_t h + (J(q + h) - J(q)) q' = g` with `g` of class `(k, δ')`, where `0 < δ ≤ δ'` and `-J₀ ∂_t - S` has no eigenvalue `μ ≠ 0` with `|μ| ≤ δ'`.

* `end_comp_loop_vec`, `end_loop_clm`, `end_fderiv_t`: compositions, products with loops, and the derivative in `t`.
* **`FrameLoop.improve_weight`**: `h` is of class `(k, δ')`; the terms of second order in `h` double the weight.
* **`FrameLoop.regularity`**: `h` is of class `(k + 1, δ')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

local notation "β" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Compositions along a loop -/

section Comp

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} {δ : ℝ} {h : ℝ × ℝ → V}

/-- `T(w(t) + h) - T(w(t))` is of the class of `h`. -/
theorem end_comp_loop_vec (hk : 2 ≤ k) (hh : P1WiEnd k δ h) {w : ℝ → V} (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t) {T : V → W} (hT : ContDiff ℝ ∞ T) :
    P1WiEnd k δ fun p => T (w p.2 + h p) - T (w p.2) := by
  obtain ⟨s₀, h1⟩ := SFT.end_comp_loop hk hh hw hwp
  obtain ⟨s₁, c1, c2, -⟩ := hh
  refine ⟨max s₀ s₁, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · have c3 : ContinuousAt (fun p : ℝ × ℝ => w p.2 + h p) p := (hw.continuous.comp continuous_snd).continuousAt.add (c1 p ((le_max_right _ _).trans hp))
    exact (hT.continuous.continuousAt.comp c3).sub (hT.continuous.comp (hw.continuous.comp continuous_snd)).continuousAt
  · simp only [hwp, c2 s t ((le_max_right _ _).trans hs)]
  · exact (h1 (fun v => ℓ (T v)) (ℓ.contDiff.comp hT) s ((le_max_left _ _).trans hs)).congr' fun p => by simp only [map_sub]

/-- `T(w(t), h) - T(w(t), 0)` is of the class of `h`. -/
theorem end_comp_loop_pair {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (hk : 2 ≤ k) (hh : P1WiEnd k δ h) {w : ℝ → U}
    (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t) {T : U × V → W} (hT : ContDiff ℝ ∞ T) :
    P1WiEnd k δ fun p => T (w p.2, h p) - T (w p.2, 0) := by
  have h1 := end_comp_loop_vec hk (hh.clm (ContinuousLinearMap.inr ℝ U V)) (w := fun t => (w t, (0 : V))) (hw.prodMk contDiff_const) (fun t => by simp only [hwp]) hT
  refine h1.congr (s₁ := 0) fun p _ => ?_
  simp

/-- The product with a smooth loop of linear maps. -/
theorem end_loop_clm [FiniteDimensional ℝ W] (hk : 2 ≤ k) (hh : P1WiEnd k δ h) {A : ℝ → V →L[ℝ] W} (hA : ContDiff ℝ ∞ A) (hAp : ∀ t, A (t + 1) = A t) :
    P1WiEnd k δ fun p => A p.2 (h p) := by
  refine (end_comp_loop_pair hk hh hA hAp (T := fun x : (V →L[ℝ] W) × V => x.1 x.2) (contDiff_fst.clm_apply contDiff_snd)).congr (s₁ := 0) fun p _ => ?_
  simp

/-- The derivative in `t` at the end. -/
theorem end_fderiv_t (hk : 2 ≤ k) (hh : P1WiEnd (k + 1) δ h) : P1WiEnd k δ fun p => fderiv ℝ h p (0, 1) := by
  obtain ⟨a, h1⟩ := cylClass_cut hh
  refine ((h1 a le_rfl).fderiv_t hk).end_.congr (s₁ := a + 2) fun p hp => ?_
  have h2 : (fun p : ℝ × ℝ => β (p.1 - a) • h p) =ᶠ[𝓝 p] h := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show a + 1 < p.1 by linarith))] with x hx
    rw [Real.smoothTransition.one_of_one_le (by linarith [show a + 1 < x.1 from hx]), one_smul]
  rw [h2.fderiv_eq]

lemma end_mono {k' : ℕ} {δ' : ℝ} (hh : P1WiEnd k δ h) (hk : k' ≤ k) (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) : P1WiEnd k' δ' h := by
  have h1 : EndClass k δ h 0 := hh.congr (s₁ := 0) fun p _ => (sub_zero _).symm
  have h2 : P1WiEnd k δ' fun p => h p - 0 := h1.mono_weight h0 hδ
  exact (h2.mono hk).congr (s₁ := 0) fun p _ => sub_zero _

lemma end_sub {h' : ℝ × ℝ → V} (hh : P1WiEnd k δ h) (hh' : P1WiEnd k δ h') : P1WiEnd k δ fun p => h p - h' p :=
  (hh.add (hh'.clm (-ContinuousLinearMap.id ℝ V))).congr (s₁ := 0) fun p _ => by simp [sub_eq_add_neg]

end Comp

/-! ## 2. The equation along a loop -/

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (E F) in
/-- **A loop with a frame**: a smooth `J : F → End(F)`, a loop `q` near which `J² = -1`, a frame `G : E → F` along `q` with inverse `L`, and the term `S` of order zero in the frame. -/
structure FrameLoop (J₀ : ComplexStr E) (S : C(S¹, E →L[ℝ] E)) where
  /-- the endomorphisms -/
  J : F → F →L[ℝ] F
  /-- the loop -/
  q : ℝ → F
  /-- the frame -/
  G : ℝ → E →L[ℝ] F
  /-- its inverse -/
  L : ℝ → F →L[ℝ] E
  smooth_J : ContDiff ℝ ∞ J
  smooth_q : ContDiff ℝ ∞ q
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  per_q : ∀ t, q (t + 1) = q t
  per_G : ∀ t, G (t + 1) = G t
  per_L : ∀ t, L (t + 1) = L t
  L_G : ∀ t u, L t (G t u) = u
  G_L : ∀ t u, G t (L t u) = u
  J_eq : ∀ t u, J (q t) (G t u) = G t (J₀.J u)
  S_eq : ∀ t u, J (q t) (deriv G t u) + fderiv ℝ J (q t) (G t u) (deriv q t) = G t (S (t : S¹) u)
  /-- the radius of the ball in which `J² = -1` -/
  ε : ℝ
  ε_pos : 0 < ε
  sq : ∀ t z, ‖z‖ < ε → ∀ u, J (q t + z) (J (q t + z) u) = -u

/-- The constant loop with the constant complex structure is a loop with a frame; the loops at periodic orbits are in `SFT/Building/EndRegularityFrame`. -/
def FrameLoop.const (J₀ : ComplexStr E) : FrameLoop E E J₀ 0 where
  J _ := J₀.J
  q _ := 0
  G _ := ContinuousLinearMap.id ℝ E
  L _ := ContinuousLinearMap.id ℝ E
  smooth_J := contDiff_const
  smooth_q := contDiff_const
  smooth_G := contDiff_const
  smooth_L := contDiff_const
  per_q _ := rfl
  per_G _ := rfl
  per_L _ := rfl
  L_G _ _ := rfl
  G_L _ _ := rfl
  J_eq _ _ := rfl
  S_eq _ _ := by simp
  ε := 1
  ε_pos := one_pos
  sq _ _ _ := J₀.sq

namespace FrameLoop

variable {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (A : FrameLoop E F J₀ S) {k : ℕ} {δ δ' Δ : ℝ} {h g : ℝ × ℝ → F}

/-- The equation `∂_s h + J(q + h) ∂_t h + (J(q + h) - J(q)) q' = g` for large `s`. -/
def Sol (h g : ℝ × ℝ → F) : Prop := ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
  fderiv ℝ h p (1, 0) + A.J (A.q p.2 + h p) (fderiv ℝ h p (0, 1)) + (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.q p.2) = g p

lemma smooth_dG : ContDiff ℝ ∞ (deriv A.G) := (contDiff_infty_iff_deriv.1 A.smooth_G).2
lemma smooth_dq : ContDiff ℝ ∞ (deriv A.q) := (contDiff_infty_iff_deriv.1 A.smooth_q).2

lemma per_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X} (hf : ∀ t, f (t + 1) = f t) (t : ℝ) : deriv f (t + 1) = deriv f t := by
  rw [← deriv_comp_add_const, funext hf]

lemma L_inj {t : ℝ} {x y : F} (e : A.L t x = A.L t y) : x = y := by rw [← A.G_L t x, e, A.G_L]
lemma G_inj {t : ℝ} {x y : E} (e : A.G t x = A.G t y) : x = y := by rw [← A.L_G t x, e, A.L_G]

/-- `h = G η`: the derivatives of `η = L h`. -/
lemma fderiv_frame {p : ℝ × ℝ} (hd : DifferentiableAt ℝ h p) :
    A.G p.2 (fderiv ℝ (fun p : ℝ × ℝ => A.L p.2 (h p)) p (1, 0)) = fderiv ℝ h p (1, 0) ∧
      A.G p.2 (fderiv ℝ (fun p : ℝ × ℝ => A.L p.2 (h p)) p (0, 1)) = fderiv ℝ h p (0, 1) - deriv A.G p.2 (A.L p.2 (h p)) := by
  have l1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => A.L p.2 (h p)) p :=
    (((A.smooth_L.differentiable (by simp)).comp differentiable_snd) p).clm_apply hd
  have l2 : HasFDerivAt (fun p : ℝ × ℝ => A.G p.2) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv A.G p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((A.smooth_G.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_snd
  have l3 := (l2.clm_apply l1.hasFDerivAt).fderiv
  have e : (fun p : ℝ × ℝ => A.G p.2 (A.L p.2 (h p))) = h := funext fun p => A.G_L _ _
  rw [e] at l3
  constructor <;> rw [l3] <;> simp

/-- **One step of the improvement of the weight**: from `δ` to `min(2δ, δ')`. -/
theorem improve_weight_step (hg : GapEnds J₀ Δ S S) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (hΔ : δ' < Δ) (hh : P1WiEnd k δ h) (hG : P1WiEnd k δ' g)
    (heq : A.Sol h g) : P1WiEnd k (min (2 * δ) δ') h := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hk2 : 2 ≤ n + 1 := by omega
  set δ₂ := min (2 * δ) δ' with hδ₂
  have h02 : δ ≤ δ₂ := le_min (by linarith) hδ
  have hδ2 : 0 ≤ δ₂ := h0.le.trans h02
  have h2δ : δ₂ ≤ δ + δ := (min_le_left _ _).trans (by linarith)
  obtain ⟨𝓗, s𝓗, e𝓗⟩ := exists_hadamard A.smooth_J
  -- the derivative of `J`
  have d𝓗 : ∀ x v, 𝓗 (x, 0) v = fderiv ℝ A.J x v := fun x v => by
    have a1 : HasFDerivAt (fun y => A.J (x + y)) (fderiv ℝ A.J x) 0 := by
      have a2 : HasFDerivAt A.J (fderiv ℝ A.J x) (x + 0) := by rw [add_zero]; exact (A.smooth_J.differentiable (by simp) x).hasFDerivAt
      exact a2.comp (0 : F) ((hasFDerivAt_id (0 : F)).const_add x)
    have a3 : HasFDerivAt (fun y => 𝓗 (x, y)) _ 0 := ((s𝓗.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (0 : F)).hasFDerivAt
    have a4 : HasFDerivAt (fun y => A.J (x + y)) _ 0 := ((a3.clm_apply (hasFDerivAt_id (0 : F))).add_const (A.J x)).congr_of_eventuallyEq (.of_forall fun y => by
      have := e𝓗 x y
      change A.J (x + y) = 𝓗 (x, y) y + A.J x
      rw [← this, sub_add_cancel])
    have a5 := congrArg (fun T : F →L[ℝ] F →L[ℝ] F => T v) (a4.unique a1)
    simpa using a5
  have cX : P1WiEnd (n + 1) δ fun p => A.J (A.q p.2 + h p) - A.J (A.q p.2) := end_comp_loop_vec hk2 hh A.smooth_q A.per_q A.smooth_J
  have cQ : P1WiEnd (n + 1) δ fun p => 𝓗 (A.q p.2, h p) - 𝓗 (A.q p.2, 0) := end_comp_loop_pair hk2 hh A.smooth_q A.per_q s𝓗
  have c1 : P1WiEnd n δ₂ fun p => (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (fderiv ℝ h p (0, 1)) :=
    end_mono (EndClass.bilin_zero hk (by omega) (by omega) cX (end_fderiv_t (by omega) hh) (ContinuousLinearMap.id ℝ (F →L[ℝ] F))) le_rfl hδ2 h2δ
  have c2 : P1WiEnd (n + 1) δ₂ fun p => (𝓗 (A.q p.2, h p) - 𝓗 (A.q p.2, 0)) (h p) :=
    end_mono (EndClass.bilin_zero hk hk2 le_rfl cQ hh (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] F))) le_rfl hδ2 h2δ
  have c3 : P1WiEnd (n + 1) δ₂ fun p => (𝓗 (A.q p.2, h p) - 𝓗 (A.q p.2, 0)) (h p) (deriv A.q p.2) :=
    end_loop_clm hk2 c2 (A := fun t => ContinuousLinearMap.apply ℝ F (deriv A.q t)) ((ContinuousLinearMap.apply ℝ F).contDiff.comp A.smooth_dq) fun t => by
      simp only [per_deriv A.per_q]
  have cf : P1WiEnd n δ₂ fun p => A.L p.2 (g p - (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (fderiv ℝ h p (0, 1)) - (𝓗 (A.q p.2, h p) - 𝓗 (A.q p.2, 0)) (h p) (deriv A.q p.2)) :=
    end_loop_clm (by omega) (end_sub (end_sub (end_mono hG (by omega) hδ2 (min_le_right _ _)) c1) (c3.mono (by omega))) A.smooth_L A.per_L
  have cη : P1WiEnd (n + 1) δ fun p => A.L p.2 (h p) := end_loop_clm hk2 hh A.smooth_L A.per_L
  obtain ⟨a₁, k1⟩ := differentiableAt_of_end hk hh
  obtain ⟨a₂, k2⟩ := heq
  have key := end_weight hg (by omega : 2 ≤ n) h0 h02 ((min_le_right _ _).trans_lt hΔ) cη cf ⟨max a₁ a₂, fun p hp => A.G_inj (t := p.2) ?_⟩
  · refine (end_loop_clm hk2 key A.smooth_G A.per_G).congr (s₁ := 0) fun p _ => A.G_L _ _
  · obtain ⟨e1, e2⟩ := A.fderiv_frame (k1 p ((le_max_left _ _).trans hp))
    have e3 := k2 p ((le_max_right _ _).trans hp)
    have e4 : (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.q p.2) = 𝓗 (A.q p.2, h p) (h p) (deriv A.q p.2) :=
      congrArg (fun T : F →L[ℝ] F => T (deriv A.q p.2)) (e𝓗 (A.q p.2) (h p))
    rw [map_add, map_add, e1, ← A.J_eq, e2, ← A.S_eq, A.G_L, A.G_L, ← d𝓗, ← e3, e4, map_sub]
    simp only [sub_apply]
    abel

/-- **The weight of a solution is the weight of the right-hand side.** -/
theorem improve_weight (hg : GapEnds J₀ Δ S S) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (hΔ : δ' < Δ) (hh : P1WiEnd k δ h) (hG : P1WiEnd k δ' g)
    (heq : A.Sol h g) : P1WiEnd k δ' h := by
  have key : ∀ n : ℕ, ∀ δ, 0 < δ → δ ≤ δ' → δ' ≤ 2 ^ n * δ → P1WiEnd k δ h → P1WiEnd k δ' h := by
    intro n
    induction n with
    | zero =>
      intro δ h0 hδ hn hv
      obtain rfl : δ = δ' := le_antisymm hδ (by simpa using hn)
      exact hv
    | succ n ih =>
      intro δ h0 hδ hn hv
      have h2 := A.improve_weight_step hg hk h0 hδ hΔ hv hG heq
      refine ih _ (lt_min (by linarith) (h0.trans_le hδ)) (min_le_right _ _) ?_ h2
      rcases le_total (2 * δ) δ' with h | h
      · rw [min_eq_left h]; rw [pow_succ] at hn; linarith
      · rw [min_eq_right h]
        exact le_mul_of_one_le_left (h0.le.trans hδ) (one_le_pow₀ (by norm_num))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ' / δ) (show (1 : ℝ) < 2 by norm_num)
  exact key n δ h0 hδ ((div_lt_iff₀ h0).1 hn).le hh

/-- **Regularity along a loop**: `h` of class `(k, δ)` at the end, with `∂_s h + J(q + h) ∂_t h + (J(q + h) - J(q)) q' = g` of class `(k, δ')`, `k ≥ 3`, `0 < δ ≤ δ' < Δ`,
is of class `(k + 1, δ')`. -/
theorem regularity (hg : GapEnds J₀ Δ S S) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (hΔ : δ' < Δ) (hh : P1WiEnd k δ h) (hG : P1WiEnd k δ' g)
    (heq : A.Sol h g) : P1WiEnd (k + 1) δ' h := by
  have hk2 : 2 ≤ k := by omega
  have h0' : 0 < δ' := h0.trans_le hδ
  have hh' := A.improve_weight hg hk h0 hδ hΔ hh hG heq
  have cX : P1WiEnd k δ' fun p => A.J (A.q p.2 + h p) - A.J (A.q p.2) := end_comp_loop_vec hk2 hh' A.smooth_q A.per_q A.smooth_J
  have cη : P1WiEnd k δ' fun p => A.L p.2 (h p) := end_loop_clm hk2 hh' A.smooth_L A.per_L
  -- the matrix in the frame
  have cM : P1WiEnd k δ' fun p => (A.L p.2).comp ((A.J (A.q p.2 + h p) - A.J (A.q p.2)).comp (A.G p.2)) := by
    refine (end_loop_clm hk2 cX (A := fun t => (ContinuousLinearMap.compL ℝ E F E (A.L t)).comp ((ContinuousLinearMap.compL ℝ E F F).flip (A.G t))) ?_ fun t => ?_).congr
      (s₁ := 0) fun p _ => rfl
    · exact ((ContinuousLinearMap.compL ℝ E F E).contDiff.comp A.smooth_L).clm_comp ((ContinuousLinearMap.compL ℝ E F F).flip.contDiff.comp A.smooth_G)
    · simp only [A.per_L, A.per_G]
  have dGη : P1WiEnd k δ' fun p => deriv A.G p.2 (A.L p.2 (h p)) := end_loop_clm hk2 cη A.smooth_dG (per_deriv A.per_G)
  have c1 : P1WiEnd k δ' fun p => (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.q p.2) :=
    end_loop_clm hk2 cX (A := fun t => ContinuousLinearMap.apply ℝ F (deriv A.q t)) ((ContinuousLinearMap.apply ℝ F).contDiff.comp A.smooth_dq) fun t => by
      simp only [per_deriv A.per_q]
  have c2 : P1WiEnd k δ' fun p => (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.G p.2 (A.L p.2 (h p))) :=
    end_mono (EndClass.bilin_zero hk hk2 le_rfl cX dGη (ContinuousLinearMap.id ℝ (F →L[ℝ] F))) le_rfl h0'.le (by linarith)
  have c3 : P1WiEnd k δ' fun p => A.J (A.q p.2) (deriv A.G p.2 (A.L p.2 (h p))) :=
    end_loop_clm hk2 dGη (A := fun t => A.J (A.q t)) (A.smooth_J.comp A.smooth_q) fun t => by simp only [A.per_q]
  have cF : P1WiEnd k δ' fun p => A.L p.2 (g p - (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.q p.2) -
      (A.J (A.q p.2 + h p) - A.J (A.q p.2)) (deriv A.G p.2 (A.L p.2 (h p))) - A.J (A.q p.2) (deriv A.G p.2 (A.L p.2 (h p)))) :=
    end_loop_clm hk2 (end_sub (end_sub (end_sub hG c1) c2) c3) A.smooth_L A.per_L
  -- the frame intertwines
  have hI : ∀ (p : ℝ × ℝ) v, A.G p.2 ((J₀.J + (A.L p.2).comp ((A.J (A.q p.2 + h p) - A.J (A.q p.2)).comp (A.G p.2))) v) = A.J (A.q p.2 + h p) (A.G p.2 v) := fun p v => by
    rw [_root_.add_apply, map_add, ← A.J_eq, ContinuousLinearMap.comp_apply, A.G_L, ContinuousLinearMap.comp_apply, sub_apply]
    abel
  obtain ⟨a₁, k1⟩ := differentiableAt_of_end hk hh'
  obtain ⟨a₂, k2⟩ := heq
  have hh0 : EndClass k δ' h 0 := hh'.congr (s₁ := 0) fun p _ => (sub_zero _).symm
  obtain ⟨a₃, k3⟩ := hh0.eventually hk (Metric.ball_mem_nhds 0 A.ε_pos)
  have key := end_succ hk J₀.sq h0' h0'.le cM cη cF ⟨a₃, fun p hp v => A.G_inj (t := p.2) ?_⟩ ⟨max a₁ a₂, fun p hp => A.G_inj (t := p.2) ?_⟩
  · exact (end_loop_clm (by omega) key A.smooth_G A.per_G).congr (s₁ := 0) fun p _ => A.G_L _ _
  · rw [hI, hI, A.sq _ _ (mem_ball_zero_iff.1 (k3 p hp)), map_neg]
  · obtain ⟨e1, e2⟩ := A.fderiv_frame (k1 p ((le_max_left _ _).trans hp))
    have e3 := k2 p ((le_max_right _ _).trans hp)
    rw [map_add, e1, hI, e2, A.G_L, ← e3, map_sub]
    simp only [sub_apply]
    abel

end FrameLoop

end SFT
