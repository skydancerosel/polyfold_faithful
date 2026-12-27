import SFT.Orientation.SurfaceNeck
import SFT.Orientation.ConstExample

/-!
# The cylinder with asymptotic constants as a model for the necks of a surface

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3.

* **`isNeckModel_const`**: the operator `T₀` on `(ξ, a, b)`, `a, b ∈ ker A`, with `κ_R = B_R⁻¹ N B_R` satisfies `IsNeckModel`, for every smooth symmetric loop `S`; the kernel of the asymptotic operator is arbitrary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}

/-- `β` for the calculations. -/
local notation "β₀" => stdCutoff

section Model

variable {S : C(S¹, V →L[ℝ] V)} {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)] {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ}
variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

variable (n k hδ) in
/-- `ψ_R = B_R⁻¹ ψ B_R`: the cut-off for the neck. -/
def psiR (R : ℝ) : P n k hδ →L[ℝ] P n k hδ := loc R (ContinuousLinearMap.id ℝ _ ∘L psi₂ n k hδ)

/-- `(T₀ + τ N) Σ_R = B_R (T₀ + τ κ_R)`. -/
theorem cModel_sigE {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) {R : ℝ} (hR : 4 ≤ R) (τ : ℝ) (x : CSp hδ n J S (k + 1)) :
    (cModel (J := J) (b := b) hs h hδ0 h0 hS lam τ).1 (sigE b J (k + 1) hδ hs R x) = B n k hδ R (modL b k hδ hS hs x + τ • kapR b hs h lam R x) := by
  change modL (J := J) b k hδ hS hs (sigE b J (k + 1) hδ hs R x) + τ • nN h b hs lam (extL b hs (sigE b J (k + 1) hδ hs R x)) = B n k hδ R (modL (J := J) b k hδ hS hs x + τ • kapR b hs h lam R x)
  rw [modL_sigE, map_add, map_smul, kapR_eq hs h hl hR, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of the model, from the middle of the neck to the ends: `‖η pr₁ T₀⁻¹ ψ_R‖, ‖pr₂ T₀⁻¹ ψ_R‖ ≤ C e^{-δR}`. -/
theorem exists_decay : ∃ C : ℝ, ∀ R, 4 ≤ R →
    ‖(eta₂ n (k + 1) hδ ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) ∘L psiR n k hδ R‖ ≤ C * Real.exp (-(δ * R)) ∧
    ‖(ContinuousLinearMap.snd ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) ∘L psiR n k hδ R‖ ≤ C * Real.exp (-(δ * R)) := by
  set Q := isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) with hQ
  obtain ⟨C₁, hC₁, hC₁'⟩ := norm_cut₂_B_symm_le n (k + 1) hδ (mult_cutM isCutoff_stdCutoff (-2)) (mult_cutP isCutoff_stdCutoff (-2)) (fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)) fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)
  obtain ⟨D, hD, hD'⟩ := norm_cut₂_B_le n k hδ mult_psi mult_psi (fun s hs => psi_zero s (lt_abs.2 (Or.inr (by linarith)))) fun s hs => psi_zero s (hs.trans_le (le_abs_self s))
  set K : kerLoops J S × kerLoops J S →L[ℝ] P n (k + 1) hδ := (cutC b J (k + 1) hδ hs test_K1).prodMap (cutC b J (k + 1) hδ hs test_K2) with hK
  have a1 : 0 ≤ C₁ + ‖K‖ := add_nonneg hC₁ (norm_nonneg _)
  refine ⟨(C₁ + ‖K‖ + 1) * (‖Q‖ * D), fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hE := Real.exp_pos (-(δ * R))
  have hQy : ∀ f : P n k hδ, ‖Q (psi₂ n k hδ (B n k hδ R f))‖ ≤ ‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖ := fun f => by
    have hy : ‖psi₂ n k hδ (B n k hδ R f)‖ ≤ D * Real.exp (-(δ * R)) * ‖f‖ := (ContinuousLinearMap.le_opNorm (psi₂ n k hδ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)) f).trans (mul_le_mul_of_nonneg_right (hD' R hR0) (norm_nonneg _))
    refine ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_eq (by ring)
  have e : ∀ f : P n k hδ, Q (psiR n k hδ R f) = (sigE b J (k + 1) hδ hs R).symm (Q (psi₂ n k hδ (B n k hδ R f))) := fun f => isoInv_B hs hδ0 h0 hS R (psi₂ n k hδ (B n k hδ R f))
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    set q := Q (psi₂ n k hδ (B n k hδ R f)) with hq
    have e1 : ((eta₂ n (k + 1) hδ ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L Q) ∘L psiR n k hδ R) f = eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm q.1) - K q.2 := by
      change eta₂ n (k + 1) hδ (Q (psiR n k hδ R f)).1 = _
      rw [e, sigE_symm_apply]
      change eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm (q.1 - sT b J (k + 1) hδ hs R q.2)) = _
      rw [map_sub, map_sub, eta_sT hs hR]; rfl
    have h1 : Real.exp (-(δ * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have n1 : ‖eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm q.1)‖ ≤ C₁ * ‖q‖ :=
      (ContinuousLinearMap.le_opNorm (eta₂ n (k + 1) hδ ∘L ((B n (k + 1) hδ R).symm : P n (k + 1) hδ →L[ℝ] P n (k + 1) hδ)) q.1).trans (mul_le_mul ((hC₁' R hR0).trans (mul_le_of_le_one_right hC₁ h1)) (norm_fst_le _) (norm_nonneg _) hC₁)
    have n2 : ‖K q.2‖ ≤ ‖K‖ * ‖q‖ := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))
    rw [e1]
    calc _ ≤ (C₁ + ‖K‖) * ‖q‖ := (norm_sub_le _ _).trans ((add_le_add n1 n2).trans_eq (add_mul _ _ _).symm)
      _ ≤ (C₁ + ‖K‖ + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C₁ + ‖K‖ + 1) * (‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖) := mul_le_mul_of_nonneg_left (hQy f) (by linarith)
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have e1 : ((ContinuousLinearMap.snd ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L Q) ∘L psiR n k hδ R) f = (Q (psi₂ n k hδ (B n k hδ R f))).2 := by
      change (Q (psiR n k hδ R f)).2 = _
      rw [e, sigE_symm_apply]
    rw [e1]
    calc _ ≤ 1 * ‖Q (psi₂ n k hδ (B n k hδ R f))‖ := (norm_snd_le _).trans_eq (one_mul _).symm
      _ ≤ (C₁ + ‖K‖ + 1) * ‖Q (psi₂ n k hδ (B n k hδ R f))‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C₁ + ‖K‖ + 1) * (‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖) := mul_le_mul_of_nonneg_left (hQy f) (by linarith)
      _ = _ := by ring

include hδ0 h0 in
/-- **The cylinder with the constants `a`, `b ∈ ker A` is a model for a neck.** -/
theorem isNeckModel_const {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) :
    IsNeckModel (modL (J := J) b k hδ hS hs) (fun R => loc R (nN h b hs lam)) (psiR n (k + 1) hδ) (psiR n k hδ) (eta₂ n (k + 1) hδ) where
  isCompact := isCompact_locN hs h lam
  iso := fun R hR τ hτ => by
    have e : ∀ x, (modL (J := J) b k hδ hS hs + τ • (loc R (nN h b hs lam) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S))) x = (B n k hδ R).symm ((cModel (J := J) (b := b) hs h hδ0 h0 hS lam τ).1 (sigE b J (k + 1) hδ hs R x)) := fun x => by
      rw [cModel_sigE hs h hδ0 h0 hS hl hR, ContinuousLinearEquiv.symm_apply_apply]; rfl
    rw [show ⇑(modL (J := J) b k hδ hS hs + τ • (loc R (nN h b hs lam) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S))) = _ from funext e]
    exact (B n k hδ R).symm.bijective.comp ((isIso_cModel hs h hδ0 h0 hS hl hτ).comp (sigE b J (k + 1) hδ hs R).bijective)
  right := loc_nN_psi hs h hl
  left := loc_psi_nN hs h lam
  bound := by
    obtain ⟨M₁, h₁⟩ := exists_bound₁ hs h hl
    obtain ⟨M₂, h₂⟩ := exists_bound₂ hs h hδ0 h0 hS hl
    obtain ⟨C₂, hC₂, hC₂'⟩ := norm_loc_psi n (k + 1) hδ (k + 1)
    obtain ⟨C, hC, hC'⟩ := norm_loc_psi n k hδ k
    obtain ⟨c1, c2, c3, c4⟩ := le_four (abs_nonneg M₁) (mul_nonneg hC₂ (norm_nonneg (ContinuousLinearMap.id ℝ (P n (k + 1) hδ)))) (mul_nonneg hC (norm_nonneg (ContinuousLinearMap.id ℝ (P n k hδ)))) (abs_nonneg M₂)
    refine ⟨|M₁| + C₂ * ‖ContinuousLinearMap.id ℝ (P n (k + 1) hδ)‖ + C * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖ + |M₂|, (abs_nonneg M₁).trans c1, fun R hR => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    refine ⟨((h₁ R hR0).trans (le_abs_self _)).trans c1, (hC₂' _ R hR0).trans c2, (hC' _ R hR0).trans c3, fun G hG => ?_⟩
    have u := unitTr_cModelR (b := b) (k := k) (hδ := hδ) hs h hδ0 h0 hS hl hR
    have g : (noStab (CSp hδ n J S (k + 1)) (P n k hδ)).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R) := noStab_good u.choose_spec.choose
    have e : Stab.G g = G := noStab_G g hG
    have := h₂ R hR g
    rw [e] at this
    exact (this.trans (le_abs_self _)).trans c4
  tendsto := tendsto_loc (hδ := hδ) mult_psi mult_psi psi_zero psi_zero (ContinuousLinearMap.id ℝ (P n (k + 1) hδ))
  decay := fun Q hQ => by
    have e : Q = isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) := ContinuousLinearMap.ext fun f => by
      obtain ⟨x, rfl⟩ := (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS).2 f
      rw [isoInv_left]; exact hQ x
    obtain ⟨C, hC⟩ := exists_decay (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(δ * R))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ0)
    have hlim := hexp.const_mul C
    rw [mul_zero] at hlim
    rw [e]
    exact ⟨squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR using (hC R hR).1) hlim,
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR using (hC R hR).2) hlim⟩

end Model

end SFT.Orientation
