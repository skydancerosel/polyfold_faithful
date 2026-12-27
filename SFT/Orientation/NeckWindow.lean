import SFT.Orientation.NeckSolve
import SFT.Orientation.NeckTransport

/-!
# Small terms of order zero in the middle of a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The operator of a glued surface has in the middle of a neck the coefficients `S(t) + G(s, t)`, and `S(t)` is the coefficient of the cylinder over the periodic orbit. Under the total gluing maps the term `G` becomes an operator of order zero between pairs of functions on the two ends.

* `winN G`: this operator in the coordinates of the middle, `y ↦ M⁻¹ (G · (glued y), 0)`.
* **`exists_winN_bound`**: in the coordinates of the ends its norm is at most `C · |G|_{C^k}`, for all lengths of the neck.
* **`exists_winK_bound`**: on the constants, which have no decay, the norm is at most `C · e^{δ R} · |G|_{C^k}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)]
  {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

/-! ## 1. Operators which see only one part of the neck -/

section Loc

theorem B_B {n : ℕ} (a b : ℝ) (u : P n k hδ) : B n k hδ a (B n k hδ b u) = B n k hδ (a + b) u := by
  simp only [B_apply, shN_shN]
  exact Prod.ext (by rw [neg_add]) rfl

/-- A neck of length `R` is a neck of length `R - c` after a shift by `c`. -/
theorem loc_loc {n k' : ℕ} (a b : ℝ) (N : P n k hδ →L[ℝ] P n k' hδ) : loc a (loc b N) = loc (b + a) N := ContinuousLinearMap.ext fun u => by
  change (B n k' hδ a).symm ((B n k' hδ b).symm (N (B n k hδ b (B n k hδ a u)))) = (B n k' hδ (b + a)).symm (N (B n k hδ (b + a) u))
  rw [B_B]
  refine ((B n k' hδ (b + a)).symm_apply_eq.2 ?_).symm
  rw [← B_B b a ((B n k' hδ a).symm _), ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- `1` for `s ≥ -4`, `0` for `s ≤ -6`. -/
def wideP (s : ℝ) : ℝ := stdCutoff (-5 - s)

/-- `1` for `s ≤ 4`, `0` for `s ≥ 6`. -/
def wideM (s : ℝ) : ℝ := stdCutoff (-5 + s)

theorem mult_wideP (l : ℕ) : Mult l wideP := mult_cutP isCutoff_stdCutoff (-5) l
theorem mult_wideM (l : ℕ) : Mult l wideM := mult_cutM isCutoff_stdCutoff (-5) l
theorem wideP_one {s : ℝ} (hs : -4 ≤ s) : wideP s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
theorem wideM_one {s : ℝ} (hs : s ≤ 4) : wideM s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
theorem wideP_zero {s : ℝ} (hs : s ≤ -6) : wideP s = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)
theorem wideM_zero {s : ℝ} (hs : 6 ≤ s) : wideM s = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith)

/-- The cut-off functions `wideP`, `wideM`. -/
def wide₂ (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : P n k hδ →L[ℝ] P n k hδ := cut₂ n k hδ wideP wideM mult_wideP mult_wideM

variable (V) in
/-- **An operator which sees only the part `|s| ≤ 4` of the neck** has in the coordinates of the ends a norm bounded independently of the length. -/
theorem norm_loc_wide (hk : 2 ≤ k) (hδ : 0 ≤ δ) (k' : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : P (finrank ℝ V) k hδ →L[ℝ] P (finrank ℝ V) k' hδ, N ∘L wide₂ _ k hδ = N → ∀ R : ℝ, 3 ≤ R → ‖loc R N‖ ≤ C * ‖N‖ := by
  have m₁ : ∀ l, Mult l fun s => wideP (s - 3) := fun l => by
    have e : (fun s => wideP (s - 3)) = fun s => stdCutoff (-2 - s) := funext fun s => by rw [wideP]; congr 1; ring
    rw [e]; exact mult_cutP isCutoff_stdCutoff (-2) l
  have m₂ : ∀ l, Mult l fun s => wideM (s + 3) := fun l => by
    have e : (fun s => wideM (s + 3)) = fun s => stdCutoff (-2 + s) := funext fun s => by rw [wideM]; congr 1; ring
    rw [e]; exact mult_cutM isCutoff_stdCutoff (-2) l
  obtain ⟨D, hD, hD'⟩ := norm_loc_le (finrank ℝ V) k hδ m₁ m₂ (fun s hs => wideP_zero (by linarith)) fun s hs => wideM_zero (by linarith)
  refine ⟨D * Fintype.card (idx k') * (‖((B (finrank ℝ V) k' hδ 3).symm : P (finrank ℝ V) k' hδ →L[ℝ] P (finrank ℝ V) k' hδ)‖ * ‖(B (finrank ℝ V) k hδ 3 : P (finrank ℝ V) k hδ →L[ℝ] P (finrank ℝ V) k hδ)‖), by positivity, fun N hN R hR => ?_⟩
  have e1 : loc 3 N ∘L cut₂ _ k hδ _ _ m₁ m₂ = loc 3 N := ContinuousLinearMap.ext fun u => by
    have e2 : B _ k hδ 3 (cut₂ _ k hδ _ _ m₁ m₂ u) = wide₂ _ k hδ (B _ k hδ 3 u) := by
      rw [cut₂_apply, B_apply, wide₂, cut₂_apply, B_apply]
      refine Prod.ext ?_ ?_
      · refine Mdl.val_injective hk fun p => ?_
        rw [val_shN, val_cutN, val_cutN, val_shN, sub_neg_eq_add, add_sub_cancel_right]
      · refine Mdl.val_injective hk fun p => ?_
        rw [val_shN, val_cutN, val_cutN, val_shN, sub_add_cancel]
    change (B _ k' hδ 3).symm (N (B _ k hδ 3 _)) = (B _ k' hδ 3).symm (N (B _ k hδ 3 u))
    exact congrArg (B (finrank ℝ V) k' hδ 3).symm ((congrArg N e2).trans (DFunLike.congr_fun hN _))
  have e3 : loc R N = loc (R - 3) (loc 3 N ∘L cut₂ _ k hδ _ _ m₁ m₂) := by rw [e1, loc_loc]; congr 1; ring
  rw [e3]
  refine (hD' k' _ _ (by linarith)).trans ?_
  have b1 : ‖loc 3 N‖ ≤ ‖((B (finrank ℝ V) k' hδ 3).symm : P (finrank ℝ V) k' hδ →L[ℝ] P (finrank ℝ V) k' hδ)‖ * (‖N‖ * ‖(B (finrank ℝ V) k hδ 3 : P (finrank ℝ V) k hδ →L[ℝ] P (finrank ℝ V) k hδ)‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans (le_of_eq ?_)
  ring

end Loc

/-! ## 2. The term of order zero of the glued operator -/

/-- The glued function in the coordinates of the middle, `q₁ y₁ + q₂ y₂ + w₀ λ((y₁ + y₂) / 2)`. -/
def gluW (lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1) : P (finrank ℝ V) (k + 1) hδ →L[ℝ] Mdl.Sp V (k + 1) hδ :=
  ContinuousLinearMap.fst ℝ (Mdl.Sp V (k + 1) hδ) (Mdl.Sp V (k + 1) hδ) ∘L ((mulM (finrank ℝ V) (k + 1) hδ h).toContinuousLinearMap) +
    (cutL (Mdl.bas V) J (k + 1) hδ S.2.2 (test_w₀ h)).toContinuousLinearMap ∘L ((1 / 2 : ℝ) • lam ∘L (ContinuousLinearMap.fst ℝ (Mdl.Sp V (k + 1) hδ) (Mdl.Sp V (k + 1) hδ) + ContinuousLinearMap.snd ℝ (Mdl.Sp V (k + 1) hδ) (Mdl.Sp V (k + 1) hδ)))

theorem gluW_apply (lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1) (y : P (finrank ℝ V) (k + 1) hδ) : gluW h lam y = (mulM (finrank ℝ V) (k + 1) hδ h y).1 + cutL (Mdl.bas V) J (k + 1) hδ S.2.2 (test_w₀ h) (avP lam y) := rfl

/-- `f ↦ M⁻¹ (G f, 0)`. -/
def winF {G : ℝ × ℝ → V →L[ℝ] V} (hG : IsCoefMat (matG G)) : Mdl.Sp V k hδ →L[ℝ] P (finrank ℝ V) k hδ :=
  ((mulM (finrank ℝ V) k hδ h).symm.toContinuousLinearMap) ∘L ContinuousLinearMap.inl ℝ (Mdl.Sp V k hδ) (Mdl.Sp V k hδ) ∘L mulG k hδ G hG

/-- **The term `G` of the glued operator, on pairs of functions**: `y ↦ M⁻¹ (G · (glued y), 0)`. -/
def winN (lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1) {G : ℝ × ℝ → V →L[ℝ] V} (hG : IsCoefMat (matG G)) : P (finrank ℝ V) (k + 1) hδ →L[ℝ] P (finrank ℝ V) k hδ := winF h hG ∘L lowN (finrank ℝ V) k hδ ∘L gluW h lam

variable (V k hδ) in
theorem exists_winF_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ × ℝ → V →L[ℝ] V) (hG : IsCoefMat (matG G)) (M : ℝ), 0 ≤ M → (∀ i l, CkLe k M (matG G i l)) → ‖winF (k := k) (hδ := hδ) h hG‖ ≤ C * M := by
  refine ⟨‖(mulM (finrank ℝ V) k hδ h).symm.toContinuousLinearMap‖ * (finrank ℝ V * 4 ^ k), by positivity, fun G hG M hM hM' => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (norm_nonneg _)).trans (one_mul _).le)).trans ?_
  rw [mul_assoc]; exact norm_mulMat_le hG hM hM'

/-- `winN G` sees only the part `|s| ≤ 4`, if `G(s, t) = 0` for `|s| > 4`. -/
theorem winN_wide (hk : 2 ≤ k) {lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ) {G : ℝ × ℝ → V →L[ℝ] V} (hG : IsCoefMat (matG G)) (hz : ∀ p, 4 < |p.1| → G p = 0) :
    winN h lam hG ∘L wide₂ _ (k + 1) hδ = winN h lam hG := ContinuousLinearMap.ext fun y => by
  have hk1 : 2 ≤ k + 1 := by omega
  have e0 : avP lam (wide₂ _ (k + 1) hδ y) = avP lam y := by
    change (1 / 2 : ℝ) • lam (cutN _ (k + 1) hδ wideP mult_wideP y.1 + cutN _ (k + 1) hδ wideM mult_wideM y.2) = _
    rw [map_add, hl.loc mult_wideP fun s hs => wideP_one (by linarith [(abs_le.1 hs).1]), hl.loc mult_wideM fun s hs => wideM_one (by linarith [(abs_le.1 hs).2]), ← map_add]; rfl
  have e1 : mulG k hδ G hG (lowN _ k hδ (gluW h lam (wide₂ _ (k + 1) hδ y))) = mulG k hδ G hG (lowN _ k hδ (gluW h lam y)) := Mdl.val_injective hk fun p => by
    rw [val_mulG, val_mulG]
    rcases lt_or_ge 4 |p.1| with hp | hp
    · rw [hz p hp]; rfl
    · obtain ⟨p1, p2⟩ := abs_le.1 hp
      congr 1
      rw [Filler.val_lowN, Filler.val_lowN, gluW_apply, gluW_apply, e0]
      refine ((Mdl.valL hk1 p).map_add _ _).trans (Eq.trans ?_ ((Mdl.valL hk1 p).map_add _ _).symm)
      refine congrArg (· + _) ?_
      change Mdl.val hk1 _ p = Mdl.val hk1 _ p
      rw [(val_mulM hk1 h _ p).1, (val_mulM hk1 h _ p).1]
      change mC ρ θ 1 p.1 • Mdl.val hk1 (cutN _ (k + 1) hδ wideP mult_wideP y.1) p + mS ρ θ 1 p.1 • Mdl.val hk1 (cutN _ (k + 1) hδ wideM mult_wideM y.2) p = _
      rw [val_cutN, val_cutN, wideP_one p1, wideM_one p2, one_smul, one_smul]
  exact congrArg (fun z => (mulM _ k hδ h).symm (z, 0)) e1

variable (k hδ) in
/-- **The operators of order zero in the middle of the neck** are small in the coordinates of the ends if `G` is small with `k` derivatives. -/
theorem exists_winN_bound (hk : 2 ≤ k) {μ : (ℝ → ℝ) → ℝ} {lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ × ℝ → V →L[ℝ] V) (hG : IsCoefMat (matG G)) (M : ℝ), 0 ≤ M → (∀ i l, CkLe k M (matG G i l)) → (∀ p, 4 < |p.1| → G p = 0) → ∀ R : ℝ, 3 ≤ R → ‖loc R (winN h lam hG)‖ ≤ C * M := by
  obtain ⟨C₁, h1, b1⟩ := norm_loc_wide V (k := k + 1) (by omega) hδ k
  obtain ⟨C₂, h2, b2⟩ := exists_winF_bound V k hδ h
  refine ⟨C₁ * (C₂ * ‖lowN (finrank ℝ V) k hδ ∘L gluW h lam‖), by positivity, fun G hG M hM hM' hz R hR => ?_⟩
  refine (b1 _ (winN_wide h hk hl hG hz) R hR).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h1
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (b2 G hG M hM hM') (norm_nonneg _)).trans (le_of_eq (by ring))

/-- `a ↦ B_R⁻¹ M⁻¹ (G Ψ a, 0)`, for the constants `a`; `Ψ` is a cut-off function with the value `1` for `|s| ≤ 3`. -/
def winK {G : ℝ × ℝ → V →L[ℝ] V} (hG : IsCoefMat (matG G)) (R : ℝ) : kerLoops J S.1 →L[ℝ] P (finrank ℝ V) k hδ :=
  ((B (finrank ℝ V) k hδ R).symm.toContinuousLinearMap) ∘L winF h hG ∘L (cutL (Mdl.bas V) J k hδ S.2.2 test_Psi).toContinuousLinearMap

variable (J S k hδ) in
/-- **On the constants** the weight of the neck appears. -/
theorem exists_winK_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ × ℝ → V →L[ℝ] V) (hG : IsCoefMat (matG G)) (M : ℝ), 0 ≤ M → (∀ i l, CkLe k M (matG G i l)) → ∀ R : ℝ, 0 ≤ R → ‖winK (J := J) (S := S) (k := k) (hδ := hδ) h hG R‖ ≤ C * (Real.exp (δ * R) * M) := by
  obtain ⟨C₂, h2, b2⟩ := exists_winF_bound V k hδ h
  refine ⟨(Fintype.card (idx k) + Fintype.card (idx k)) * (C₂ * ‖(cutL (Mdl.bas V) J k hδ S.2.2 test_Psi).toContinuousLinearMap‖), by positivity, fun G hG M hM hM' R hR => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_B_symm_le hR) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (b2 G hG M hM hM') (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end SFT.Orientation
