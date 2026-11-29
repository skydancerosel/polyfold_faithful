import GWMemoir.NcAnyLocBase

/-!
# Every smooth almost complex structure gives data `NcLocData` on a ball

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 114: `Γ(w, u)` is
invertible for `w` near `u` (`Γ(u, u) = 1`).  For an arbitrary smooth almost complex structure
`J` on `E` and `R > 0` there is `D : NcLocData E` with `D.acs.J = J` on the closed ball of radius
`R` and `ε ≤ 1` (`exists_ncLocData`).

## The construction

* `r(w) = β(w) w`, `β` a smooth bump equal to `1` on the ball of radius `R` and `0` outside the
  ball of radius `2R`; `J ∘ r` is constant outside a ball (`IsFlat`).
* **The cutoff inverse** (`cutData`): for `J` constant outside a ball, `J` is uniformly continuous
  and bounded, so there is `δ > 0` with `Γ(w, u)` invertible for `‖w − u‖ < δ`.  With
  `s(e) = σ(e) e`, `σ` a bump equal to `1` for `‖e‖ ≤ δ/2` and `0` for `‖e‖ ≥ δ`, the map
  `C(w, u) = ½ (C₀ − J(u) C₀ J(w))`, `C₀ = Γ(u + s(w − u), u)⁻¹`, is smooth,
  `C(w, u) J(w) = J(u) C(w, u)`, `C(u, u) = 1`, and `C = Γ⁻¹` for `‖w − u‖ < δ/2`.
* **The frame** (`fr`): along the segment from `0` to `p`, `Φ(p) = ∏_k C((k+1)p/N, kp/N)`;
  `Φ(p) J(p) = J₀ Φ(p)`, and for `‖p‖ < N ε` its inverse is `∏_k Γ(·, ·)` in the reverse order.
* `J₁ = J ∘ r`, `J₂ = J₁ ∘ r`: the frame of `J₂` is `P(w) = Φ₁(r(w))`, `Φ₁` the frame of `J₁`
  (`J₂(w) = J₁(r(w))`), and its cutoff inverse is that of `J₂`.  On the ball of radius `R`,
  `J₂ = J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

namespace NcLocCons

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Almost complex structures from smooth maps -/

/-- The almost complex structure of a smooth `F` with `F(w)² = −1`. -/
def acsOfFun (F : E → E →L[ℝ] E) (hsq : ∀ w, F w ∘L F w = -ContinuousLinearMap.id ℝ E)
    (hF : ContDiff ℝ ∞ F) : AlmostComplexStructure E E where
  J := F
  sq := hsq
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact hF.contMDiff.contMDiffAt

/-- `J ∘ r` for a smooth `r : E → E`. -/
def acsComp (J : AlmostComplexStructure E E) {r : E → E} (hr : ContDiff ℝ ∞ r) :
    AlmostComplexStructure E E :=
  acsOfFun (fun w => J.J (r w)) (fun w => J.sq (r w)) (J.contDiff_model.comp hr)

lemma acsComp_J (J : AlmostComplexStructure E E) {r : E → E} (hr : ContDiff ℝ ∞ r) (w : E) :
    (acsComp J hr).J w = J.J (r w) := rfl

/-- `J` is constant outside a ball. -/
def IsFlat (J : AlmostComplexStructure E E) : Prop := ∃ R, ∀ w : E, R ≤ ‖w‖ → J.J w = J.J 0

variable {J : AlmostComplexStructure E E}

lemma IsFlat.bound (h : IsFlat J) : ∃ B, 0 ≤ B ∧ ∀ w, ‖J.J w‖ ≤ B := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    J.contDiff_model.continuous.continuousOn
  refine ⟨max (max B₁ ‖J.J 0‖) 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ R
  · exact (hB₁ w (mem_closedBall_zero_iff.2 hw)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rw [hR w (not_le.1 hw).le]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- **Near the diagonal `‖J(a) − J(b)‖ ‖J(b)‖ < 1`**, uniformly. -/
lemma IsFlat.exists_delta (h : IsFlat J) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ a b : E, ‖a - b‖ < δ → ‖J.J a - J.J b‖ * ‖J.J b‖ < 1 := by
  obtain ⟨B, hB0, hB⟩ := h.bound
  obtain ⟨R, hR⟩ := h
  have huc := (isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous
    J.contDiff_model.continuous.continuousOn
  obtain ⟨δ₀, hδ₀, H⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / (B + 1)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun a b hab => ?_⟩
  have hd : ‖J.J a - J.J b‖ < 1 / (B + 1) := by
    by_cases hin : ‖a‖ ≤ R + 1 ∧ ‖b‖ ≤ R + 1
    · have := H a (mem_closedBall_zero_iff.2 hin.1) b (mem_closedBall_zero_iff.2 hin.2)
        (by rw [dist_eq_norm]; exact hab.trans_le (min_le_left _ _))
      rwa [dist_eq_norm] at this
    · have h1 : ‖a - b‖ < 1 := hab.trans_le (min_le_right _ _)
      have ha := norm_sub_norm_le a b
      have hb := norm_sub_norm_le b a
      rw [norm_sub_rev] at hb
      have hRa : R ≤ ‖a‖ := by
        rcases not_and_or.1 hin with h | h <;> push Not at h <;> linarith
      have hRb : R ≤ ‖b‖ := by
        rcases not_and_or.1 hin with h | h <;> push Not at h <;> linarith
      rw [hR a hRa, hR b hRb, sub_self, norm_zero]
      positivity
  calc ‖J.J a - J.J b‖ * ‖J.J b‖ ≤ 1 / (B + 1) * B :=
        mul_le_mul hd.le (hB b) (norm_nonneg _) (by positivity)
    _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
        linarith

/-! ## 2. The cutoff inverse -/

/-- **A cutoff inverse of `Γ`**: smooth, complex linear from `J(w)` to `J(u)`, `1` on the
diagonal, and the inverse of `Γ(w, u)` for `‖w − u‖ < ε`. -/
structure CutData (J : AlmostComplexStructure E E) where
  C : E → E → E →L[ℝ] E
  contDiff_C : ContDiff ℝ ∞ (Function.uncurry C)
  C_conj : ∀ w u, C w u ∘L J.J w = J.J u ∘L C w u
  C_self : ∀ u, C u u = ContinuousLinearMap.id ℝ E
  eps : ℝ
  eps_pos : 0 < eps
  eps_le : eps ≤ 1
  C_gam : ∀ w u, ‖w - u‖ < eps → C w u ∘L gammaFlat J w u = ContinuousLinearMap.id ℝ E
  gam_C : ∀ w u, ‖w - u‖ < eps → gammaFlat J w u ∘L C w u = ContinuousLinearMap.id ℝ E

section Cut

variable (J) {δ : ℝ} (hδ : 0 < δ)

/-- The bump `σ` with `σ = 1` on `‖e‖ ≤ δ/2` and `σ = 0` on `‖e‖ ≥ δ`. -/
def sig : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩

/-- `s(e) = σ(e) e`. -/
def sv (e : E) : E := ((sig hδ : ContDiffBump (0 : E)) e : ℝ) • e

lemma contDiff_sv : ContDiff ℝ ∞ (sv hδ : E → E) :=
  (sig (E := E) hδ).contDiff.smul contDiff_id

lemma norm_sv_lt (e : E) : ‖sv hδ e‖ < δ := by
  by_cases he : ‖e‖ < δ
  · rw [sv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sig (E := E) hδ).nonneg]
    calc ((sig hδ : ContDiffBump (0 : E)) e : ℝ) * ‖e‖ ≤ 1 * ‖e‖ :=
          mul_le_mul_of_nonneg_right (sig (E := E) hδ).le_one (norm_nonneg _)
      _ < δ := by rw [one_mul]; exact he
  · have : ((sig hδ : ContDiffBump (0 : E)) e : ℝ) = 0 := (sig (E := E) hδ).zero_of_le_dist (by
      rw [dist_zero_right]; exact not_lt.1 he)
    rw [sv, this, zero_smul, norm_zero]; exact hδ

lemma sv_eq {e : E} (he : ‖e‖ ≤ δ / 2) : sv hδ e = e := by
  rw [sv, (sig (E := E) hδ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 he), one_smul]

lemma sv_zero : sv hδ (0 : E) = 0 := by rw [sv, smul_zero]

/-- `C₀(w, u) = Γ(u + s(w − u), u)⁻¹`. -/
def C0 (w u : E) : E →L[ℝ] E := Ring.inverse (gammaFlat J (u + sv hδ (w - u)) u)

/-- `C(w, u) = ½ (C₀ − J(u) C₀ J(w))`. -/
def Cc (w u : E) : E →L[ℝ] E := complexPart (J.J w) (J.J u) (C0 J hδ w u)

variable {J}

lemma isUnit_C0 (h : ∀ a b : E, ‖a - b‖ < δ → ‖J.J a - J.J b‖ * ‖J.J b‖ < 1) (w u : E) :
    (u + sv hδ (w - u), u) ∈ gammaFlatUnits J :=
  isUnit_gammaFlat J ((h _ _ (by rw [add_sub_cancel_left]; exact norm_sv_lt hδ _)).trans
    one_lt_two)

lemma contDiff_C0 (h : ∀ a b : E, ‖a - b‖ < δ → ‖J.J a - J.J b‖ * ‖J.J b‖ < 1) :
    ContDiff ℝ ∞ (Function.uncurry (C0 J hδ)) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set q : E × E → E × E := fun p => (p.2 + sv hδ (p.1 - p.2), p.2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_snd.add ((contDiff_sv hδ).comp (contDiff_fst.sub contDiff_snd))).prodMk contDiff_snd
  have e : Function.uncurry (C0 J hδ) =
      (fun p : E × E => Ring.inverse (gammaFlat J p.1 p.2)) ∘ q := rfl
  rw [e]
  exact (contDiffAt_ringInverse_gammaFlat J (isUnit_C0 hδ h p.1 p.2)).comp p hq.contDiffAt

lemma contDiff_Cc (h : ∀ a b : E, ‖a - b‖ < δ → ‖J.J a - J.J b‖ * ‖J.J b‖ < 1) :
    ContDiff ℝ ∞ (Function.uncurry (Cc J hδ)) := by
  have hJ := J.contDiff_model
  have h0 := contDiff_C0 hδ h
  simp only [Function.uncurry_def, Cc, complexPart] at h0 ⊢
  exact (h0.sub ((hJ.comp contDiff_snd).clm_comp (h0.clm_comp (hJ.comp contDiff_fst)))).const_smul
    (1 / 2 : ℝ)

lemma C0_near {w u : E} (hwu : ‖w - u‖ ≤ δ / 2) :
    C0 J hδ w u = Ring.inverse (gammaFlat J w u) := by
  rw [C0, sv_eq hδ hwu, add_sub_cancel]

lemma Cc_near (h : ∀ a b : E, ‖a - b‖ < δ → ‖J.J a - J.J b‖ * ‖J.J b‖ < 1) {w u : E}
    (hwu : ‖w - u‖ ≤ δ / 2) : Cc J hδ w u = Ring.inverse (gammaFlat J w u) := by
  obtain ⟨U, hU⟩ : IsUnit (gammaFlat J w u) := by
    have := isUnit_C0 hδ h w u
    rwa [sv_eq hδ hwu, add_sub_cancel] at this
  rw [Cc, C0_near hδ hwu]
  refine complexPart_of_comm (J.sq u) ?_
  have hc := gammaFlat_comp J w u
  rw [← hU] at hc ⊢
  rw [Ring.inverse_unit]
  have hc' : (U : E →L[ℝ] E) * J.J u = J.J w * U := hc
  change (↑U⁻¹ : E →L[ℝ] E) * J.J w = J.J u * ↑U⁻¹
  calc (↑U⁻¹ : E →L[ℝ] E) * J.J w = ↑U⁻¹ * (J.J w * U) * ↑U⁻¹ := by
        rw [mul_assoc _ _ (↑U⁻¹ : E →L[ℝ] E), mul_assoc (J.J w), Units.mul_inv, mul_one]
    _ = ↑U⁻¹ * (U * J.J u) * ↑U⁻¹ := by rw [hc']
    _ = J.J u * ↑U⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- **The cutoff inverse of a structure constant outside a ball.** -/
def cutData (hf : IsFlat J) : CutData J :=
  let hd := hf.exists_delta
  { C := Cc J hd.choose_spec.1
    contDiff_C := contDiff_Cc hd.choose_spec.1 hd.choose_spec.2.2
    C_conj := fun w u => complexPart_comp (J.sq w) (J.sq u)
    C_self := fun u => by
      rw [Cc, C0, sub_self, sv_zero, add_zero, gammaFlat_self]
      have : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
        Ring.inverse_one _
      rw [this]
      exact complexPart_of_comm (J.sq u) (by ext; rfl)
    eps := hd.choose / 2
    eps_pos := by have := hd.choose_spec.1; positivity
    eps_le := by have := hd.choose_spec.2.1; linarith
    C_gam := fun w u hwu => by
      rw [Cc_near hd.choose_spec.1 hd.choose_spec.2.2 hwu.le]
      obtain ⟨U, hU⟩ : IsUnit (gammaFlat J w u) := by
        have := isUnit_C0 hd.choose_spec.1 hd.choose_spec.2.2 w u
        rwa [sv_eq hd.choose_spec.1 hwu.le, add_sub_cancel] at this
      rw [← hU, Ring.inverse_unit]; exact U.inv_mul
    gam_C := fun w u hwu => by
      rw [Cc_near hd.choose_spec.1 hd.choose_spec.2.2 hwu.le]
      obtain ⟨U, hU⟩ : IsUnit (gammaFlat J w u) := by
        have := isUnit_C0 hd.choose_spec.1 hd.choose_spec.2.2 w u
        rwa [sv_eq hd.choose_spec.1 hwu.le, add_sub_cancel] at this
      rw [← hU, Ring.inverse_unit]; exact U.mul_inv }

end Cut

/-! ## 3. The frame along a segment -/

section Frame

variable (c : CutData J) (N : ℕ)

/-- `Φ_k(p) = ∏_{i < k} C((i+1)p/N, ip/N)`. -/
def fr : ℕ → E → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | k + 1, p => fr k p ∘L c.C ((((k : ℝ) + 1) / N) • p) (((k : ℝ) / N) • p)

/-- `Ψ_k(p) = ∏_{i < k} Γ((i+1)p/N, ip/N)`, in the reverse order. -/
def frI : ℕ → E → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | k + 1, p => gammaFlat J ((((k : ℝ) + 1) / N) • p) (((k : ℝ) / N) • p) ∘L frI k p

lemma fr_conj : ∀ (k : ℕ) (p : E),
    fr c N k p ∘L J.J (((k : ℝ) / N) • p) = J.J 0 ∘L fr c N k p
  | 0, p => by simp [fr]
  | k + 1, p => by
    simp only [fr]
    push_cast
    rw [ContinuousLinearMap.comp_assoc, c.C_conj, ← ContinuousLinearMap.comp_assoc, fr_conj k p,
      ContinuousLinearMap.comp_assoc]

lemma contDiff_fr : ∀ k : ℕ, ContDiff ℝ ∞ (fr c N k)
  | 0 => contDiff_const
  | k + 1 => (contDiff_fr k).clm_comp (c.contDiff_C.comp
      ((contDiff_const.smul contDiff_id).prodMk (contDiff_const.smul contDiff_id)))

lemma contDiff_frI : ∀ k : ℕ, ContDiff ℝ ∞ (frI (J := J) N k)
  | 0 => contDiff_const
  | k + 1 => ((contDiff_gammaFlat J).comp
      ((contDiff_const.smul contDiff_id).prodMk (contDiff_const.smul contDiff_id))).clm_comp
      (contDiff_frI k)

lemma fr_zero : ∀ k : ℕ, fr c N k 0 = ContinuousLinearMap.id ℝ E
  | 0 => rfl
  | k + 1 => by simp only [fr, smul_zero, c.C_self, fr_zero k, ContinuousLinearMap.id_comp]

lemma step_norm (hN : 0 < N) (k : ℕ) (p : E) :
    ‖(((k : ℝ) + 1) / N) • p - ((k : ℝ) / N) • p‖ = ‖p‖ / N := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by field_simp; ring
  rw [e, abs_of_pos (by positivity)]
  ring

lemma fr_frI (hN : 0 < N) {p : E} (hp : ‖p‖ / N < c.eps) :
    ∀ k : ℕ, fr c N k p ∘L frI (J := J) N k p = ContinuousLinearMap.id ℝ E
  | 0 => rfl
  | k + 1 => by
    simp only [fr, frI]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (c.C _ _),
      c.C_gam _ _ (by rw [step_norm N hN]; exact hp), ContinuousLinearMap.id_comp,
      fr_frI hN hp k]

lemma frI_fr (hN : 0 < N) {p : E} (hp : ‖p‖ / N < c.eps) :
    ∀ k : ℕ, frI (J := J) N k p ∘L fr c N k p = ContinuousLinearMap.id ℝ E
  | 0 => rfl
  | k + 1 => by
    simp only [fr, frI]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (frI (J := J) N k p),
      frI_fr hN hp k, ContinuousLinearMap.id_comp,
      c.gam_C _ _ (by rw [step_norm N hN]; exact hp)]

lemma fr_conj_top (hN : 0 < N) (p : E) : fr c N N p ∘L J.J p = J.J 0 ∘L fr c N N p := by
  have h := fr_conj c N N p
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rwa [div_self hN', one_smul] at h

end Frame

/-! ## 4. The compression `r` and the data -/

section Data

variable {R : ℝ} (hR : 0 < R)

/-- The bump `β` with `β = 1` on `‖w‖ ≤ R` and `β = 0` on `‖w‖ ≥ 2R`. -/
def bet : ContDiffBump (0 : E) := ⟨R, 2 * R, hR, by linarith⟩

/-- `r(w) = β(w) w`. -/
def rc (w : E) : E := ((bet hR : ContDiffBump (0 : E)) w : ℝ) • w

lemma contDiff_rc : ContDiff ℝ ∞ (rc hR : E → E) := (bet (E := E) hR).contDiff.smul contDiff_id

lemma rc_zero : rc hR (0 : E) = 0 := by rw [rc, smul_zero]

lemma rc_eq {w : E} (hw : ‖w‖ ≤ R) : rc hR w = w := by
  rw [rc, (bet (E := E) hR).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), one_smul]

lemma rc_far {w : E} (hw : 2 * R ≤ ‖w‖) : rc hR w = 0 := by
  rw [rc, (bet (E := E) hR).zero_of_le_dist (by rw [dist_zero_right]; exact hw), zero_smul]

lemma norm_rc_le (w : E) : ‖rc hR w‖ ≤ 2 * R := by
  by_cases hw : ‖w‖ < 2 * R
  · rw [rc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (bet (E := E) hR).nonneg]
    calc ((bet hR : ContDiffBump (0 : E)) w : ℝ) * ‖w‖ ≤ 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right (bet (E := E) hR).le_one (norm_nonneg _)
      _ ≤ 2 * R := by rw [one_mul]; exact hw.le
  · rw [rc_far hR (not_lt.1 hw), norm_zero]; linarith

lemma isFlat_acsComp (J : AlmostComplexStructure E E) : IsFlat (acsComp J (contDiff_rc hR)) :=
  ⟨2 * R, fun w hw => by rw [acsComp_J, acsComp_J, rc_far hR hw, rc_zero]⟩

variable (J)

/-- `J₁ = J ∘ r`. -/
abbrev J1 : AlmostComplexStructure E E := acsComp J (contDiff_rc hR)

/-- `J₂ = J₁ ∘ r`. -/
abbrev J2 : AlmostComplexStructure E E := acsComp (J1 J hR) (contDiff_rc hR)

/-- The number of steps of the frame. -/
def nSteps : ℕ := Nat.ceil (2 * R / (cutData (isFlat_acsComp hR J)).eps) + 1

lemma nSteps_pos : 0 < nSteps J hR := Nat.succ_pos _

lemma step_small (w : E) :
    ‖rc hR w‖ / nSteps J hR < (cutData (isFlat_acsComp hR J)).eps := by
  set c := cutData (isFlat_acsComp hR J)
  have hN : (0 : ℝ) < nSteps J hR := by exact_mod_cast nSteps_pos J hR
  have hc := c.eps_pos
  have h1 : 2 * R / c.eps < nSteps J hR := by
    have := Nat.le_ceil (2 * R / c.eps)
    simp only [nSteps, Nat.cast_add, Nat.cast_one]
    linarith
  rw [div_lt_iff₀ hN]
  rw [div_lt_iff₀ hc] at h1
  nlinarith [norm_rc_le hR w]

/-- **The data `NcLocData` for `J₂ = J ∘ r ∘ r`.** -/
def locData : NcLocData E :=
  let c := cutData (isFlat_acsComp hR J)
  let c₂ := cutData (isFlat_acsComp hR (J1 J hR))
  let N := nSteps J hR
  { acs := J2 J hR
    P := fun w => fr c N N (rc hR w)
    Q := fun w => frI (J := J1 J hR) N N (rc hR w)
    contDiff_P := (contDiff_fr c N N).comp (contDiff_rc hR)
    contDiff_Q := (contDiff_frI (J := J1 J hR) N N).comp (contDiff_rc hR)
    P_Q := fun w => fr_frI c N (nSteps_pos J hR) (step_small J hR w) N
    Q_P := fun w => frI_fr c N (nSteps_pos J hR) (step_small J hR w) N
    P_conj := fun w => by
      have h := fr_conj_top c N (nSteps_pos J hR) (rc hR w)
      change fr c N N (rc hR w) ∘L (J1 J hR).J (rc hR w) =
        (J1 J hR).J (rc hR 0) ∘L fr c N N (rc hR w)
      rw [rc_zero]; exact h
    P_zero := by
      rw [rc_zero]; exact fr_zero c N N
    C := c₂.C
    contDiff_C := c₂.contDiff_C
    C_conj := c₂.C_conj
    C_self := c₂.C_self
    eps := c₂.eps
    eps_pos := c₂.eps_pos
    C_gam := c₂.C_gam
    gam_C := c₂.gam_C }

lemma locData_eps_le : (locData J hR).eps ≤ 1 := (cutData (isFlat_acsComp hR (J1 J hR))).eps_le

lemma locData_J {w : E} (hw : ‖w‖ ≤ R) : (locData J hR).acs.J w = J.J w := by
  change J.J (rc hR (rc hR w)) = J.J w
  rw [rc_eq hR hw, rc_eq hR hw]

end Data

end NcLocCons

/-- **Every smooth almost complex structure gives `NcLocData` on a ball**: for `R > 0` there is
`D : NcLocData E` with `D.acs.J = J` on the closed ball of radius `R` and `ε ≤ 1`. -/
theorem exists_ncLocData {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (J : AlmostComplexStructure E E) {R : ℝ} (hR : 0 < R) :
    ∃ D : NcLocData E, D.eps ≤ 1 ∧ ∀ w : E, ‖w‖ ≤ R → D.acs.J w = J.J w :=
  ⟨NcLocCons.locData J hR, NcLocCons.locData_eps_le J hR, fun _ hw => NcLocCons.locData_J J hR hw⟩

end GWMemoir
