import GWMemoir.ScSmoothHatAllBase

/-!
# Theorem 2.50(2): `π̂` is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.50,
p. 52: the map `π̂ : B_{1/2} ⊕ F → F`, `(a, ξ) ↦ π̂_a ξ`, is sc-smooth, where
`F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` (the memoir takes `ℓ = 2`; the proof here
works for every `ℓ`).  The gluing profile is the exponential one.

* `piHatOp a`: `π̂_a` as an sc-operator `F → F` (`π̂_a = id` for `a = 0` and for `|a| ≥ 1/2`).
* `hasFDerivAt_piHatT_zero`: for `ξ ∈ F_{m+1}`, `a ↦ π̂_a ξ ∈ F_m` has derivative `0` at `a = 0`
  (the loss estimate `‖π̂_a ξ - ξ‖_m ≤ c |a|² ‖ξ‖_{m+1}`).
* `piHatDer16`: the derivative family `(a, b) ↦ ∂_a π̂_a · b`, the descent of the sixteen terms
  `hatD16` along the quotient map `qSc`; it vanishes at `a = 0`.
* `isScFam_piHatOp`: `π̂` is in the class `IsScFam n` for every `n`.
* `isScSmooth_piHatSc`: `π̂` is sc-smooth on `B_{1/2} ⊕ F`, for every `ℓ` and every cut-off.
* `memoir_theorem_2_50_two`: `MemoirTheorem250Two` holds.
-/

open Set Filter Topology Polyfold Asymptotics

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

section Op

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Fh" => scFHat ℓ δ h0 hmono

/-- `π̂_a` as an sc-operator `F → F`. -/
def piHatOp (a : ℂ) : ScOperator (Fh) (Fh) where
  lvl m := piHatT ℓ δ h0 hmono hβ m a
  incl_comm m x := by
    unfold piHatT
    split_ifs with h
    · exact piHatLvl_incl ℓ δ h0 hmono hβ _ _ m x
    · rfl

lemma famC_piHatOp : FamC (ballπ (ContinuousLinearMap.id ℝ ℂ)) (piHatOp ℓ δ h0 hmono hβ) :=
  fun m p hp => (continuousAt_piHatT ℓ δ h0 hmono hβ m (a₀ := p.1) hp.1 p.2).continuousWithinAt

/-- **The derivative at `a = 0`**: for `ξ ∈ F_{m+1}`, `a ↦ π̂_a ξ ∈ F_m` has derivative `0` at
`a = 0`, since `‖π̂_a ξ - ξ‖_m ≤ c |a|² ‖ξ‖_{m+1}` for `0 < |a| < 1/2`. -/
theorem hasFDerivAt_piHatT_zero (m : ℕ) (ξ : (Fh) (m + 1)) :
    HasFDerivAt (fun a => piHatT ℓ δ h0 hmono hβ m a ((Fh).incl m ξ)) (0 : ℂ →L[ℝ] (Fh) m) 0 := by
  obtain ⟨A, hA, hdec⟩ := piHatLvl_incl_sub_le ℓ δ h0 hmono hβ m
  obtain ⟨c, hc, hsq⟩ := decayB_le_sq δ hmono m
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hb : (fun h : ℂ => piHatT ℓ δ h0 hmono hβ m (0 + h) ((Fh).incl m ξ) -
      piHatT ℓ δ h0 hmono hβ m 0 ((Fh).incl m ξ) - (0 : ℂ →L[ℝ] (Fh) m) h) =O[𝓝 0]
      fun h : ℂ => ‖h‖ ^ 2 := by
    refine IsBigO.of_bound (A * c * ‖ξ‖) (Eventually.of_forall fun h => ?_)
    rw [zero_add, piHatT_zero, zero_apply, sub_zero,
      ContinuousLinearMap.id_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold piHatT
    split_ifs with hh
    · refine (hdec _ (two_le_glLength hh.1 hh.2) (glTwist h) ξ).trans ?_
      calc A * decayB δ m (glLength h) * ‖ξ‖ ≤ A * (c * ‖h‖ ^ 2) * ‖ξ‖ := by
            gcongr; exact hsq h hh.1
        _ = A * c * ‖ξ‖ * ‖h‖ ^ 2 := by ring
    · rw [ContinuousLinearMap.id_apply, sub_self, norm_zero]; positivity
  exact hb.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-- `∂_a π̂_a 0 = 0`. -/
lemma piHatDa_zero {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (m : ℕ) :
    piHatDa ℓ δ h0 hmono hβ m a 0 = 0 := by
  have := piHatDa_smul ℓ δ h0 hmono hβ m ha ha' 0 0
  rwa [zero_smul, zero_smul] at this

lemma hatD16_ker (q : ℂ × ℂ) (_ : q.1 ∈ ballπ (ContinuousLinearMap.id ℝ ℂ)) (m : ℕ)
    (x : (Xr ℓ δ h0 hmono) (m + 1)) (hx : qSc ℓ δ h0 hmono (m + 1) x = 0) :
    hatD16 ℓ δ h0 hmono hβ q m x = 0 := by
  by_cases h : q.1 ≠ 0 ∧ ‖q.1‖ < 1 / 2
  · have e : q = (q.1, q.2) := rfl
    rw [e, ← piHatDa_eq_hatD16 ℓ δ h0 hmono hβ h.1 h.2 q.2 m x, hx,
      piHatDa_zero ℓ δ h0 hmono hβ h.1 h.2]
    rfl
  · exact hatD16_of_not ℓ δ h0 hmono hβ h m x

/-- **The derivative family** `(a, b) ↦ ∂_a π̂_a · b`, as sc-operators `F¹ → F`: the sixteen
terms `hatD16`, descended along `qSc`. -/
def piHatDer16 : ℂ × ℂ → ScOperator (Fh).shift (Fh) :=
  descFam (qSc ℓ δ h0 hmono) (qSc_surjective ℓ δ h0 hmono) (ballπ (ContinuousLinearMap.id ℝ ℂ))
    (hatD16 ℓ δ h0 hmono hβ) (hatD16_ker ℓ δ h0 hmono hβ)

lemma piHatDer16_apply {q : ℂ × ℂ} (hq : q.1 ∈ ballπ (ContinuousLinearMap.id ℝ ℂ)) (m : ℕ)
    (x : (Xr ℓ δ h0 hmono) (m + 1)) :
    piHatDer16 ℓ δ h0 hmono hβ q m (qSc ℓ δ h0 hmono (m + 1) x) = hatD16 ℓ δ h0 hmono hβ q m x :=
  descFam_apply _ _ _ _ _ hq m x

lemma famD_piHatOp : FamD (ballπ (ContinuousLinearMap.id ℝ ℂ)) (piHatOp ℓ δ h0 hmono hβ)
    (piHatDer16 ℓ δ h0 hmono hβ) := by
  intro m ξ a ha
  obtain ⟨x, rfl⟩ := qSc_surjective ℓ δ h0 hmono (m + 1) ξ
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · refine ⟨piHatDa ℓ δ h0 hmono hβ m a (qSc ℓ δ h0 hmono (m + 1) x),
      hasFDerivAt_piHatDa ℓ δ h0 hmono hβ m h.1 h.2 _, fun b => ?_⟩
    rw [piHatDer16_apply ℓ δ h0 hmono hβ (q := (a, b)) ha m x]
    exact piHatDa_eq_hatD16 ℓ δ h0 hmono hβ h.1 h.2 b m x
  · have ha0 : a = 0 := by
      by_contra h'
      exact h ⟨h', ha⟩
    subst ha0
    refine ⟨0, hasFDerivAt_piHatT_zero ℓ δ h0 hmono hβ m _, fun b => ?_⟩
    rw [piHatDer16_apply ℓ δ h0 hmono hβ (q := (0, b)) ha m x,
      hatD16_of_not ℓ δ h0 hmono hβ h m x]
    rfl

/-- **`π̂` is in the class `IsScFam n`** for every `n`. -/
theorem isScFam_piHatOp (n : ℕ) :
    IsScFam n ℂ (Fh) (Fh) (ballπ (ContinuousLinearMap.id ℝ ℂ)) (piHatOp ℓ δ h0 hmono hβ) := by
  cases n with
  | zero => exact famC_piHatOp ℓ δ h0 hmono hβ
  | succ n =>
    refine ⟨famC_piHatOp ℓ δ h0 hmono hβ, piHatDer16 ℓ δ h0 hmono hβ,
      famD_piHatOp ℓ δ h0 hmono hβ, ?_⟩
    exact IsScFam.descend ((isOpen_ballπ _).prod isOpen_univ) (qSc ℓ δ h0 hmono).shift
      (fun m => qSc_surjective ℓ δ h0 hmono (m + 1))
      (fun q hq m x => piHatDer16_apply ℓ δ h0 hmono hβ hq.1 m x)
      (isScFam_hatD16 ℓ δ h0 hmono hβ n)

lemma famMap_piHatOp : famMap (piHatOp ℓ δ h0 hmono hβ) = piHatSc ℓ δ h0 hmono hβ := by
  funext p
  change piHatT ℓ δ h0 hmono hβ 0 p.1 p.2 = _
  unfold piHatT piHatSc
  split_ifs <;> rfl

lemma famDom_ballπ :
    famDom (Fh) (ballπ (ContinuousLinearMap.id ℝ ℂ)) =
      {p : ((ScBanach.const ℂ).prod (Fh)) 0 | ‖p.1‖ < 1 / 2} := rfl

/-- **Theorem 2.50(2)** (Memoir p. 52), for every `ℓ` and every cut-off `β`: the map
`π̂ : B_{1/2} ⊕ F → F`, `(a, ξ) ↦ π̂_a ξ`, is sc-smooth, where
`F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
theorem isScSmooth_piHatSc :
    IsScSmooth (E := (ScBanach.const ℂ).prod (Fh)) (F := Fh) {p | ‖p.1‖ < 1 / 2}
      (piHatSc ℓ δ h0 hmono hβ) := fun n => by
  rw [← famDom_ballπ, ← famMap_piHatOp]
  exact (isScFam_piHatOp ℓ δ h0 hmono hβ n).isSck (isOpen_ballπ _)

end Op

/-- **Theorem 2.50(2)** (Memoir Theorem 2.50, p. 52): `π̂ : B_{1/2} ⊕ F → F` is sc-smooth, for
`F_m = H^{2+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{2+m,δ_m}(ℝ⁻ × S¹)`, the exponential gluing profile, and every
cut-off `β`; no hypothesis. -/
theorem memoir_theorem_2_50_two (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : MemoirTheorem250Two δ h0 hmono hβ :=
  isScSmooth_piHatSc 2 δ h0 hmono hβ

end GWMemoir.Neck
