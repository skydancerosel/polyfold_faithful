import GWMemoir.HalfNormEquiv

/-!
# The intrinsic norms of `E_m`, `F_m`, and Propositions 4.13, 4.14 with intrinsic norms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–51) and
§4.3 (pp. 107–108).

* `F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` (`scFHat`, `ℓ = 2` in the memoir), with the
  intrinsic norm `|(ξ⁺, ξ⁻)|²_{F_m} = |ξ⁺|²_{ℝ⁺} + |ξ⁻|²_{ℝ⁻}` (`halfN_FSq`).
* `E_m`: pairs `(η⁺, η⁻)` with a common asymptotic constant `c`, `η^± = c + r^±`,
  `r^± ∈ H^{3+m,δ_m}(ℝ^± × S¹)`; in the formalization `(c, r⁺, r⁻) ∈ ℝ ⊕ F_m` at offset `3`
  (`scPair`), with the intrinsic norm `|(η⁺, η⁻)|²_{E_m} = |c|² + |r⁺|²_{ℝ⁺} + |r⁻|²_{ℝ⁻}`
  (`halfN_ESq`).

The formalization's level norms are the product (max) norms of the quotient norms of
`GWMemoir.Scales`.  **`halfN_F_norm_equiv`, `halfN_E_norm_equiv`**: on every level `m` the
squared intrinsic norms and the squared level norms are equivalent, with constants depending on
`m` (and `ℓ`, `δ`) only.

**`memoir_proposition_4_13_intrinsic_full`, `memoir_proposition_4_14_intrinsic_full`**:
Propositions 4.13 and 4.14 with intrinsic norms on both sides: on `F_m` (resp. `E_m`) the norms
above, on `Ĝ^a_m` (resp. `G^a_m`) the norm (4.7) on `Z_a = [0, R] × S¹` itself
(`zaN_GHatSq`, `zaN_GSq` of `GWMemoir.ZaNormProps`) and (4.8) on `C_a`.  The constants do not
depend on the gluing parameter.

`halfN_hyps_witness`: the hypotheses (`δ₀ ≥ 0`, `δ` strictly increasing, a cut-off `β` with (2.1),
and the reflection constant `M`) are satisfied, by `δ_m = m + 1`, `stdCutoff`, `zaN_G_bound`.
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The intrinsic norm of `F_m` -/

section FNorm

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The intrinsic squared norm of `F_m`**:
`|(ξ⁺, ξ⁻)|²_{F_m} = ∑_{|α| ≤ ℓ+m} ∫_{ℝ⁺ × S¹} |D^α ξ⁺|² e^{2δ_m|s|}`
`                 + ∑_{|α| ≤ ℓ+m} ∫_{ℝ⁻ × S¹} |D^α ξ⁻|² e^{2δ_m|s|}`. -/
def halfN_FSq (m : ℕ) (ξ : (scFHat ℓ δ h0 hmono) m) : ℝ≥0∞ :=
  halfN_PSq ℓ δ h0 hmono m ξ.1 + halfN_NSq ℓ δ h0 hmono m ξ.2

variable {ℓ δ h0 hmono}

/-- `halfN_FSq` on representatives `a ↦ ξ⁺`, `b ↦ ξ⁻`. -/
theorem halfN_FSq_eq {m : ℕ} {ξ : (scFHat ℓ δ h0 hmono) m}
    (a b : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (ha : qPo ℓ δ h0 hmono m a = ξ.1)
    (hb : qNo ℓ δ h0 hmono m b = ξ.2) :
    halfN_FSq ℓ δ h0 hmono m ξ = guSq (halfN_wP (δ m)) a + guSq (halfN_wN (δ m)) b := by
  rw [halfN_FSq, halfN_PSq_eq a ha, halfN_NSq_eq b hb]

lemma halfN_sq_max_le (x y : ℝ) :
    ENNReal.ofReal (max x y ^ 2) ≤ ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (y ^ 2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total x y with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg x]
  · rw [max_eq_left h]; nlinarith [sq_nonneg y]

variable (ℓ δ h0 hmono)

/-- **The intrinsic norm of `F_m` is equivalent to the level norm**: for every `m` there is
`C ≥ 1` with `|ξ|²_{F_m} ≤ C ‖ξ‖²` and `‖ξ‖² ≤ C |ξ|²_{F_m}`, `‖·‖` the norm of
`(scFHat ℓ δ h0 hmono) m`. -/
theorem halfN_F_norm_equiv (m : ℕ) : ∃ C, 1 ≤ C ∧ ∀ ξ : (scFHat ℓ δ h0 hmono) m,
    halfN_FSq ℓ δ h0 hmono m ξ ≤ ENNReal.ofReal C * ENNReal.ofReal (‖ξ‖ ^ 2) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2) ≤ ENNReal.ofReal C * halfN_FSq ℓ δ h0 hmono m ξ := by
  obtain ⟨Cp, hCp, hp⟩ := halfN_P_norm_equiv ℓ δ h0 hmono m
  obtain ⟨Cn, hCn, hn⟩ := halfN_N_norm_equiv ℓ δ h0 hmono m
  refine ⟨Cp + Cn, by linarith, fun ξ => ⟨?_, ?_⟩⟩
  · have hnrm : ‖ξ‖ = max ‖ξ.1‖ ‖ξ.2‖ := rfl
    have e1 : ‖ξ.1‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnrm ▸ le_max_left _ _) 2
    have e2 : ‖ξ.2‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnrm ▸ le_max_right _ _) 2
    calc halfN_FSq ℓ δ h0 hmono m ξ
        ≤ ENNReal.ofReal (‖ξ.1‖ ^ 2) + ENNReal.ofReal (‖ξ.2‖ ^ 2) :=
          add_le_add (hp _).1 (hn _).1
      _ ≤ ENNReal.ofReal (‖ξ‖ ^ 2) + ENNReal.ofReal (‖ξ‖ ^ 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2)
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (‖ξ‖ ^ 2) := by
          rw [ENNReal.ofReal_ofNat, two_mul]
      _ ≤ _ := zaN_mulR (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have hP : ENNReal.ofReal Cp ≤ ENNReal.ofReal (Cp + Cn) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hN : ENNReal.ofReal Cn ≤ ENNReal.ofReal (Cp + Cn) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (‖ξ‖ ^ 2)
        ≤ ENNReal.ofReal (‖ξ.1‖ ^ 2) + ENNReal.ofReal (‖ξ.2‖ ^ 2) :=
          halfN_sq_max_le _ _
      _ ≤ ENNReal.ofReal Cp * halfN_PSq ℓ δ h0 hmono m ξ.1 +
            ENNReal.ofReal Cn * halfN_NSq ℓ δ h0 hmono m ξ.2 :=
          add_le_add (hp _).2 (hn _).2
      _ ≤ ENNReal.ofReal (Cp + Cn) * halfN_PSq ℓ δ h0 hmono m ξ.1 +
            ENNReal.ofReal (Cp + Cn) * halfN_NSq ℓ δ h0 hmono m ξ.2 :=
          add_le_add (zaN_mulR hP _) (zaN_mulR hN _)
      _ = _ := by rw [halfN_FSq, mul_add]

end FNorm

/-! ## 2. The intrinsic norm of `E_m` -/

section ENorm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The intrinsic squared norm of `E_m`**: for `(η⁺, η⁻)` with common asymptotic constant `c`,
`η^± = c + r^±`, `|(η⁺, η⁻)|²_{E_m} = |c|² + |r⁺|²_{ℝ⁺} + |r⁻|²_{ℝ⁻}` at regularity `3 + m`,
weight `δ_m`; in the formalization `x = (c, (r⁺, r⁻))`. -/
def halfN_ESq (m : ℕ) (x : (scPair δ h0 hmono) m) : ℝ≥0∞ :=
  ENNReal.ofReal (x.1 ^ 2) + halfN_FSq 3 δ h0 hmono m x.2

/-- **The intrinsic norm of `E_m` is equivalent to the level norm**: for every `m` there is
`C ≥ 1` with `|x|²_{E_m} ≤ C ‖x‖²` and `‖x‖² ≤ C |x|²_{E_m}`, `‖·‖` the norm of
`(scPair δ h0 hmono) m`. -/
theorem halfN_E_norm_equiv (m : ℕ) : ∃ C, 1 ≤ C ∧ ∀ x : (scPair δ h0 hmono) m,
    halfN_ESq δ h0 hmono m x ≤ ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ 2) ∧
      ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal C * halfN_ESq δ h0 hmono m x := by
  obtain ⟨C, hC, h⟩ := halfN_F_norm_equiv 3 δ h0 hmono m
  refine ⟨C + 1, by linarith, fun x => ⟨?_, ?_⟩⟩
  · have hn : ‖x‖ = max ‖x.1‖ ‖x.2‖ := rfl
    have e1 : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn ▸ le_max_left _ _) 2
    have e2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hn ▸ le_max_right _ _) 2
    calc halfN_ESq δ h0 hmono m x
        ≤ ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal e1)
            ((h x.2).1.trans (zaN_mulL (ENNReal.ofReal_le_ofReal e2) _))
      _ = _ := by
          rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one, add_mul,
            one_mul, add_comm]
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hC1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    have hn : ‖x‖ = max |x.1| ‖x.2‖ := rfl
    calc ENNReal.ofReal (‖x‖ ^ 2)
        ≤ ENNReal.ofReal (|x.1| ^ 2) + ENNReal.ofReal (‖x.2‖ ^ 2) := by
          rw [hn]; exact halfN_sq_max_le _ _
      _ ≤ ENNReal.ofReal (C + 1) * ENNReal.ofReal (x.1 ^ 2) +
            ENNReal.ofReal (C + 1) * halfN_FSq 3 δ h0 hmono m x.2 := by
          rw [sq_abs]
          exact add_le_add (le_mul_of_one_le_left bot_le h1) ((h x.2).2.trans (zaN_mulR hC1 _))
      _ = _ := by rw [halfN_ESq, mul_add]

end ENorm

/-! ## 3. Propositions 4.13 and 4.14 with intrinsic norms on both sides -/

section Props

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma halfN_chain {A B X : ℝ≥0∞} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h1 : A ≤ ENNReal.ofReal C₂ * X) (h2 : X ≤ ENNReal.ofReal C₁ * B) :
    A ≤ ENNReal.ofReal (C₂ * C₁) * B := by
  refine h1.trans ((zaN_mulL h2 _).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC₂, mul_assoc]

/-- **Proposition 4.13 with intrinsic norms on both sides**, at offset `ℓ`: for every `m` there is
`C > 0`, independent of `R ≥ 2` and `ϑ`, with
`C⁻¹ |ξ|²_{F_m} ≤ |Φ̂_a ξ|²_{Ĝ^a_m} ≤ C |ξ|²_{F_m}`, `|·|_{F_m}` the intrinsic norm on the
half-cylinders and `|·|_{Ĝ^a_m}` the norm (4.7) on `Z_a` plus (4.8) on `C_a`. -/
theorem memoir_proposition_4_13_intrinsic_full_off (m : ℕ) : ∃ C, 0 < C ∧ ∀ R (hR2 : 2 ≤ R) ϑ
    (ξ : (scFHat ℓ δ h0 hmono) m),
    halfN_FSq ℓ δ h0 hmono m ξ ≤
        ENNReal.ofReal C * zaN_GHatSq ℓ δ h0 hmono R m (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m ξ) ∧
      zaN_GHatSq ℓ δ h0 hmono R m (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m ξ) ≤
        ENNReal.ofReal C * halfN_FSq ℓ δ h0 hmono m ξ := by
  obtain ⟨C₁, hC₁, h1⟩ := memoir_proposition_4_13_intrinsic_off ℓ δ h0 hmono hβ m
  obtain ⟨C₂, hC₂, h2⟩ := halfN_F_norm_equiv ℓ δ h0 hmono m
  have hC₂' : 0 ≤ C₂ := by linarith
  refine ⟨C₂ * C₁, by positivity, fun R hR2 ϑ ξ => ⟨?_, ?_⟩⟩
  · exact halfN_chain hC₂' (h2 ξ).1 (h1 R hR2 ϑ ξ).1
  · rw [mul_comm C₂]
    exact halfN_chain hC₁.le (h1 R hR2 ϑ ξ).2 (h2 ξ).2

/-- **Proposition 4.13** (Memoir p. 108, Total Hat-Gluing Estimate) **with intrinsic norms on
both sides**: for `F = H^{2,δ₀}(ℝ⁺ × S¹) ⊕ H^{2,δ₀}(ℝ⁻ × S¹)` (`ℓ = 2`) and every `m` there is
`C_m > 0`, independent of the gluing parameter, with
`C_m⁻¹ |ξ|_{F_m} ≤ |Φ̂_a ξ|_{Ĝ^a_m} ≤ C_m |ξ|_{F_m}` for `0 < |a| < 1/2` (in squares, `C = C_m²`);
`|ξ|²_{F_m} = ∑_{|α| ≤ m+2} ∫_{ℝ^± × S¹} |D^α ξ^±|² e^{2δ_m|s|}` and `|·|_{Ĝ^a_m}` uses (4.7) on
`Z_a` itself. -/
theorem memoir_proposition_4_13_intrinsic_full (m : ℕ) : ∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (ξ : (scFHat 2 δ h0 hmono) m),
    halfN_FSq 2 δ h0 hmono m ξ ≤ ENNReal.ofReal C * zaN_GHatSq 2 δ h0 hmono (glLength a) m
        (PhiHat 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m ξ) ∧
      zaN_GHatSq 2 δ h0 hmono (glLength a) m
          (PhiHat 2 δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m ξ) ≤
        ENNReal.ofReal C * halfN_FSq 2 δ h0 hmono m ξ := by
  obtain ⟨C, hC, h⟩ := memoir_proposition_4_13_intrinsic_full_off 2 δ h0 hmono hβ m
  exact ⟨C, hC, fun ha0 ha ξ => h _ _ _ ξ⟩

variable {δ h0 hmono}

/-- **Proposition 4.14 with intrinsic norms on both sides**: for every `m` there is `C > 0`,
independent of `R ≥ 2` and `ϑ`, with `C⁻¹ |x|²_{E_m} ≤ |Φ_a x|²_{G^a_m} ≤ C |x|²_{E_m}`. -/
theorem memoir_proposition_4_14_intrinsic_full_off (m : ℕ) : ∃ C, 0 < C ∧ ∀ R (hR2 : 2 ≤ R) ϑ
    (x : (scPair δ h0 hmono) m),
    halfN_ESq δ h0 hmono m x ≤
        ENNReal.ofReal C * zaN_GSq hR2 m (Phi δ h0 hmono hβ hR2 ϑ m x) ∧
      zaN_GSq hR2 m (Phi δ h0 hmono hβ hR2 ϑ m x) ≤
        ENNReal.ofReal C * halfN_ESq δ h0 hmono m x := by
  obtain ⟨C₁, hC₁, h1⟩ := memoir_proposition_4_14_intrinsic_off hβ (δ := δ) (h0 := h0)
    (hmono := hmono) m
  obtain ⟨C₂, hC₂, h2⟩ := halfN_E_norm_equiv δ h0 hmono m
  have hC₂' : 0 ≤ C₂ := by linarith
  refine ⟨C₂ * C₁, by positivity, fun R hR2 ϑ x => ⟨?_, ?_⟩⟩
  · exact halfN_chain hC₂' (h2 x).1 (h1 R hR2 ϑ x).1
  · rw [mul_comm C₂]
    exact halfN_chain hC₁.le (h1 R hR2 ϑ x).2 (h2 x).2

/-- **Proposition 4.14** (Memoir p. 108, Total Gluing Estimate) **with intrinsic norms on both
sides**: for every `m` there is `C_m > 0`, independent of the gluing parameter, with
`C_m⁻¹ |(η⁺, η⁻)|_{E_m} ≤ |Φ_a(η⁺, η⁻)|_{G^a_m} ≤ C_m |(η⁺, η⁻)|_{E_m}` for `0 < |a| < 1/2`
(in squares, `C = C_m²`), where `|(η⁺, η⁻)|²_{E_m} = |c|² + |r⁺|²_{ℝ⁺} + |r⁻|²_{ℝ⁻}`,
`η^± = c + r^±`, and `|·|_{G^a_m}` uses (4.7) on `Z_a` itself. -/
theorem memoir_proposition_4_14_intrinsic_full (m : ℕ) : ∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (x : (scPair δ h0 hmono) m),
    halfN_ESq δ h0 hmono m x ≤ ENNReal.ofReal C * zaN_GSq (two_le_glLength ha0 ha) m
        (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m x) ∧
      zaN_GSq (two_le_glLength ha0 ha) m
          (Phi δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m x) ≤
        ENNReal.ofReal C * halfN_ESq δ h0 hmono m x := by
  obtain ⟨C, hC, h⟩ := memoir_proposition_4_14_intrinsic_full_off hβ (δ := δ) (h0 := h0)
    (hmono := hmono) m
  exact ⟨C, hC, fun ha0 ha x => h _ _ _ x⟩

end Props

/-! ## 4. Witnesses for the hypotheses -/

/-- A weight sequence: `δ_m = m + 1`. -/
def halfN_δ (m : ℕ) : ℝ := (m : ℝ) + 1

lemma halfN_δ_nonneg : 0 ≤ halfN_δ 0 := by norm_num [halfN_δ]

lemma halfN_δ_mono : StrictMono halfN_δ := fun a b h => by
  unfold halfN_δ
  have : (a : ℝ) < b := by exact_mod_cast h
  linarith

/-- **Witnesses**: `δ_m = m + 1` satisfies `δ₀ ≥ 0` and is strictly increasing, `stdCutoff`
satisfies (2.1), and every `k` has a reflection constant `M` (`halfN_GBound`). -/
theorem halfN_hyps_witness : 0 ≤ halfN_δ 0 ∧ StrictMono halfN_δ ∧ IsCutoff stdCutoff ∧
    ∀ k, ∃ M, 0 ≤ M ∧ halfN_GBound k M :=
  ⟨halfN_δ_nonneg, halfN_δ_mono, isCutoff_stdCutoff, halfN_GBound_witness⟩

/-- The two propositions at the witnesses, at level `m = 0`. -/
theorem halfN_props_at_witness :
    (∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
      (ξ : (scFHat 2 halfN_δ halfN_δ_nonneg halfN_δ_mono) 0),
      halfN_FSq 2 halfN_δ halfN_δ_nonneg halfN_δ_mono 0 ξ ≤ ENNReal.ofReal C *
          zaN_GHatSq 2 halfN_δ halfN_δ_nonneg halfN_δ_mono (glLength a) 0
            (PhiHat 2 halfN_δ halfN_δ_nonneg halfN_δ_mono isCutoff_stdCutoff
              (two_le_glLength ha0 ha) (glTwist a) 0 ξ) ∧
        zaN_GHatSq 2 halfN_δ halfN_δ_nonneg halfN_δ_mono (glLength a) 0
            (PhiHat 2 halfN_δ halfN_δ_nonneg halfN_δ_mono isCutoff_stdCutoff
              (two_le_glLength ha0 ha) (glTwist a) 0 ξ) ≤
          ENNReal.ofReal C * halfN_FSq 2 halfN_δ halfN_δ_nonneg halfN_δ_mono 0 ξ) ∧
    (∃ C, 0 < C ∧ ∀ {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
      (x : (scPair halfN_δ halfN_δ_nonneg halfN_δ_mono) 0),
      halfN_ESq halfN_δ halfN_δ_nonneg halfN_δ_mono 0 x ≤ ENNReal.ofReal C *
          zaN_GSq (two_le_glLength ha0 ha) 0
            (Phi halfN_δ halfN_δ_nonneg halfN_δ_mono isCutoff_stdCutoff
              (two_le_glLength ha0 ha) (glTwist a) 0 x) ∧
        zaN_GSq (two_le_glLength ha0 ha) 0
            (Phi halfN_δ halfN_δ_nonneg halfN_δ_mono isCutoff_stdCutoff
              (two_le_glLength ha0 ha) (glTwist a) 0 x) ≤
          ENNReal.ofReal C * halfN_ESq halfN_δ halfN_δ_nonneg halfN_δ_mono 0 x) :=
  ⟨memoir_proposition_4_13_intrinsic_full halfN_δ halfN_δ_nonneg halfN_δ_mono
      isCutoff_stdCutoff 0,
    memoir_proposition_4_14_intrinsic_full isCutoff_stdCutoff 0⟩

end GWMemoir.Neck
