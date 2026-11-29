import GWMemoir.GlueKScSmoothModel
import GWMemoir.ScSmoothHatAll
import GWMemoir.ScSmoothGlue249

/-!
# Proposition 4.11: the derivatives `∂_s`, `∂_t` on the restriction spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.11 (p. 106)
and Appendix 5.5 (pp. 160–164).

The maps `D^a_s, D^a_t, C^a_s, C^a_t` of Proposition 4.11 apply `∂_s`, `∂_t` to the glued map
`⊕_a(η) ∈ H^{3+m}(Z_a)`, to the anti-glued map `⊖_a(η) ∈ H^{3+m,δ_m}_c(C_a)` and (for `a = 0`)
to the pair `η ∈ E_m` itself.  The restriction spaces of `GWMemoir.HalfCylinders` and
`GWMemoir.Scales` are quotients of `H^{ℓ+m,δ_m}(ℝ × S¹)` by the maps vanishing on `I × S¹`; this
file shows that `∂_s`, `∂_t` preserve that vanishing (for `I` an open interval or half-line) and
descends them to the quotients.

* `p411_van_d_Ioo`: if `u = 0` on `(a, b) × S¹`, then `∂_s u = ∂_t u = 0` there (localize with
  a cut-off `χ` and use `∂(χ u) = χ' u + χ ∂u`); `p411_van_d_Ioi`, `p411_van_d_Iio` for the
  half-lines.
* `p411_dRestr`: `∂_s` (`b = false`) or `∂_t` (`b = true`) from
  `H^{(ℓ+1)+m,δ_m}(I × S¹)` to `H^{ℓ+m,δ_m}(I × S¹)`, `I = ℝ⁺, ℝ⁻, (0, R)`.
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The derivatives preserve the vanishing on `I × S¹` -/

section Van

/-- The cut-off `χ(s) = ρ((s - a₁)/(a₂ - a₁)) ρ((b₁ - s)/(b₁ - b₂))`, `ρ` the smooth transition:
`χ = 1` on `[a₂, b₂]`, `χ = 0` off `(a₁, b₁)`. -/
def p411_cut (a₁ a₂ b₂ b₁ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a₁) / (a₂ - a₁)) * Real.smoothTransition ((b₁ - s) / (b₁ - b₂))

lemma p411_contDiff_cut (a₁ a₂ b₂ b₁ : ℝ) : ContDiff ℝ ∞ (p411_cut a₁ a₂ b₂ b₁) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop))

lemma p411_cut_zero_left {a₁ a₂ b₂ b₁ s : ℝ} (h : a₁ < a₂) (hs : s ≤ a₁) :
    p411_cut a₁ a₂ b₂ b₁ s = 0 := by
  rw [p411_cut, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith)), zero_mul]

lemma p411_cut_zero_right {a₁ a₂ b₂ b₁ s : ℝ} (h : b₂ < b₁) (hs : b₁ ≤ s) :
    p411_cut a₁ a₂ b₂ b₁ s = 0 := by
  rw [p411_cut, Real.smoothTransition.zero_of_nonpos (x := (b₁ - s) / (b₁ - b₂))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma p411_cut_one {a₁ a₂ b₂ b₁ s : ℝ} (h1 : a₁ < a₂) (h2 : b₂ < b₁) (hs : s ∈ Icc a₂ b₂) :
    p411_cut a₁ a₂ b₂ b₁ s = 1 := by
  rw [p411_cut, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by linarith)]; linarith [hs.2]
  · rw [le_div_iff₀ (by linarith)]; linarith [hs.1]

lemma p411_hasCompactSupport_cut {a₁ a₂ b₂ b₁ : ℝ} (h1 : a₁ < a₂) (h2 : b₂ < b₁) :
    HasCompactSupport (p411_cut a₁ a₂ b₂ b₁) :=
  HasCompactSupport.intro (isCompact_Icc (a := a₁) (b := b₁)) fun s hs => by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · exact p411_cut_zero_left h1 hs.le
    · exact p411_cut_zero_right h2 hs.le

lemma p411_mult_cut {a₁ a₂ b₂ b₁ : ℝ} (h1 : a₁ < a₂) (h2 : b₂ < b₁) (n : ℕ) :
    Mult n (p411_cut a₁ a₂ b₂ b₁) :=
  mult_of_hasCompactSupport (p411_contDiff_cut _ _ _ _) (p411_hasCompactSupport_cut h1 h2) n

lemma p411_mult_deriv_cut {a₁ a₂ b₂ b₁ : ℝ} (h1 : a₁ < a₂) (h2 : b₂ < b₁) (n : ℕ) :
    Mult n (deriv (p411_cut a₁ a₂ b₂ b₁)) :=
  mult_of_hasCompactSupport ((p411_contDiff_cut _ _ _ _).iterate_deriv 1)
    (p411_hasCompactSupport_cut h1 h2).deriv n

/-- `χ` and `χ'` vanish off `(a₁, b₁)`, hence off `(a, b)` when `a < a₁`, `b₁ < b`. -/
lemma p411_cut_off {a a₁ a₂ b₂ b₁ b s : ℝ} (ha : a < a₁) (h1 : a₁ < a₂) (h2 : b₂ < b₁)
    (hb : b₁ < b) (hs : s ∉ Ioo a b) :
    p411_cut a₁ a₂ b₂ b₁ s = 0 ∧ deriv (p411_cut a₁ a₂ b₂ b₁) s = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with hs | hs
  · have hev : p411_cut a₁ a₂ b₂ b₁ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show s < a₁ by linarith)] with y hy
      exact p411_cut_zero_left h1 (le_of_lt hy)
    exact ⟨p411_cut_zero_left h1 (by linarith), by rw [hev.deriv_eq, deriv_const]⟩
  · have hev : p411_cut a₁ a₂ b₂ b₁ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show b₁ < s by linarith)] with y hy
      exact p411_cut_zero_right h2 (le_of_lt hy)
    exact ⟨p411_cut_zero_right h2 (by linarith), by rw [hev.deriv_eq, deriv_const]⟩

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- A countable union of vanishing sets. -/
lemma p411_van_iUnion {I : Set ℝ} {S : ℕ → Set ℝ} (hS : I ⊆ ⋃ k, S k) {f : Lp ℝ 2 cyl}
    (h : ∀ k, Van (S k) f) : Van I f := by
  have h' : ∀ᵐ x ∂cyl, ∀ k, x.1 ∈ S k → f x = 0 := ae_all_iff.2 h
  filter_upwards [h'] with x hx hxI
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hS hxI)
  exact hx k hk

/-- The localized statement: `u = 0` on `(a, b)` gives `∂u = 0` on `[a₂, b₂]`. -/
lemma p411_van_d_loc {a a₁ a₂ b₂ b₁ b : ℝ} (ha : a < a₁) (h1 : a₁ < a₂) (h2 : b₂ < b₁)
    (hb : b₁ < b) {u : H (n + 1) hd} (hu : Van (Ioo a b) (valCLM (n + 1) hd u)) :
    Van (Icc a₂ b₂) (valCLM n hd (GWMemoir.dsH n hd u)) ∧
      Van (Icc a₂ b₂) (valCLM n hd (GWMemoir.dtH n hd u)) := by
  set χ := p411_cut a₁ a₂ b₂ b₁
  have hoff := fun s (hs : s ∉ Ioo a b) => p411_cut_off ha h1 h2 hb hs
  have hχu : mulHL χ (p411_mult_cut h1 h2 (n + 1)) u = 0 :=
    eq_zero_of_van_univ (van_mulHL hu _ fun s _ hs => (hoff s hs).1)
  have hχ'u : mulHL (deriv χ) (p411_mult_deriv_cut h1 h2 n) (NeckNeg.lowH n hd u) = 0 := by
    refine eq_zero_of_van_univ (van_mulHL (I := Ioo a b) ?_ _ fun s _ hs => (hoff s hs).2)
    rw [NeckNeg.val_lowH]; exact hu
  have key : ∀ w : H n hd, mulHL χ (p411_mult_cut h1 h2 n) w = 0 → Van (Icc a₂ b₂) (valCLM n hd w) := by
    intro w hw
    have := val_mulHL χ (p411_mult_cut h1 h2 n) w
    rw [hw, map_zero] at this
    filter_upwards [this, Lp.coeFn_zero ℝ 2 cyl] with x h3 h4 hx
    have h5 : χ x.1 * valCLM n hd w x = 0 := by rw [← h3, h4]; rfl
    rwa [show χ x.1 = 1 from p411_cut_one h1 h2 hx, one_mul] at h5
  refine ⟨key _ ?_, key _ ?_⟩
  · have := NeckNeg.dsH_mulHL (p411_mult_cut h1 h2 (n + 1)) (p411_mult_cut h1 h2 n)
      (p411_mult_deriv_cut h1 h2 n) u
    rw [hχu, map_zero, hχ'u, zero_add] at this
    exact this.symm
  · have := NeckNeg.dtH_mulHL (p411_mult_cut h1 h2 (n + 1)) (p411_mult_cut h1 h2 n) u
    rw [hχu, map_zero] at this
    exact this.symm

/-- **`∂_s`, `∂_t` preserve the vanishing on `(a, b) × S¹`.** -/
theorem p411_van_d_Ioo {a b : ℝ} {u : H (n + 1) hd} (hu : Van (Ioo a b) (valCLM (n + 1) hd u)) :
    Van (Ioo a b) (valCLM n hd (GWMemoir.dsH n hd u)) ∧
      Van (Ioo a b) (valCLM n hd (GWMemoir.dtH n hd u)) := by
  rcases le_or_gt b a with hab | hab
  · have hE : Ioo a b = ∅ := Ioo_eq_empty (not_lt.2 hab)
    refine ⟨?_, ?_⟩ <;> · rw [Van, hE]; exact ae_of_all _ fun _ h => absurd h (notMem_empty _)
  set e : ℕ → ℝ := fun k => (b - a) / (k + 5)
  have he : ∀ k, 0 < e k := fun k => div_pos (by linarith) (by positivity)
  have he4 : ∀ k, 4 * e k < b - a := fun k => by
    have : (4 : ℝ) < k + 5 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    simp only [e]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hl := fun k => p411_van_d_loc (a₁ := a + e k) (a₂ := a + 2 * e k) (b₂ := b - 2 * e k)
    (b₁ := b - e k) (by linarith [he k]) (by linarith [he k]) (by linarith [he k])
    (by linarith [he k]) hu
  have hS : Ioo a b ⊆ ⋃ k, Icc (a + 2 * e k) (b - 2 * e k) := by
    intro s hs
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (b - a) / min (s - a) (b - s))
    have hm : 0 < min (s - a) (b - s) := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hk' : 2 * e k < min (s - a) (b - s) := by
      simp only [e]
      have h5 : (0 : ℝ) < k + 5 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ h5]
      rw [div_lt_iff₀ hm] at hk
      nlinarith
    exact mem_iUnion.2 ⟨k, ⟨by linarith [min_le_left (s - a) (b - s)],
      by linarith [min_le_right (s - a) (b - s)]⟩⟩
  exact ⟨p411_van_iUnion hS fun k => (hl k).1, p411_van_iUnion hS fun k => (hl k).2⟩

/-- The same on `ℝ⁺ × S¹`. -/
theorem p411_van_d_Ioi {u : H (n + 1) hd} (hu : Van (Ioi 0) (valCLM (n + 1) hd u)) :
    Van (Ioi 0) (valCLM n hd (GWMemoir.dsH n hd u)) ∧
      Van (Ioi 0) (valCLM n hd (GWMemoir.dtH n hd u)) := by
  have hl := fun k : ℕ => p411_van_d_Ioo (a := 0) (b := k + 1)
    (hu.mono fun x hx h => hx h.1)
  have hS : Ioi (0 : ℝ) ⊆ ⋃ k : ℕ, Ioo 0 ((k : ℝ) + 1) := fun s hs => by
    obtain ⟨k, hk⟩ := exists_nat_gt s
    exact mem_iUnion.2 ⟨k, hs, by linarith⟩
  exact ⟨p411_van_iUnion hS fun k => (hl k).1, p411_van_iUnion hS fun k => (hl k).2⟩

/-- The same on `ℝ⁻ × S¹`. -/
theorem p411_van_d_Iio {u : H (n + 1) hd} (hu : Van (Iio 0) (valCLM (n + 1) hd u)) :
    Van (Iio 0) (valCLM n hd (GWMemoir.dsH n hd u)) ∧
      Van (Iio 0) (valCLM n hd (GWMemoir.dtH n hd u)) := by
  have hl := fun k : ℕ => p411_van_d_Ioo (a := -((k : ℝ) + 1)) (b := 0)
    (hu.mono fun x hx h => hx h.2)
  have hS : Iio (0 : ℝ) ⊆ ⋃ k : ℕ, Ioo (-((k : ℝ) + 1)) 0 := fun s hs => by
    obtain ⟨k, hk⟩ := exists_nat_gt (-s)
    exact mem_iUnion.2 ⟨k, by linarith, hs⟩
  exact ⟨p411_van_iUnion hS fun k => (hl k).1, p411_van_iUnion hS fun k => (hl k).2⟩

/-- `∂_s` and `∂_t` preserve the vanishing on `I × S¹`. -/
def P411DVan (I : Set ℝ) : Prop :=
  ∀ (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (u : H (n + 1) hd), Van I (valCLM (n + 1) hd u) →
    Van I (valCLM n hd (GWMemoir.dsH n hd u)) ∧ Van I (valCLM n hd (GWMemoir.dtH n hd u))

lemma p411_dVan_Ioi : P411DVan (Ioi 0) := fun _ _ _ _ hu => p411_van_d_Ioi hu
lemma p411_dVan_Iio : P411DVan (Iio 0) := fun _ _ _ _ hu => p411_van_d_Iio hu
lemma p411_dVan_Ioo (a b : ℝ) : P411DVan (Ioo a b) := fun _ _ _ _ hu => p411_van_d_Ioo hu

end Van

/-! ## 2. The derivatives on the restriction spaces -/

section Restr

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `∂_s` (`b = false`) or `∂_t` (`b = true`) as an sc-operator
`H^{(ℓ+1)+m,δ_m}(ℝ × S¹) → H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def p411_dZ (ℓ : ℕ) : Bool → ScOperator (Zs δ h0 hmono (ℓ + 1)) (Zs δ h0 hmono ℓ)
  | false => dsZ δ h0 hmono ℓ
  | true => dtZ δ h0 hmono ℓ

variable {δ h0 hmono}

lemma p411_val_dZ (ℓ : ℕ) (b : Bool) (m : ℕ) (u : H (ℓ + 1 + m) (hdm m)) :
    valCLM (ℓ + m) (hdm m) (p411_dZ δ h0 hmono ℓ b m u) =
      valCLM (ℓ + m) (hdm m) ((cond b (GWMemoir.dtH (ℓ + m) (hdm m)) (GWMemoir.dsH (ℓ + m) (hdm m)))
        (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl u)) := by
  cases b <;> rfl

lemma p411_van_dZ {I : Set ℝ} (hI : P411DVan I) (ℓ : ℕ) (b : Bool) (m : ℕ)
    {u : H (ℓ + 1 + m) (hdm m)} (hu : Van I (valCLM (ℓ + 1 + m) (hdm m) u)) :
    Van I (valCLM (ℓ + m) (hdm m) (p411_dZ δ h0 hmono ℓ b m u)) := by
  rw [p411_val_dZ]
  have h := hI (ℓ + m) _ (hdm m) (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl u) hu
  cases b
  · exact h.1
  · exact h.2

variable (δ h0 hmono)

/-- **`∂_s`, `∂_t` on the restriction spaces**: level `m`,
`H^{(ℓ+1)+m,δ_m}(I × S¹) → H^{ℓ+m,δ_m}(I × S¹)`, `[u] ↦ [∂u]`. -/
def p411_dRestrL (ℓ : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (hD : P411DVan I) (b : Bool) (m : ℕ) :
    (scRestrOff (ℓ + 1) δ h0 hmono I hI) m →L[ℝ] (scRestrOff ℓ δ h0 hmono I hI) m :=
  ((scCylOff (ℓ + 1) δ h0 hmono).levelSub (vanishHOff (ℓ + 1) δ h0 hmono I hI) m).liftQL
    (((scCylOff ℓ δ h0 hmono).levelSub (vanishHOff ℓ δ h0 hmono I hI) m).mkQL.comp
      (p411_dZ δ h0 hmono ℓ b m)) fun _ hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memLo.2 (p411_van_dZ hD ℓ b m (memLo.1 hu)))

lemma p411_dRestrL_mk (ℓ : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (hD : P411DVan I) (b : Bool)
    (m : ℕ) (u : H (ℓ + 1 + m) (hdm m)) :
    p411_dRestrL δ h0 hmono ℓ I hI hD b m (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (p411_dZ δ h0 hmono ℓ b m u) := rfl

/-- The same as an sc-operator. -/
def p411_dRestr (ℓ : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (hD : P411DVan I) (b : Bool) :
    ScOperator (scRestrOff (ℓ + 1) δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono I hI) where
  lvl := p411_dRestrL δ h0 hmono ℓ I hI hD b
  incl_comm m x := by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk ((Zs δ h0 hmono ℓ).incl m (p411_dZ δ h0 hmono ℓ b (m + 1) u)) =
      Submodule.Quotient.mk (p411_dZ δ h0 hmono ℓ b m ((Zs δ h0 hmono (ℓ + 1)).incl m u))
    rw [(p411_dZ δ h0 hmono ℓ b).incl_comm]

/-- `∂` on `H^{(ℓ+1)+m,δ_m}(ℝ⁺ × S¹)`. -/
abbrev p411_dPos (ℓ : ℕ) (b : Bool) :=
  p411_dRestr δ h0 hmono ℓ (Ioi 0) measurableSet_Ioi p411_dVan_Ioi b

/-- `∂` on `H^{(ℓ+1)+m,δ_m}(ℝ⁻ × S¹)`. -/
abbrev p411_dNeg (ℓ : ℕ) (b : Bool) :=
  p411_dRestr δ h0 hmono ℓ (Iio 0) measurableSet_Iio p411_dVan_Iio b

/-- `∂` on `H^{(ℓ+1)+m}(Z_a)`, `Z_a = [0, R] × S¹`. -/
abbrev p411_dFin (ℓ : ℕ) (R : ℝ) (b : Bool) :=
  p411_dRestr δ h0 hmono ℓ (Ioo 0 R) measurableSet_Ioo (p411_dVan_Ioo 0 R) b

/-- **`∂_s`, `∂_t : E → F`** (Memoir p. 105): `(c, η⁺ - c, η⁻ - c) ↦ (∂η⁺, ∂η⁻)` from
`E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` to
`F_m = H^{2+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{2+m,δ_m}(ℝ⁻ × S¹)`; the constant has derivative `0`. -/
def p411_dE (b : Bool) : ScOperator (scPair δ h0 hmono) (scFHat 2 δ h0 hmono) where
  lvl m := ((p411_dPos δ h0 hmono 2 b m).comp (prP δ h0 hmono m)).prod
    ((p411_dNeg δ h0 hmono 2 b m).comp (prN δ h0 hmono m))
  incl_comm m x := Prod.ext ((p411_dPos δ h0 hmono 2 b).incl_comm m x.2.1)
    ((p411_dNeg δ h0 hmono 2 b).incl_comm m x.2.2)

lemma p411_dE_apply (b : Bool) (m : ℕ) (c : ℝ) (p : (scHalfPos δ h0 hmono) m)
    (q : (scHalfNeg δ h0 hmono) m) :
    p411_dE δ h0 hmono b m (c, p, q) =
      (p411_dPos δ h0 hmono 2 b m p, p411_dNeg δ h0 hmono 2 b m q) := rfl

end Restr

end GWMemoir.Neck
