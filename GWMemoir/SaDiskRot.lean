import GWMemoir.Lem314Sec

/-!
# Scaled and rotated small disk structures at the node of `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (small disk
structures, p. 13), §3.2 (two good uniformizing families, Theorem 3.13, Lemmas 3.14 and 3.17,
pp. 70–74).

Two good uniformizing families centred at the nodal constant map may use different small disk
structures at the nodal pair.  Besides the shrunken discs of `GWMemoir.Lem314Disks`, the polar
coordinates may be rotated at each nodal point: for a small disk structure `D` and angles
`θ_x, θ_y`, `σ'_x(s, t) = σ_x(s, t + θ_x)`, `σ'_y(s', t') = σ_y(s', t' + θ_y)` is again one
(`nodeU_Disks.rotate`), with the same discs.  In the holomorphic coordinates of `D` this is the
change `z ↦ e^{-2πiθ_x} z` at `x` and `w ↦ e^{2πiθ_y} w` at `y`.  Composing with the shrinking
by `h ≥ 0` (`nodeU_Disks.shrinkRot`) gives the complex-linear changes of the holomorphic
coordinates at the two nodal points whose moduli agree and are at most `1`, so that the shrunken
discs lie in those of `D`.  The nodal points are fixed.

## Main results

* `nodeU_Disks.rotate`, `rotate_Dx`, `rotate_Dy`: the rotated structure has the same discs;
  `rotate_ne`: for `θ_x ∉ ℤ` its polar coordinates at `x` differ from those of `D`.
* `lemRot_equiv`: `S_a ≃ S'_{a'}` for the rotated structure (identity on the core,
  `[s, t] ↦ [s, t - θ_x]` on the neck); `lemSR_equiv` for `D.shrinkRot h θ_x θ_y`.
* `lemRot_c`, `lemRot_twist`: `a' = e^{-2πiΔ} a` has the same modulus and the twist
  `ϑ(a') ≡ ϑ(a) + Δ` modulo `1`.
* `lemSR_κ h Δ a = e^{-2πiΔ} α_h(a)`, `Δ = θ_y - θ_x`: the change of the gluing parameter.
* **`memoir_lemma_3_14_node_shrinkRot`**: Lemma 3.14 for the pair `D`, `D.shrinkRot h θ_x θ_y`.
* **`memoir_lemma_3_17_node_shrinkRot`**: Lemma 3.17 (existence and uniqueness of `η'`) for it;
  `memoir_lemma_3_17_node_shrinkRot_zero` over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The rotations of the half-cylinders -/

/-- `(s, t) ↦ (s, t + θ)` on `ℝ⁺ × S¹`. -/
def lemRot_P (θ : ℝ) (p : HalfP) : HalfP := (p.1, p.2 + (θ : S1))

/-- `(s', t') ↦ (s', t' + θ)` on `ℝ⁻ × S¹`. -/
def lemRot_N (θ : ℝ) (p : HalfN) : HalfN := (p.1, p.2 + (θ : S1))

lemma lemRot_P_neg (θ : ℝ) (p : HalfP) : lemRot_P θ (lemRot_P (-θ) p) = p := by
  refine Prod.ext rfl ?_
  change p.2 + ((-θ : ℝ) : S1) + (θ : S1) = p.2
  rw [AddCircle.coe_neg]; abel

lemma lemRot_N_neg (θ : ℝ) (p : HalfN) : lemRot_N θ (lemRot_N (-θ) p) = p := by
  refine Prod.ext rfl ?_
  change p.2 + ((-θ : ℝ) : S1) + (θ : S1) = p.2
  rw [AddCircle.coe_neg]; abel

lemma lemRot_P_injective (θ : ℝ) : Injective (lemRot_P θ) := fun p p' e => by
  rw [← lemRot_P_neg (-θ) p, ← lemRot_P_neg (-θ) p', neg_neg, e]

lemma lemRot_N_injective (θ : ℝ) : Injective (lemRot_N θ) := fun p p' e => by
  rw [← lemRot_N_neg (-θ) p, ← lemRot_N_neg (-θ) p', neg_neg, e]

lemma lemRot_continuous_P (θ : ℝ) : Continuous (lemRot_P θ) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

lemma lemRot_continuous_N (θ : ℝ) : Continuous (lemRot_N θ) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

/-! ## 2. The rotated small disk structure -/

namespace nodeU_Disks

variable (D : nodeU_Disks)

/-- **The rotated small disk structure** `σ'_x(s, t) = σ_x(s, t + θ_x)`,
`σ'_y(s', t') = σ_y(s', t' + θ_y)`. -/
def rotate (θx θy : ℝ) : nodeU_Disks where
  σx := D.σx ∘ lemRot_P θx
  σy := D.σy ∘ lemRot_N θy
  injx := D.injx.comp (lemRot_P_injective θx)
  injy := D.injy.comp (lemRot_N_injective θy)
  disj _ _ := D.disj _ _
  x_notx _ := D.x_notx _
  y_notx _ := D.y_notx _
  x_noty _ := D.x_noty _
  y_noty _ := D.y_noty _
  contx := D.contx.comp (lemRot_continuous_P θx)
  conty := D.conty.comp (lemRot_continuous_N θy)
  limx U hU := by
    obtain ⟨S, hS⟩ := D.limx U hU
    exact ⟨S, fun p hp => hS _ hp⟩
  limy U hU := by
    obtain ⟨S, hS⟩ := D.limy U hU
    exact ⟨S, fun p hp => hS _ hp⟩
  marked i := by
    obtain ⟨h1, h2⟩ := D.marked i
    refine ⟨fun hm => h1 ?_, fun hm => h2 ?_⟩
    · rcases hm with hm | ⟨p, hp⟩
      · exact Or.inl hm
      · exact Or.inr ⟨_, hp⟩
    · rcases hm with hm | ⟨p, hp⟩
      · exact Or.inl hm
      · exact Or.inr ⟨_, hp⟩

lemma rotate_σx (θx θy : ℝ) (p : HalfP) : (D.rotate θx θy).σx p = D.σx (lemRot_P θx p) := rfl

lemma rotate_σy (θx θy : ℝ) (p : HalfN) : (D.rotate θx θy).σy p = D.σy (lemRot_N θy p) := rfl

variable {h : ℝ} (hh : 0 ≤ h)

/-- **The shrunken and rotated small disk structure**
`σ''_x(s, t) = σ_x(s + h, t + θ_x)`, `σ''_y(s', t') = σ_y(s' - h, t' + θ_y)`. -/
abbrev shrinkRot (θx θy : ℝ) : nodeU_Disks := (D.shrink hh).rotate θx θy

lemma shrinkRot_σx (θx θy : ℝ) (p : HalfP) :
    (D.shrinkRot hh θx θy).σx p = D.σx (lem314_shP hh (lemRot_P θx p)) := rfl

lemma shrinkRot_σy (θx θy : ℝ) (p : HalfN) :
    (D.shrinkRot hh θx θy).σy p = D.σy (lem314_shN hh (lemRot_N θy p)) := rfl

end nodeU_Disks

variable (D : nodeU_Disks) (θx θy : ℝ)

/-- The rotated structure has the same disc at `x`. -/
lemma rotate_Dx : (D.rotate θx θy).Dx = D.Dx := by
  ext z
  constructor
  · rintro (hz | ⟨p, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, rfl⟩
  · rintro (hz | ⟨p, rfl⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨lemRot_P (-θx) p, ?_⟩
      change D.σx (lemRot_P θx (lemRot_P (-θx) p)) = _
      rw [lemRot_P_neg]

/-- The rotated structure has the same disc at `y`. -/
lemma rotate_Dy : (D.rotate θx θy).Dy = D.Dy := by
  ext z
  constructor
  · rintro (hz | ⟨p, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, rfl⟩
  · rintro (hz | ⟨p, rfl⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨lemRot_N (-θy) p, ?_⟩
      change D.σy (lemRot_N θy (lemRot_N (-θy) p)) = _
      rw [lemRot_N_neg]

lemma rotate_core_iff (z : twoSpheres.S) :
    (z ∉ (D.rotate θx θy).Dx ∧ z ∉ (D.rotate θx θy).Dy) ↔ (z ∉ D.Dx ∧ z ∉ D.Dy) := by
  rw [rotate_Dx, rotate_Dy]

/-- **The polar coordinates differ** when `θ_x ∉ ℤ`: `σ'_x(0, 0) = σ_x(0, θ_x) ≠ σ_x(0, 0)`. -/
theorem rotate_ne (hθ : (θx : S1) ≠ 0) : (D.rotate θx θy).σx ≠ D.σx := by
  intro e
  have e1 := congrFun e (⟨0, mem_Ici.2 le_rfl⟩, 0)
  rw [nodeU_Disks.rotate_σx] at e1
  have e2 := congrArg Prod.snd (D.injx e1)
  change (0 : S1) + (θx : S1) = 0 at e2
  rw [zero_add] at e2
  exact hθ e2

/-- **Sections for `D` are sections for the rotated structure.** -/
theorem rotate_sec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) : η ∈ nodeU_Sec (D.rotate θx θy) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hη
  refine ⟨h1.comp (lemRot_continuous_P θx), h2.comp (lemRot_continuous_N θy), ?_, ?_, h5⟩
  · intro ε hε
    obtain ⟨S, hS⟩ := h3 ε hε
    exact ⟨S, fun x hx => hS (x.1, x.2 + (θx : S1)) hx⟩
  · intro ε hε
    obtain ⟨S, hS⟩ := h4 ε hε
    exact ⟨S, fun x hx => hS (x.1, x.2 + (θy : S1)) hx⟩

/-! ## 3. The bijection of the glued surfaces -/

section Maps

variable {R R' : ℝ} (hR : R' = R)

include hR in
/-- **`φ_a : S_a → S'_{a'}`** for the rotated structure: the identity on the core, and
`[s, t] ↦ [s, t - θ_x]` on the neck. -/
def lemRot_φ : nodeU_Sa D R → nodeU_Sa (D.rotate θx θy) R'
  | Sum.inl c => Sum.inl ⟨c.1, (rotate_core_iff D θx θy c.1).2 c.2⟩
  | Sum.inr y => Sum.inr (⟨y.1.1, hR ▸ y.1.2⟩, y.2 - (θx : S1))

include hR in
/-- **`θ = φ_a⁻¹`**: `[s', t'] ↦ [s', t' + θ_x]` on the neck. -/
def lemRot_θ : nodeU_Sa (D.rotate θx θy) R' → nodeU_Sa D R
  | Sum.inl c => Sum.inl ⟨c.1, (rotate_core_iff D θx θy c.1).1 c.2⟩
  | Sum.inr y => Sum.inr (⟨y.1.1, hR ▸ y.1.2⟩, y.2 + (θx : S1))

/-- **The bijection `S_a ≃ S'_{a'}`** for the rotated structure. -/
def lemRot_equiv : nodeU_Sa D R ≃ nodeU_Sa (D.rotate θx θy) R' where
  toFun := lemRot_φ D θx θy hR
  invFun := lemRot_θ D θx θy hR
  left_inv z := by
    rcases z with c | y
    · rfl
    · refine congrArg Sum.inr (Prod.ext rfl ?_)
      change y.2 - (θx : S1) + (θx : S1) = y.2
      abel
  right_inv z := by
    rcases z with c | y
    · rfl
    · refine congrArg Sum.inr (Prod.ext rfl ?_)
      change y.2 + (θx : S1) - (θx : S1) = y.2
      abel

lemma lemRot_marked (i : Fin 4) :
    lemRot_equiv D θx θy hR (nodeU_markedSa D R i) = nodeU_markedSa (D.rotate θx θy) R' i :=
  rfl

end Maps

/-! ## 4. The change of the gluing parameter -/

/-- `c(Δ) = e^{-2πiΔ}`. -/
def lemRot_c (Δ : ℝ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (Δ : ℂ))

lemma norm_lemRot_c (Δ : ℝ) : ‖lemRot_c Δ‖ = 1 := by
  rw [lemRot_c, show -2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ) = ((-2 * Real.pi * Δ : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma lemRot_c_mul_neg (Δ : ℝ) : lemRot_c Δ * lemRot_c (-Δ) = 1 := by
  rw [lemRot_c, lemRot_c, ← Complex.exp_add]
  push_cast
  rw [show -2 * (Real.pi : ℂ) * Complex.I * Δ + -2 * Real.pi * Complex.I * -Δ = 0 by ring,
    Complex.exp_zero]

lemma lemRot_c_neg_mul (Δ : ℝ) (a : ℂ) : lemRot_c (-Δ) * (lemRot_c Δ * a) = a := by
  rw [← mul_assoc, mul_comm (lemRot_c (-Δ)), lemRot_c_mul_neg, one_mul]

lemma lemRot_c_mul_neg' (Δ : ℝ) (a : ℂ) : lemRot_c Δ * (lemRot_c (-Δ) * a) = a := by
  rw [← mul_assoc, lemRot_c_mul_neg, one_mul]

lemma norm_lemRot_c_mul (Δ : ℝ) (a : ℂ) : ‖lemRot_c Δ * a‖ = ‖a‖ := by
  rw [norm_mul, norm_lemRot_c, one_mul]

lemma lemRot_c_mul_ne (Δ : ℝ) {a : ℂ} (ha : a ≠ 0) : lemRot_c Δ * a ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) ha

lemma glLength_lemRot_c (Δ : ℝ) (a : ℂ) : glLength (lemRot_c Δ * a) = glLength a := by
  simp only [glLength, norm_lemRot_c_mul]

/-- **The twist of `e^{-2πiΔ} a`** is `ϑ(a) + Δ` modulo `1`. -/
theorem lemRot_twist (Δ : ℝ) {a : ℂ} (ha : a ≠ 0) :
    ∃ k : ℤ, glTwist (lemRot_c Δ * a) = glTwist a + Δ + k := by
  have h1 := glTwist_spec (lemRot_c Δ * a)
  have h2 := glTwist_spec a
  rw [norm_lemRot_c_mul] at h1
  have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have e : Complex.exp (-2 * Real.pi * Complex.I * (glTwist (lemRot_c Δ * a) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((glTwist a + Δ : ℝ) : ℂ)) := by
    apply mul_left_cancel₀ hna
    rw [← h1]
    calc lemRot_c Δ * a
        = lemRot_c Δ * ((‖a‖ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          (glTwist a : ℂ))) := by rw [← h2]
      _ = (‖a‖ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((glTwist a + Δ : ℝ) : ℂ)) := by
          rw [lemRot_c, show -2 * (Real.pi : ℂ) * Complex.I * ((glTwist a + Δ : ℝ) : ℂ) =
            -2 * Real.pi * Complex.I * (Δ : ℂ) + -2 * Real.pi * Complex.I * (glTwist a : ℂ) by
              push_cast; ring, Complex.exp_add]
          ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hc : (-2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e2 : ((glTwist (lemRot_c Δ * a) : ℝ) : ℂ) = ((glTwist a + Δ - n : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hc
    rw [hn]; push_cast; ring
  exact ⟨-n, by have := Complex.ofReal_injective e2; push_cast; linarith⟩

variable {h : ℝ} (hh : 0 ≤ h)

/-- **The change of the gluing parameter** `a ↦ κ(a) = e^{-2πiΔ} α_h(a)`, `Δ = θ_y - θ_x`. -/
def lemSR_κ (h Δ : ℝ) (a : ℂ) : ℂ := lemRot_c Δ * h257_α h a

/-- Its inverse `a'' ↦ A_h(e^{2πiΔ} a'')`. -/
def lemSR_inv (h Δ : ℝ) (a : ℂ) : ℂ := h257_A h (lemRot_c (-Δ) * a)

lemma lemSR_κ_zero (Δ : ℝ) : lemSR_κ h Δ 0 = 0 := by
  simp [lemSR_κ, h257_α_zero]

lemma lemSR_inv_zero (Δ : ℝ) : lemSR_inv h Δ 0 = 0 := by
  simp [lemSR_inv, h257_A_zero]

lemma norm_lemSR_κ (Δ : ℝ) (a : ℂ) : ‖lemSR_κ h Δ a‖ = ‖h257_α h a‖ :=
  norm_lemRot_c_mul Δ _

include hh in
lemma lemSR_contDiffOn_κ (Δ : ℝ) :
    ContDiffOn ℝ ∞ (lemSR_κ h Δ) {a : ℂ | ‖a‖ < h257_ρ h} :=
  contDiffOn_const.mul (h257_contDiffOn_α hh)

include hh in
lemma lemSR_contDiff_inv (Δ : ℝ) : ContDiff ℝ ∞ (lemSR_inv h Δ) :=
  (h257_contDiff_A hh).comp (contDiff_const.mul contDiff_id)

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h)

include hh ha0 hρ in
lemma lemSR_κ_ne (Δ : ℝ) : lemSR_κ h Δ a ≠ 0 :=
  lemRot_c_mul_ne Δ (h257_α_ne (h257_ok_of_le hh hρ.le) ha0)

include hh ha0 hρ in
lemma lemSR_len (Δ : ℝ) : glLength a = glLength (lemSR_κ h Δ a) + 2 * h := by
  rw [lemSR_κ, glLength_lemRot_c]; exact lem314_len hh ha0 hρ

include hh ha0 hρ in
lemma lemSR_len_eq (Δ : ℝ) : glLength (lemSR_κ h Δ a) = glLength (h257_α h a) :=
  glLength_lemRot_c Δ _

include hh ha0 hρ in
/-- The twist of `κ(a)` is `ϑ(a) + Δ` modulo `1`. -/
lemma lemSR_twist (Δ : ℝ) : ∃ k : ℤ, glTwist (lemSR_κ h Δ a) = glTwist a + Δ + k := by
  obtain ⟨k, hk⟩ := lemRot_twist Δ (h257_α_ne (h257_ok_of_le hh hρ.le) ha0)
  exact ⟨k, by rw [lemSR_κ, hk, h257_twist_α (h257_ok_of_le hh hρ.le)]⟩

include hh ha0 hρ in
lemma lemSR_norm_κ (Δ : ℝ) : ‖lemSR_κ h Δ a‖ < 1 / 2 := by
  rw [norm_lemSR_κ]; exact lem314_norm_α hh hρ

include hh ha0 hρ in
lemma lemSR_len_nonneg (Δ : ℝ) : 0 ≤ glLength (lemSR_κ h Δ a) := by
  rw [lemSR_len_eq hh ha0 hρ]; exact lem314_len_nonneg hh ha0 hρ

include hh ha0 hρ in
/-- **The change of parameter moves `a`** when `h > 0` (the gluing length drops by `2h`) or
`Δ ∉ ℤ` (the twist moves by `Δ` modulo `1`). -/
theorem lemSR_κ_ne_self (Δ : ℝ) (hne : 0 < h ∨ ∀ k : ℤ, Δ ≠ k) : lemSR_κ h Δ a ≠ a := by
  intro e
  rcases hne with hh0 | hΔ
  · have hl := lemSR_len hh ha0 hρ Δ
    rw [e] at hl
    linarith
  · obtain ⟨k, hk⟩ := lemSR_twist hh ha0 hρ Δ
    rw [e] at hk
    exact hΔ (-k) (by push_cast; linarith)

include hh ha0 hρ in
/-- **The change of parameter is not a shrink** when `Δ ∉ ℤ`: it is not `α_{h'}` for any
`h' ≥ 0` (the shrinks keep the twist). -/
theorem lemSR_κ_ne_shrink (Δ : ℝ) (hΔ : ∀ k : ℤ, Δ ≠ k) {h' : ℝ} (hh' : 0 ≤ h')
    (hρ' : ‖a‖ < h257_ρ h') : lemSR_κ h Δ a ≠ h257_α h' a := by
  intro e
  obtain ⟨k, hk⟩ := lemSR_twist hh ha0 hρ Δ
  rw [e, h257_twist_α (h257_ok_of_le hh' hρ'.le)] at hk
  exact hΔ (-k) (by push_cast; linarith)

/-- `Δ = 1/2` is not an integer (a witness for the condition `Δ ∉ ℤ`). -/
lemma lemRot_half_not_int : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := by
  intro k hk
  have h1 : (2 * k : ℝ) = 1 := by rw [← hk]; ring
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast h1
  omega

/-! ## 5. Lemma 3.14 -/

section Lemma

variable {R R' R'' : ℝ} (hR : R = R' + 2 * h) (hR' : 0 ≤ R') (hR'' : R'' = R') (ϑ : ℝ)

/-- **The bijection `S_a ≃ S''_{a''}`** for `D.shrinkRot h θ_x θ_y`. -/
def lemSR_equiv : nodeU_Sa D R ≃ nodeU_Sa (D.shrinkRot hh θx θy) R'' :=
  (lem314_equiv hh D hR hR' ϑ).trans (lemRot_equiv (D.shrink hh) θx θy hR'')

lemma lemSR_equiv_marked (i : Fin 4) :
    lemSR_equiv D θx θy hh hR hR' hR'' ϑ (nodeU_markedSa D R i) =
      nodeU_markedSa (D.shrinkRot hh θx θy) R'' i := rfl

lemma lemSR_equiv_core (c : nodeU_Core D) :
    lemSR_equiv D θx θy hh hR hR' hR'' ϑ (Sum.inl c) =
      Sum.inl ⟨c.1, (rotate_core_iff (D.shrink hh) θx θy c.1).2 (lem314_core_mono hh D c.2)⟩ :=
  rfl

/-- On `Z''_{a''}`, `φ_a⁻¹[s'', t''] = [s'' + h, t'' + θ_x]`. -/
lemma lemSR_equiv_symm_cyl (y : Zcyl R'') :
    (lemSR_equiv D θx θy hh hR hR' hR'' ϑ).symm (Sum.inr y) =
      Sum.inr (⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩, y.2 + (θx : S1)) :=
  rfl

/-- **Lemma 3.14 at the nodal constant map, for the disk structures `D` and
`D.shrinkRot h θ_x θ_y`** (HWZ, *Applications of Polyfold Theory I*, p. 70; `Σ' = Θ = ∅`, no
`v`), `Δ = θ_y - θ_x`:

1. the gluing parameter transformation `a ↦ a'' = κ(a) = e^{-2πiΔ} α_h(a)` is smooth on
   `|a| < ρ_h`, with `κ(0) = 0`;
2. for `0 < |a| < ρ_h`: `a'' ≠ 0`, `R(a'') = R(a) - 2h`, and the twist moves by `Δ` modulo `1`;
3. `φ_a : S_a ≃ S''_{a''}` is a bijection which sends `M_a` to `M''_{a''}`, is the identity
   on the core of `D`, and whose inverse on `Z''_{a''}` is `[s'', t''] ↦ [s'' + h, t'' + θ_x]`;
4. for `a ≠ 0`, `a'' ≠ a` when `h > 0` or `Δ ∉ ℤ`. -/
theorem memoir_lemma_3_14_node_shrinkRot :
    ContDiffOn ℝ ∞ (lemSR_κ h (θy - θx)) {a : ℂ | ‖a‖ < h257_ρ h} ∧
    lemSR_κ h (θy - θx) 0 = 0 ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ h →
      lemSR_κ h (θy - θx) a ≠ 0 ∧ glLength a = glLength (lemSR_κ h (θy - θx) a) + 2 * h ∧
        ∃ k : ℤ, glTwist (lemSR_κ h (θy - θx) a) = glTwist a + (θy - θx) + k) ∧
    (∀ (R R' R'' : ℝ) (hR : R = R' + 2 * h) (hR' : 0 ≤ R') (hR'' : R'' = R') (ϑ : ℝ),
      (∀ i, lemSR_equiv D θx θy hh hR hR' hR'' ϑ (nodeU_markedSa D R i) =
        nodeU_markedSa (D.shrinkRot hh θx θy) R'' i) ∧
      (∀ c : nodeU_Core D, lemSR_equiv D θx θy hh hR hR' hR'' ϑ (Sum.inl c) =
        Sum.inl ⟨c.1, (rotate_core_iff (D.shrink hh) θx θy c.1).2
          (lem314_core_mono hh D c.2)⟩) ∧
      ∀ y : Zcyl R'', (lemSR_equiv D θx θy hh hR hR' hR'' ϑ).symm (Sum.inr y) =
        Sum.inr (⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩,
          y.2 + (θx : S1))) ∧
    (∀ a : ℂ, a ≠ 0 → ‖a‖ < h257_ρ h → (0 < h ∨ ∀ k : ℤ, θy - θx ≠ k) →
      lemSR_κ h (θy - θx) a ≠ a) :=
  ⟨lemSR_contDiffOn_κ hh _, lemSR_κ_zero _, fun _ ha hρ =>
    ⟨lemSR_κ_ne hh ha hρ _, lemSR_len hh ha hρ _, lemSR_twist hh ha hρ _⟩,
    fun _ _ _ hR hR' hR'' ϑ => ⟨lemSR_equiv_marked D θx θy hh hR hR' hR'' ϑ,
      lemSR_equiv_core D θx θy hh hR hR' hR'' ϑ, lemSR_equiv_symm_cyl D θx θy hh hR hR' hR'' ϑ⟩,
    fun _ ha hρ hne => lemSR_κ_ne_self hh ha hρ _ hne⟩

end Lemma

/-! ## 6. Lemma 3.17 -/

section Main

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Type*} (ψ : Q ≃ V) (q : Q)
  {β : ℝ → ℝ}

/-- `[s'', t''] ↦ [s'' + h, t'' + θ_x]`, `Z_{R''} → Z_R`, is continuous. -/
lemma lemSR_continuous_sh {R R'' : ℝ} (hR : R = R'' + 2 * h) :
    Continuous fun y : Zcyl R'' =>
      ((⟨y.1.1 + h, by linarith [y.1.2.1], by linarith [y.1.2.2]⟩ : Icc (0 : ℝ) R),
        y.2 + (θx : S1)) :=
  (((continuous_subtype_val.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
    (continuous_snd.add continuous_const)

/-- **Lemma 3.17 at the nodal constant map** (HWZ, *Applications of Polyfold Theory I*,
p. 72), existence and uniqueness, for the good families of the disk structures `D` and
`D'' = D.shrinkRot h θ_x θ_y` and `q = (a, η)` with `0 < |a| < ρ_h`, `a'' = κ(a)`: for every
section `η` of `D` there is exactly one `η'` with `(a'', η') ∈ K''` and
`⊕''_{a''} exp_u(η') = ⊕_a exp_u(η) ∘ φ_a⁻¹`. -/
theorem memoir_lemma_3_17_node_shrinkRot (hβ : IsCutoff β) {η : twoSpheres.S → V}
    (hη : η ∈ nodeU_Sec D) :
    ∃! η' : twoSpheres.S → V, (lemSR_κ h (θy - θx) a, η') ∈ nodeU_K (D.shrinkRot hh θx θy) β ∧
      nodeU_glued ψ q (D.shrinkRot hh θx θy) β (lemSR_κ h (θy - θx) a) η' =
        nodeU_glued ψ q D β a η ∘ (lemSR_equiv D θx θy hh (lem314_len hh ha0 hρ)
          (lem314_len_nonneg hh ha0 hρ) (lemSR_len_eq hh ha0 hρ _) (glTwist a)).symm := by
  have hR := lemSR_len hh ha0 hρ (θy - θx)
  refine nodeU_core_identification ψ q (D.shrinkRot hh θx θy) hβ
    (lemSR_κ_ne hh ha0 hρ _) (lemSR_norm_κ hh ha0 hρ _) _ ?_
  have e : (fun z : Zcyl (glLength (lemSR_κ h (θy - θx) a)) =>
      ψ ((nodeU_glued ψ q D β a η ∘ (lemSR_equiv D θx θy hh (lem314_len hh ha0 hρ)
        (lem314_len_nonneg hh ha0 hρ) (lemSR_len_eq hh ha0 hρ _) (glTwist a)).symm)
          (Sum.inr z))) = fun z => ψ q + glue β (glLength a) (glTwist a) (nodeU_pair D η)
          ((⟨z.1.1 + h, by linarith [z.1.2.1], by linarith [z.1.2.2]⟩ : Icc (0 : ℝ) _),
            z.2 + (θx : S1)) := by
    funext z
    simp only [Function.comp, lemSR_equiv_symm_cyl, memoir_glued_neck_node, nodeU_psi_exp]
  rw [e]
  exact continuous_const.add ((continuous_glue hβ hη.1 hη.2.1).comp
    (lemSR_continuous_sh θx hh hR))

/-- **Lemma 3.17 over `a = 0`**: `κ(0) = 0`, `S_0 = S''_0 = twoSpheres`, `φ_0 = id`, and
`η' = η` is the only section of `D''` with `exp_u(η') = exp_u(η)`. -/
theorem memoir_lemma_3_17_node_shrinkRot_zero {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) :
    lemSR_κ h (θy - θx) 0 = 0 ∧ ∃! η' : twoSpheres.S → V,
      ((0 : ℂ), η') ∈ nodeU_K (D.shrinkRot hh θx θy) β ∧
      nodeU_glued0 ψ q η' = nodeU_glued0 ψ q η := by
  refine ⟨lemSR_κ_zero _, η, ⟨(nodeU_K_zero_iff _ η).2
    (rotate_sec (D.shrink hh) θx θy (lem314_sec_mono hh D hη)), rfl⟩, fun η' h' => ?_⟩
  obtain ⟨_, -, hu⟩ := nodeU_core_identification_zero ψ q (nodeU_glued0 ψ q η)
  exact (hu η' h'.2).trans (hu η rfl).symm

/-- **Observation 2 of the proof of Lemma 3.17**: outside the discs of `D`,
`η' = exp_u⁻¹ ∘ ⊕_a exp_u(η) ∘ φ_a⁻¹ = η`. -/
theorem lemSR_eq_core {a a'' : ℂ} {R' : ℝ} (hR : glLength a = R' + 2 * h) (hR' : 0 ≤ R')
    (hR'' : glLength a'' = R') (ϑ : ℝ) {η η' : twoSpheres.S → V}
    (he : nodeU_glued ψ q (D.shrinkRot hh θx θy) β a'' η' =
      nodeU_glued ψ q D β a η ∘ (lemSR_equiv D θx θy hh hR hR' hR'' ϑ).symm)
    (z : twoSpheres.S) (hz : z ∉ D.Dx ∧ z ∉ D.Dy) : η' z = η z := by
  have := congrFun he (Sum.inl ⟨z, (rotate_core_iff (D.shrink hh) θx θy z).2
    (lem314_core_mono hh D hz)⟩)
  simp only [Function.comp] at this
  have e : (lemSR_equiv D θx θy hh hR hR' hR'' ϑ).symm (Sum.inl ⟨z,
      (rotate_core_iff (D.shrink hh) θx θy z).2 (lem314_core_mono hh D hz)⟩) =
        Sum.inl ⟨z, hz⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e] at this
  exact nodeU_exp_injective ψ q this

end Main

end GWMemoir
