import GWMemoir.P1CornerSigFar

/-!
# Detection of `σ₁, σ₂` on the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1 (p. 63),
Proposition 3.12 (p. 69) and Definition 3.9 (p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)`
(`GWMemoir.P1CornerObjMap`) and the forgetful objects of `GWMemoir.P1CornerAutF`.

Let `u = exp_{c.fold}(η)` with the input `P1csgIn u` (`GWMemoir.P1CornerSigFar`) and the reading
`P1cgRead L 1 η` in the chart `φ` at `e₂`, and let `z₀ ∈ {e₀, e₁}`, so `‖φ(z₀)‖ = 2`.  Then for
each type the map takes the value `z₀` exactly at the image of `z₀ ∈ A`:

* type `00`: on `A` by the input, on `B`, `C` since `‖φ ∘ u‖ < 1` there;
* type `10`: on the first sphere at `y` with `M_{c₁} y = z₀`, that is `y = χ⁻¹(1/c₁)` resp.
  `χ⁻¹(i/c₁)`: away from the first neck the map is `u_A ∘ M_{c₁}`, in the neck it is
  `φ⁻¹(b φ + G)` with `‖b φ + G‖ < 2`; the second sphere is `u_C`;
* type `01`: on the first sphere `u_A`; on the second `φ⁻¹(G)` with `‖G‖ < 1`;
* type `11`: away from the second neck type `10`, on `‖χ‖ ≤ 1` the formula `φ⁻¹(G)`.

## Main results

* **`p1csg_map00`**, **`p1csg_map10`**, **`p1csg_map01`**, **`p1csg_map11`**: the detection for
  the four maps `M_κ ∘ …`;
* **`p1csg_exists_rad`**: for a chart with `C.L = p1NLoc` whose stabilization points are
  `e₀, e₁ ∈ A`, one radius `r′` such that for `‖x‖ < r′` all four maps detect `σ₁, σ₂`;
* `P1csgRad C r′`; **`p1csg_sig`**: `P1caSig (p1CObj hR hβ q) (M_κ(e₀)) (M_κ(e₁))` on
  `p1coO C r`, `r ≤ r′`;
* **`p1c_autF_all`**, **`p1c_iso_paramF_all`**, `p1c_iso_eqF_all`: Proposition 3.12 for the
  forgetful objects on the whole set `p1coO C r`;
* **`p1csg_witness`**: a chart and, for every `κ`, a radius on which all of this holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The points `e₀, e₁` in the charts -/

section Pts

variable {z₀ : S2}

lemma p1csg_ne_neg (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1) : z₀ ≠ -pt 2 := by
  rcases hz₀ with rfl | rfl
  · exact pt_ne_neg 0
  · exact pt_ne_neg 1

lemma p1csg_norm_chi (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1) : ‖nodeU_chart z₀‖ = 1 := by
  rcases hz₀ with rfl | rfl
  · rw [nodeU_chart_pt0, norm_one]
  · rw [nodeU_chart_pt1, Complex.norm_I]

lemma p1csg_norm_phi (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1) : ‖φp z₀‖ = 2 := by
  rw [p1ng_norm_phi (p1csg_ne_neg hz₀), p1csg_norm_chi hz₀, mul_one]

/-- A point `φ⁻¹(w)` with `‖w‖ < 2` is neither `e₀` nor `e₁`. -/
lemma p1csg_symm_ne (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1) {w : E2} (hw : ‖w‖ < 2) : (φp).symm w ≠ z₀ :=
  fun h => by
    have := p1csg_norm_phi hz₀
    rw [← h, p1ng_phi_symm] at this
    linarith

lemma p1csg_exp_lt {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 2 := by
  have h1 := p1cg_exp_le ha0 ha
  have h2 := p1np_exp_lt_half
  rw [show -(2 * Real.pi) = -2 * Real.pi by ring] at h2
  linarith

/-- `M_{c(a)}` sends `χ⁻¹(1/c(a))` to `e₀` and no other point. -/
lemma p1csg_Sc_pt0 (a : ℂ) (y : S2) : p1cgSc a y = pt 0 ↔ y = p1cdP (nodeSa_c a) := by
  have e : p1cgSc a (p1cdP (nodeSa_c a)) = pt 0 := by
    rw [p1cdP, p1cgSc_chi, mul_one_div_cancel (nodeSa_c_ne_zero a), p1cd_pt0_eq]
  rw [← e]
  exact (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).injective.eq_iff

/-- `M_{c(a)}` sends `χ⁻¹(i/c(a))` to `e₁` and no other point. -/
lemma p1csg_Sc_pt1 (a : ℂ) (y : S2) : p1cgSc a y = pt 1 ↔ y = p1cdQ (nodeSa_c a) := by
  have e : p1cgSc a (p1cdQ (nodeSa_c a)) = pt 1 := by
    rw [p1cdQ, p1cgSc_chi, mul_div_cancel₀ _ (nodeSa_c_ne_zero a), p1cd_pt1_eq]
  rw [← e]
  exact (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).injective.eq_iff

end Pts

/-- **The glued section at one point**: `‖nodeSec_G ζ(y)‖ < 1` if `‖ζ‖ < 1` at `inl y` and on
the second sphere. -/
lemma p1csg_norm_G_lt {β : ℝ → ℝ} (hβ : IsCutoff β) {ζ : twoSpheres.S → E2} (a : ℂ) {y : S2}
    (h1 : ‖ζ (Sum.inl y)‖ < 1) (h2 : ∀ z, ‖ζ (Sum.inr z)‖ < 1) : ‖nodeSec_G β a ζ y‖ < 1 := by
  unfold nodeSec_G
  split_ifs with hy
  · rw [← hy]; exact h1
  · exact h2 _
  · obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart y)
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    set v₁ := ζ (Sum.inl y : S22)
    set v₂ := ζ (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y)) : S22)
    have h1' : ‖v₁‖ < 1 := h1
    have h2' : ‖v₂‖ < 1 := h2 _
    calc ‖b • v₁ + (1 - b) • v₂‖ ≤ ‖b • v₁‖ + ‖(1 - b) • v₂‖ := norm_add_le _ _
      _ = b * ‖v₁‖ + (1 - b) * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
          abs_of_nonneg (by linarith)]
      _ < 1 := by
        rcases hb0.lt_or_eq with hb | hb
        · nlinarith
        · rw [← hb]; linarith

/-! ## 2. The glued maps -/

section Glued

variable {L : LocalAddition E2 S2} {η : Section E2 chain3.X} (hread : P1cgRead L 1 η)
  (hin : P1csgIn (ntExp ntCentre3 L η)) {z₀ : S2} (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1)

include hread hin

/-- The section on the ghosts has norm `< 1`. -/
lemma p1csg_eta_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    ‖η (NTSph.comp chain3.k v z)‖ < 1 := by
  rw [← (hread.ghost v hv z).2]; exact hin.ghost v hv z

/-- The reading `Γ η_A` has norm `< 1` on `‖φ‖ < 1`. -/
lemma p1csg_zetaA {y : S2} (hy : y ≠ -pt 2) (h1 : ‖φp y‖ < 1) : ‖p1cgZetaA η y‖ < 1 := by
  have e := (hread.main y hy h1).2
  have h := hin.near y hy (by linarith)
  rw [e, add_sub_cancel_left] at h
  exact h

lemma p1csg_zeta2 (x : twoSpheres.S) : ‖p1cgZeta2 η x‖ < 1 := by
  rcases x with z | z
  · exact p1csg_eta_ghost hread hin (by decide) _
  · exact p1csg_eta_ghost hread hin (by decide) _

include hz₀

/-- **The ghosts miss `e₀, e₁`.** -/
lemma p1csg_ghost_ne {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1cgCmp (ntExp ntCentre3 L η) v z ≠ z₀ := fun h => by
  have h1 := hin.ghost v hv z
  rw [h, p1csg_norm_phi hz₀] at h1
  linarith

/-- **Type `00`**: `u` takes the value `z₀` exactly at `z₀ ∈ A`. -/
theorem p1csg_u00 (y : chain3.X.S) :
    ntExp ntCentre3 L η y = z₀ ↔ y = NTSph.comp chain3.k 0 z₀ := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
  by_cases hv : v = 0
  · subst hv
    rw [NTSph.comp_inj.trans (and_iff_right rfl)]
    exact hin.main z₀ hz₀ z
  · refine ⟨fun h => absurd h (p1csg_ghost_ne hread hin hz₀ hv z), fun h => ?_⟩
    exact absurd (NTSph.comp_inj.1 h).1 hv

omit hin hz₀ in
lemma p1csg_G1 {β : ℝ → ℝ} (hβ : IsCutoff β) (hin : P1csgIn (ntExp ntCentre3 L η)) (a : ℂ)
    {y : S2} (hy : y ≠ -pt 2) (h1 : ‖φp y‖ < 1) : ‖nodeSec_G β a (p1cgZeta1 η) y‖ < 1 :=
  p1csg_norm_G_lt hβ a (p1csg_zetaA hread hin hy h1)
    fun z => p1csg_eta_ghost hread hin (by decide) z

/-- **Type `10` on the first sphere**: the value `z₀` is taken exactly where `M_{c₁} y = z₀`. -/
theorem p1csg_gl10 {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2)
    (y : S2) :
    p1cgGl10 (ntExp ntCentre3 L η) β a₁ (Sum.inl y) = z₀ ↔ p1cgSc a₁ y = z₀ := by
  have hexp := p1csg_exp_lt ha0 ha
  constructor
  · intro h
    by_cases hf : p1cgSc a₁ y = -pt 2 ∨
        Real.exp (-Real.pi * glLength a₁) ≤ ‖nodeU_chart (p1cgSc a₁ y)‖
    · rw [p1cg10_far _ hβ a₁ hf] at h
      exact (hin.main z₀ hz₀ _).1 h
    · push Not at hf
      obtain ⟨hy, hlt⟩ := hf
      have hφ : ‖φp (p1cgSc a₁ y)‖ < 1 := by
        rw [p1ng_norm_phi hy]; linarith
      rw [p1cg10_neck hread β a₁ hy hφ] at h
      refine absurd h (p1csg_symm_ne hz₀ ?_)
      obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a₁) (nodeU_chart (p1cgSc a₁ y))
      have hG := p1csg_G1 hread hβ hin a₁ hy hφ
      calc _ ≤ ‖nodeSec_b β (glLength a₁) (nodeU_chart (p1cgSc a₁ y)) • φp (p1cgSc a₁ y)‖ +
            ‖nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)‖ := norm_add_le _ _
        _ ≤ ‖φp (p1cgSc a₁ y)‖ + ‖nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)‖ := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
            exact mul_le_of_le_one_left (norm_nonneg _) hb1
        _ < 2 := by linarith
  · intro h
    rw [p1cg10_far _ hβ a₁ (Or.inr (by rw [h, p1csg_norm_chi hz₀]; linarith)), h]
    exact (hin.main z₀ hz₀ z₀).2 rfl

/-- **Type `10` on the second sphere** misses `e₀, e₁`. -/
lemma p1csg_gl10_inr {β : ℝ → ℝ} (a₁ : ℂ) (z : S2) :
    p1cgGl10 (ntExp ntCentre3 L η) β a₁ (Sum.inr z) ≠ z₀ :=
  p1csg_ghost_ne hread hin hz₀ (by decide) z

/-- **Type `01` on the second sphere** misses `e₀, e₁`: it is `φ⁻¹(G)` with `‖G‖ < 1`. -/
lemma p1csg_gl01_inr {β : ℝ → ℝ} (hβ : IsCutoff β) (a₂ : ℂ) (y : S2) :
    p1cgGl01 (ntExp ntCentre3 L η) β a₂ (Sum.inr y) ≠ z₀ := by
  rw [p1cg01_neck hread β a₂ y]
  exact p1csg_symm_ne hz₀ ((p1np_norm_G_lt hβ (p1csg_zeta2 hread hin) a₂ _).trans (by norm_num))

/-- **Type `11`**: the value `z₀` is taken exactly where `M_{c₁} y = z₀`. -/
theorem p1csg_gl11 {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (y : S2) :
    p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ y = z₀ ↔ p1cgSc a₁ y = z₀ := by
  have hexp := p1csg_exp_lt ha0₂ ha₂
  constructor
  · intro h
    by_cases hf : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖
    · rw [p1cg11_eq_10 _ hβ hf] at h
      exact (p1csg_gl10 hread hin hz₀ hβ ha0₁ ha₁ y).1 h
    · push Not at hf
      obtain ⟨hy, hlt⟩ := hf
      rw [p1cg11_neck2 hread hβ ha0₁ ha₁ a₂ hy (by linarith)] at h
      exact absurd h (p1csg_symm_ne hz₀
        ((p1np_norm_G_lt hβ (p1csg_zeta2 hread hin) a₂ _).trans (by norm_num)))
  · intro h
    have hy : y ≠ -pt 2 := fun e => by
      rw [e, p1cgSc_neg] at h
      exact p1csg_ne_neg hz₀ h.symm
    have hc := nodeSa_norm_c_lt ha0₁ ha₁
    have hm : ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ = 1 := by
      rw [← norm_mul, ← p1cgSc_chi_apply a₁ hy, h, p1csg_norm_chi hz₀]
    have h4 : 4 < ‖nodeU_chart y‖ := by
      by_contra hc'
      rw [not_lt] at hc'
      nlinarith [norm_nonneg (nodeSa_c a₁), norm_nonneg (nodeU_chart y)]
    rw [p1cg11_eq_10 _ hβ (Or.inr (by linarith))]
    exact (p1csg_gl10 hread hin hz₀ hβ ha0₁ ha₁ y).2 h

end Glued

/-! ## 3. The maps of the chart -/

section Maps

variable {L : LocalAddition E2 S2} {η : Section E2 chain3.X} (hread : P1cgRead L 1 η)
  (hin : P1csgIn (ntExp ntCentre3 L η)) (κ : p1Conf3) {z₀ : S2} (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include hread hin hz₀

/-- **Type `00`**: `M_κ ∘ u` takes the value `M_κ(z₀)` exactly at `z₀ ∈ A`. -/
theorem p1csg_map00 (y : chain3.X.S) :
    p1CMap00 L κ η y = p1Mob κ z₀ ↔ y = NTSph.comp chain3.k 0 z₀ :=
  (p1Mob_injective κ).eq_iff.trans (p1csg_u00 hread hin hz₀ y)

include hβ

/-- **Type `10`**: the value `M_κ(z₀)` is taken exactly at `inl y` with `M_{c₁} y = z₀`. -/
theorem p1csg_map10 {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) (x : twoSpheres.S) :
    p1CMap10 L κ β a₁ η x = p1Mob κ z₀ ↔ ∃ y, x = Sum.inl y ∧ p1cgSc a₁ y = z₀ := by
  refine (p1Mob_injective κ).eq_iff.trans ?_
  rcases x with y | z
  · rw [p1csg_gl10 hread hin hz₀ hβ ha0 ha y]
    exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨y', e, h⟩ => Sum.inl_injective e ▸ h⟩
  · exact ⟨fun h => absurd h (p1csg_gl10_inr hread hin hz₀ a₁ z),
      fun ⟨_, e, _⟩ => absurd e Sum.inr_ne_inl⟩

/-- **Type `01`**: the value `M_κ(z₀)` is taken exactly at `inl z₀`. -/
theorem p1csg_map01 (a₂ : ℂ) (x : twoSpheres.S) :
    p1CMap01 L κ β a₂ η x = p1Mob κ z₀ ↔ x = Sum.inl z₀ := by
  refine (p1Mob_injective κ).eq_iff.trans ?_
  rcases x with z | y
  · exact (hin.main z₀ hz₀ z).trans Sum.inl_injective.eq_iff.symm
  · exact ⟨fun h => absurd h (p1csg_gl01_inr hread hin hz₀ hβ a₂ y),
      fun e => absurd e Sum.inr_ne_inl⟩

/-- **Type `11`**: the value `M_κ(z₀)` is taken exactly where `M_{c₁} y = z₀`. -/
theorem p1csg_map11 {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) (y : S2) :
    p1CMap11 L κ β a₁ a₂ η y = p1Mob κ z₀ ↔ p1cgSc a₁ y = z₀ :=
  (p1Mob_injective κ).eq_iff.trans (p1csg_gl11 hread hin hz₀ hβ ha0₁ ha₁ ha0₂ ha₂ y)

end Maps

/-! ## 4. The radius -/

/-- **Detection of `σ₁, σ₂` by the maps of the four types with one radius**: for a chart with
`C.L = p1NLoc` whose stabilization points contain `e₀, e₁ ∈ A`, there is `r′ > 0` such that for
`‖x‖ < r′`, every `M_κ`, every cut-off and all `0 < |a₁|, |a₂| < 1/2`, with
`(z₀, P) = (e₀, χ⁻¹(1/c₁))` or `(e₁, χ⁻¹(i/c₁))`: type `00` takes `M_κ(z₀)` exactly at
`z₀ ∈ A`, type `10` exactly at `inl P`, type `01` exactly at `inl z₀`, type `11` exactly at
`P`. -/
theorem p1csg_exists_rad (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc)
    (hσ : P1csgStab C) :
    ∃ r' > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r' → ∀ (κ : p1Conf3) {β : ℝ → ℝ}, IsCutoff β →
      ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → a₂ ≠ 0 → ‖a₂‖ < 1 / 2 →
      ∀ (z₀ P : S2), (z₀ = pt 0 ∧ P = p1cdP (nodeSa_c a₁) ∨
          z₀ = pt 1 ∧ P = p1cdQ (nodeSa_c a₁)) →
        (∀ y, p1CMapE00 C κ x y = p1Mob κ z₀ ↔ y = NTSph.comp chain3.k 0 z₀) ∧
        (∀ y, p1CMapE10 C κ β a₁ x y = p1Mob κ z₀ ↔ y = Sum.inl P) ∧
        (∀ y, p1CMapE01 C κ β a₂ x y = p1Mob κ z₀ ↔ y = Sum.inl z₀) ∧
        (∀ y, p1CMapE11 C κ β a₁ a₂ x y = p1Mob κ z₀ ↔ y = P) := by
  obtain ⟨r, hr, hin⟩ := p1csg_exists_in C hσ
  refine ⟨r, hr, fun x hx κ β hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ z₀ P hzP => ?_⟩
  have hread : P1cgRead C.L 1 (ntocEta C x) := by rw [hL]; exact p1cgRead_loc _
  have hz₀ : z₀ = pt 0 ∨ z₀ = pt 1 := hzP.imp (fun h => h.1) (fun h => h.1)
  have hSc : ∀ y, p1cgSc a₁ y = z₀ ↔ y = P := by
    rcases hzP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p1csg_Sc_pt0 a₁
    · exact p1csg_Sc_pt1 a₁
  have hi := hin x hx
  refine ⟨p1csg_map00 hread hi κ hz₀, fun y => ?_, p1csg_map01 hread hi κ hz₀ hβ a₂,
    fun y => (p1csg_map11 hread hi κ hz₀ hβ ha0₁ ha₁ ha0₂ ha₂ y).trans (hSc y)⟩
  refine (p1csg_map10 hread hi κ hz₀ hβ ha0₁ ha₁ y).trans ⟨fun ⟨y', e, h⟩ => ?_, fun e => ?_⟩
  · rw [e, (hSc y').1 h]
  · exact ⟨P, e, (hSc P).2 rfl⟩

/-! ## 5. The detection on the objects of the chart -/

/-- **A radius of detection**: `r′ > 0`, and for `‖x‖ < r′` the map `exp_{c.fold}(η_x)` satisfies
the input `P1csgIn`. -/
def P1csgRad (C : NTChart chain3 ntCentre3) (r' : ℝ) : Prop :=
  0 < r' ∧ ∀ x : (ntEuSc C) 0, ‖x‖ < r' → P1csgIn (ntExp ntCentre3 C.L (ntocEta C x))

/-- **A radius of detection exists** for a chart whose stabilization points contain
`e₀, e₁ ∈ A`. -/
theorem p1csg_exists_P1csgRad (C : NTChart chain3 ntCentre3) (hσ : P1csgStab C) :
    ∃ r', P1csgRad C r' := by
  obtain ⟨r, hr, h⟩ := p1csg_exists_in C hσ
  exact ⟨r, hr, h⟩

section Sig

variable {C : NTChart chain3 ntCentre3} {r' : ℝ} (hD : P1csgRad C r') {κ : p1Conf3} {r : ℝ}
  (hR : P1coRad C κ r) (hle : r ≤ r') {β : ℝ → ℝ} (hβ : IsCutoff β)

include hD hle

/-- **The objects of the corner chart detect `σ₁, σ₂`**: on `p1coO C r` with `r ≤ r′`, the map of
`p1CObj hR hβ q` takes the value `M_κ(e₀)` exactly at `σ₁` and `M_κ(e₁)` exactly at `σ₂`. -/
theorem p1csg_sig (q : p1coO C r) :
    P1caSig (p1CObj hR hβ q) (p1Mob κ (pt 0)) (p1Mob κ (pt 1)) := by
  have hi := hD.2 _ ((p1co_lt q).trans_le hle)
  have hread := (hR.adm _ (p1co_lt q)).small.read
  have h0 : (pt 0 : S2) = pt 0 ∨ (pt 0 : S2) = pt 1 := Or.inl rfl
  have h1 : (pt 1 : S2) = pt 0 ∨ (pt 1 : S2) = pt 1 := Or.inr rfl
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_of_00 hR hβ q h₁ h₂]
      exact ⟨fun y => p1csg_map00 hread hi κ h0 y, fun y => p1csg_map00 hread hi κ h1 y⟩
    · rw [p1CObj_of_01 hR hβ q h₁ h₂]
      exact ⟨fun y => p1csg_map01 hread hi κ h0 hβ _ y,
        fun y => p1csg_map01 hread hi κ h1 hβ _ y⟩
  · have hc := p1co_half₁ q
    by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_of_10 hR hβ q h₁ h₂]
      refine ⟨fun y => (p1csg_map10 hread hi κ h0 hβ h₁ hc y).trans ?_,
        fun y => (p1csg_map10 hread hi κ h1 hβ h₁ hc y).trans ?_⟩
      · change _ ↔ y = Sum.inl (p1cdP (nodeSa_c q.1.1.1))
        exact ⟨fun ⟨y', e, h⟩ => by rw [e, (p1csg_Sc_pt0 _ y').1 h],
          fun e => ⟨_, e, (p1csg_Sc_pt0 _ _).2 rfl⟩⟩
      · change _ ↔ y = Sum.inl (p1cdQ (nodeSa_c q.1.1.1))
        exact ⟨fun ⟨y', e, h⟩ => by rw [e, (p1csg_Sc_pt1 _ y').1 h],
          fun e => ⟨_, e, (p1csg_Sc_pt1 _ _).2 rfl⟩⟩
    · rw [p1CObj_of_11 hR hβ q h₁ h₂]
      refine ⟨fun y => (p1csg_map11 hread hi κ h0 hβ h₁ hc h₂ (p1co_half₂ q) y).trans ?_,
        fun y => (p1csg_map11 hread hi κ h1 hβ h₁ hc h₂ (p1co_half₂ q) y).trans ?_⟩
      · change _ ↔ y = p1cdP (nodeSa_c q.1.1.1)
        exact p1csg_Sc_pt0 _ y
      · change _ ↔ y = p1cdQ (nodeSa_c q.1.1.1)
        exact p1csg_Sc_pt1 _ y

/-- **Every automorphism of a forgetful object of the corner chart is the identity**, on the
whole set `p1coO C r`, `r ≤ r′`. -/
theorem p1c_autF_all (τ : Equiv.Perm (Fin 3)) (q : p1coO C r)
    (g : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q τ)) : g = StableMap.Iso.refl _ :=
  p1c_autF hR hβ τ (p1csg_sig hD hR hle hβ q) g

/-- **Proposition 3.12 at the corner charts for the forgetful objects, injectivity**, on the
whole set `p1coO C r`, `r ≤ r′`: isomorphic forgetful objects have equal gluing parameters and
equal five-pointed objects. -/
theorem p1c_iso_paramF_all (τ : Equiv.Perm (Fin 3)) (q q' : p1coO C r)
    (f : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) :
    q.1.1 = q'.1.1 ∧ p1CObj hR hβ q = p1CObj hR hβ q' :=
  p1c_iso_paramF hR hβ τ (p1csg_sig hD hR hle hβ q) (p1csg_sig hD hR hle hβ q') f

/-- **There is at most one isomorphism between two forgetful objects** of the corner chart, on
the whole set `p1coO C r`, `r ≤ r′`. -/
theorem p1c_iso_eqF_all (τ : Equiv.Perm (Fin 3)) (q q' : p1coO C r)
    (f g : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) : f = g :=
  p1c_iso_eqF hR hβ τ (p1csg_sig hD hR hle hβ q) (p1csg_sig hD hR hle hβ q') f g

end Sig

/-! ## 6. Witness -/

/-- **Witness**: a chart on the chain with `C.L = p1NLoc`, `C.δ = nodeWeights` and the
stabilization points `e₀, e₁ ∈ A`; for every `κ` a radius `r` (`P1coRad`) below a radius of
detection, so that on `p1coO C r` every object detects `σ₁, σ₂`, every automorphism of a
forgetful object is the identity, and isomorphic forgetful objects have equal gluing
parameters and equal objects. -/
theorem p1csg_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧ P1csgStab C ∧
      ∀ κ : p1Conf3, ∃ r, ∃ hR : P1coRad C κ r, ∀ {β : ℝ → ℝ} (hβ : IsCutoff β),
        (∀ q : p1coO C r, P1caSig (p1CObj hR hβ q) (p1Mob κ (pt 0)) (p1Mob κ (pt 1))) ∧
        (∀ (τ : Equiv.Perm (Fin 3)) (q : p1coO C r)
          (g : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q τ)), g = StableMap.Iso.refl _) ∧
        ∀ (τ : Equiv.Perm (Fin 3)) (q q' : p1coO C r),
          Nonempty ((p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) →
          q.1.1 = q'.1.1 ∧ p1CObj hR hβ q = p1CObj hR hβ q' := by
  obtain ⟨C, hL, hδ, hσ⟩ := p1csg_stab_witness
  refine ⟨C, hL, hδ, hσ, fun κ => ?_⟩
  obtain ⟨r', hD⟩ := p1csg_exists_P1csgRad C hσ
  obtain ⟨r₀, hR₀⟩ := p1co_exists_rad C hL κ
  have hR : P1coRad C κ (min r₀ r') := hR₀.mono (lt_min hR₀.pos hD.1) (min_le_left _ _)
  have hle : min r₀ r' ≤ r' := min_le_right _ _
  exact ⟨min r₀ r', hR, fun hβ => ⟨p1csg_sig hD hR hle hβ,
    fun τ q g => p1c_autF_all hD hR hle hβ τ q g,
    fun τ q q' ⟨f⟩ => p1c_iso_paramF_all hD hR hle hβ τ q q' f⟩⟩

end GWMemoir
