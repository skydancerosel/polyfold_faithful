import GWMemoir.SaDiskLowJHolo

/-!
# Coordinates of the glued surfaces on a chart at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12, for the
charts of `M̄₀,₃(ℙ¹, 1)` at the nodal configuration with a ghost carrying three marked points:
the algebra which shows that the conformal class of the glued surface determines the gluing
constant `c` and the ghost coordinate `κ`.

The domain is `twoSpheres`: the main sphere with the stabilization points `σ₁ = e₀`, `σ₂ = e₁`
(`χ = 1, i`), the ghost with the marked points `χ⁻¹(λ), -e₂, χ⁻¹(λκ)` (`w = χ = λ, ∞, λκ`) and the
node `e₂ ∼ e₂`.  The ghost scaled by `1/λ` carries `1, ∞, κ` and the node at `0`, so `κ` is its
`M̄₀,₄` coordinate (`p1tco_scale_ghost`).  In the glued coordinate `z = χ` of `S_a`, a ghost point
`w` sits at `z = c/w` (`p1tco_Phi_ghost`, from `nodeSa_Phi_charts`), so the five points are
`1, i, c/λ, 0, c/(λκ)`.  The Möbius map `M_{c/λ}` (`nodeSa_M`) sends the first three to
`1, ∞, 0`, and the remaining two give the coordinates

  `p1tco_coord λ c κ = (M_{c/λ}(0), M_{c/λ}(c/(λκ)))`.

## Results

* `p1tco_M_zero`: `M_c(0) = -(1 + i)c/(1 - c)` (`p1tco_m`); it is a Möbius
  map of `c`, injective on `c ≠ 1`, with inverse `w ↦ w/(w - (1 + i))` (`p1tco_mInv_m`).
* `P1TripLam λ κ`: `κ ∉ {0, 1}`, `e^{-2π} < |λ|`, `e^{-2π} < |λκ|`.  These are exactly the
  conditions for the ghost points `χ⁻¹(λ), χ⁻¹(λκ)` to be distinct from the other special points
  and to lie outside the node disc `{|χ| ≤ e^{-2π}}` removed in `S_a` (`p1tco_lam_iff`).  The
  region is open (`p1tco_isOpen_lam`, jointly in `(λ, κ)`) and nonempty for `λ = 1`
  (`p1tco_lam_one`) and for `λ = 1/κ₀`, `0 < |κ₀| < 1` (`p1tco_lam_inv`).
* **`p1Trip_coord_inj`**: for `0 < |c|, |c'| < e^{-4π}` and `κ, κ'` in the region of `λ`,
  `p1tco_coord λ c κ = p1tco_coord λ c' κ'` forces `c = c'` and `κ = κ'`.  At `λ = 1` the map is
  `(c, κ) ↦ (M_c(0), M_c(c/κ))` (`p1tco_coord_one`).  The condition `c ≠ 0` is needed: at `c = 0`
  both coordinates vanish for every `κ` (`p1tco_coord_zero`).
* `p1tco_coord_a_inj`: the same for `c = c(a)`, `0 < |a| < 1/2` (`|c(a)| < e^{-12π}`).
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The Möbius map `c ↦ M_c(0)` -/

/-- `m(c) = -(1 + i)c/(1 - c)`, the value `M_c(0)`. -/
def p1tco_m (c : ℂ) : ℂ := -(1 + Complex.I) * c / (1 - c)

/-- The inverse of `m`: `w ↦ w/(w - (1 + i))`. -/
def p1tco_mInv (w : ℂ) : ℂ := w / (w - (1 + Complex.I))

lemma p1tco_one_add_I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

lemma p1tco_ne_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) {u : ℂ} (hu : ‖u‖ = 1) : c ≠ u := by
  rintro rfl; linarith

lemma p1tco_ne_one {c : ℂ} (hc : ‖c‖ < 1) : c ≠ 1 := p1tco_ne_of_norm_lt_one hc norm_one

lemma p1tco_ne_I {c : ℂ} (hc : ‖c‖ < 1) : c ≠ Complex.I := p1tco_ne_of_norm_lt_one hc (by simp)

/-- **`M_c(0) = -(1 + i)c/(1 - c)`.** -/
lemma p1tco_M_zero {c : ℂ} (hc1 : c ≠ 1) : nodeSa_M c 0 = p1tco_m c := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  unfold nodeSa_M p1tco_m
  rw [div_eq_div_iff (mul_ne_zero h1 (by simp)) h1]
  linear_combination (-(1 : ℂ) + c) * c * Complex.I_sq

/-- `m` is injective on `c ≠ 1`. -/
lemma p1tco_m_inj {c c' : ℂ} (hc : c ≠ 1) (hc' : c' ≠ 1) (h : p1tco_m c = p1tco_m c') :
    c = c' := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h1' : (1 : ℂ) - c' ≠ 0 := sub_ne_zero.2 (Ne.symm hc')
  unfold p1tco_m at h
  rw [div_eq_div_iff h1 h1'] at h
  have h2 : (1 + Complex.I) * (c' - c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 p1tco_one_add_I_ne
  · exact (sub_eq_zero.1 h3).symm

lemma p1tco_m_sub {c : ℂ} (hc : c ≠ 1) :
    p1tco_m c - (1 + Complex.I) = -(1 + Complex.I) / (1 - c) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  unfold p1tco_m
  field_simp
  ring

/-- `m⁻¹ ∘ m = id` on `c ≠ 1`. -/
lemma p1tco_mInv_m {c : ℂ} (hc : c ≠ 1) : p1tco_mInv (p1tco_m c) = c := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 := p1tco_one_add_I_ne
  unfold p1tco_mInv
  rw [p1tco_m_sub hc]
  unfold p1tco_m
  field_simp

/-- `m ∘ m⁻¹ = id` on `w ≠ 1 + i`. -/
lemma p1tco_m_mInv {w : ℂ} (hw : w ≠ 1 + Complex.I) : p1tco_m (p1tco_mInv w) = w := by
  have h1 : w - (1 + Complex.I) ≠ 0 := sub_ne_zero.2 hw
  have h2 := p1tco_one_add_I_ne
  have e : 1 - p1tco_mInv w = -(1 + Complex.I) / (w - (1 + Complex.I)) := by
    unfold p1tco_mInv; field_simp; ring
  unfold p1tco_m
  rw [e]
  unfold p1tco_mInv
  field_simp

/-- `M_c` is injective on `ℂ \ {i}` for `c ∉ {1, i}`. -/
lemma p1tco_M_inj {c z z' : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (hz : z ≠ Complex.I)
    (hz' : z' ≠ Complex.I) (h : nodeSa_M c z = nodeSa_M c z') : z = z' := by
  rw [← nodeSa_Minv_M hc1 hcI hz, h, nodeSa_Minv_M hc1 hcI hz']

/-! ## 2. The parameter region of a chart -/

/-- **The parameter region `Λ_λ`** of the chart with ghost points `χ⁻¹(λ), -e₂, χ⁻¹(λκ)`:
`κ ∉ {0, 1}`, and both moving ghost points outside the node disc `{|χ| ≤ e^{-2π}}`. -/
def P1TripLam (l κ : ℂ) : Prop :=
  κ ≠ 0 ∧ κ ≠ 1 ∧ Real.exp (-2 * Real.pi) < ‖l‖ ∧ Real.exp (-2 * Real.pi) < ‖l * κ‖

lemma p1tco_lam_ne_zero {l κ : ℂ} (h : P1TripLam l κ) : l ≠ 0 := by
  rintro rfl; have := h.2.2.1; rw [norm_zero] at this; linarith [Real.exp_pos (-2 * Real.pi)]

/-- The condition `κ ≠ 0` follows from the norm conditions. -/
lemma p1tco_lam_kappa_ne_zero {l κ : ℂ} (h : Real.exp (-2 * Real.pi) < ‖l * κ‖) : κ ≠ 0 := by
  rintro rfl; rw [mul_zero, norm_zero] at h; linarith [Real.exp_pos (-2 * Real.pi)]

/-- A point `χ⁻¹(w)` lies outside the node disc iff `e^{-2π} < |w|`. -/
lemma p1tco_not_disc_iff (w : ℂ) :
    ¬ nodeSa_disc (nodeU_chart.symm w) ↔ Real.exp (-2 * Real.pi) < ‖w‖ := by
  unfold nodeSa_disc
  rw [nodeSa_chi_chi_symm, not_and_or, not_not, not_le]
  simp [nodeSa_chi_symm_ne]

/-- **The conditions of `Λ_λ`**: the ghost points `χ⁻¹(λ), -e₂, χ⁻¹(λκ)` and the node `e₂` are
four distinct points, and `χ⁻¹(λ), χ⁻¹(λκ)` lie outside the node disc. -/
theorem p1tco_lam_iff (l κ : ℂ) :
    P1TripLam l κ ↔
      nodeU_chart.symm (l * κ) ≠ nodeU_chart.symm l ∧
        ¬ nodeSa_disc (nodeU_chart.symm l) ∧ ¬ nodeSa_disc (nodeU_chart.symm (l * κ)) := by
  rw [p1tco_not_disc_iff, p1tco_not_disc_iff]
  constructor
  · rintro ⟨h0, h1, hl, hlk⟩
    refine ⟨fun h => h1 ?_, hl, hlk⟩
    have hl0 : l ≠ 0 := by
      rintro rfl; rw [norm_zero] at hl; linarith [Real.exp_pos (-2 * Real.pi)]
    have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this
    exact mul_left_cancel₀ hl0 (this.trans (mul_one l).symm)
  · rintro ⟨hne, hl, hlk⟩
    refine ⟨p1tco_lam_kappa_ne_zero hlk, fun h1 => hne (by rw [h1, mul_one]), hl, hlk⟩

/-- **`Λ_λ` is open**, jointly in `(λ, κ)`. -/
theorem p1tco_isOpen_lam : IsOpen {p : ℂ × ℂ | P1TripLam p.1 p.2} := by
  have hc1 : Continuous fun p : ℂ × ℂ => ‖p.1‖ := continuous_fst.norm
  have hc2 : Continuous fun p : ℂ × ℂ => ‖p.1 * p.2‖ := (continuous_fst.mul continuous_snd).norm
  refine (isOpen_ne_fun continuous_snd continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)))

lemma p1tco_isOpen_lam_slice (l : ℂ) : IsOpen {κ : ℂ | P1TripLam l κ} :=
  p1tco_isOpen_lam.preimage (Continuous.prodMk continuous_const continuous_id)

lemma p1tco_exp_neg_two_pi_lt_one : Real.exp (-2 * Real.pi) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])

/-- For `λ = 1`, `Λ₁ = {κ ∉ {0, 1}, e^{-2π} < |κ|}`; it contains `κ = -1`. -/
lemma p1tco_lam_one {κ : ℂ} (h1 : κ ≠ 1) (hk : Real.exp (-2 * Real.pi) < ‖κ‖) :
    P1TripLam 1 κ := by
  refine ⟨?_, h1, by rw [norm_one]; exact p1tco_exp_neg_two_pi_lt_one, by rwa [one_mul]⟩
  rintro rfl; rw [norm_zero] at hk; linarith [Real.exp_pos (-2 * Real.pi)]

lemma p1tco_lam_one_neg_one : P1TripLam 1 (-1) :=
  p1tco_lam_one (by norm_num) (by rw [norm_neg, norm_one]; exact p1tco_exp_neg_two_pi_lt_one)

/-- For `λ = 1/κ₀`, `0 < |κ₀| < 1`, the region contains `κ₀` (so a neighbourhood of `κ₀`). -/
lemma p1tco_lam_inv {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) : P1TripLam κ₀⁻¹ κ₀ := by
  refine ⟨h0, p1tco_ne_one h1, ?_, ?_⟩
  · rw [norm_inv]
    have hp : 0 < ‖κ₀‖ := norm_pos_iff.2 h0
    have : 1 < ‖κ₀‖⁻¹ := by rw [lt_inv_comm₀ one_pos hp, inv_one]; exact h1
    linarith [p1tco_exp_neg_two_pi_lt_one]
  · rw [inv_mul_cancel₀ h0, norm_one]; exact p1tco_exp_neg_two_pi_lt_one

lemma p1tco_lam_inv_nhds {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) :
    {κ : ℂ | P1TripLam κ₀⁻¹ κ} ∈ 𝓝 κ₀ :=
  (p1tco_isOpen_lam_slice _).mem_nhds (p1tco_lam_inv h0 h1)

/-! ## 3. The ghost points on the glued surface -/

/-- **The ghost scaled by `1/λ`** carries `χ⁻¹(λκ) ↦ χ⁻¹(κ)` and `χ⁻¹(λ) ↦ e₀`: `κ` is the
`M̄₀,₄` coordinate of the ghost. -/
lemma p1tco_scale_ghost {l : ℂ} (hl : l ≠ 0) (κ : ℂ) :
    sdlJ_scale l⁻¹ (inv_ne_zero hl) (nodeU_chart.symm (l * κ)) = nodeU_chart.symm κ ∧
      sdlJ_scale l⁻¹ (inv_ne_zero hl) (nodeU_chart.symm l) = pt 0 := by
  rw [sdlJ_scale_chi, sdlJ_scale_chi, inv_mul_cancel_left₀ hl, inv_mul_cancel₀ hl,
    nodeSa_chi_symm_one]
  exact ⟨rfl, rfl⟩

/-- **A ghost point `χ⁻¹(w)` outside the node disc sits at `z = c(a)/w`** in the glued
coordinate of `S_a`. -/
lemma p1tco_Phi_ghost (a : ℂ) {w : ℂ} (hw : w ≠ 0) (hp : ¬ nodeSa_disc (nodeU_chart.symm w)) :
    nodeU_chart (nodeSa_Phi a (Sum.inl (nodeSa_core2 (nodeU_chart.symm w) hp))) =
      nodeSa_c a / w := by
  rw [(nodeSa_Phi_charts a).2.1, sdlJ_sig_chi_symm hw, div_eq_mul_inv]

/-! ## 4. The coordinates and their injectivity -/

/-- **The coordinates of the chart of `λ`**: `(M_{c/λ}(0), M_{c/λ}(c/(λκ)))`, the positions of
the ghost points `-e₂, χ⁻¹(λκ)` (glued coordinates `0`, `c/(λκ)`) after `σ₁, σ₂` and the ghost
point `χ⁻¹(λ)` (glued coordinate `c/λ`) are sent to `1, ∞, 0`. -/
def p1tco_coord (l c κ : ℂ) : ℂ × ℂ := (nodeSa_M (c / l) 0, nodeSa_M (c / l) (c / (l * κ)))

lemma p1tco_coord_one (c κ : ℂ) : p1tco_coord 1 c κ = (nodeSa_M c 0, nodeSa_M c (c / κ)) := by
  simp [p1tco_coord]

/-- At `c = 0` the coordinates do not see `κ`. -/
lemma p1tco_coord_zero (l κ : ℂ) : p1tco_coord l 0 κ = (0, 0) := by
  simp [p1tco_coord, nodeSa_M]

/-- The normalization sends the ghost point `c/λ` to `0` and `σ₁ = 1` to `1`. -/
lemma p1tco_coord_norm {l c : ℂ} (hc : c / l ≠ 1) :
    nodeSa_M (c / l) (c / l) = 0 ∧ nodeSa_M (c / l) 1 = 1 :=
  ⟨nodeSa_M_self hc, nodeSa_M_one hc⟩

lemma p1tco_exp_four_lt : Real.exp (-4 * Real.pi) / Real.exp (-2 * Real.pi) =
    Real.exp (-2 * Real.pi) := by
  rw [← Real.exp_sub]; ring_nf

lemma p1tco_norm_div_lt {c w : ℂ} (hc : ‖c‖ < Real.exp (-4 * Real.pi))
    (hw : Real.exp (-2 * Real.pi) < ‖w‖) : ‖c / w‖ < Real.exp (-2 * Real.pi) := by
  have hw0 : 0 < ‖w‖ := lt_trans (Real.exp_pos _) hw
  rw [norm_div, div_lt_iff₀ hw0]
  calc ‖c‖ < Real.exp (-4 * Real.pi) := hc
    _ = Real.exp (-2 * Real.pi) * Real.exp (-2 * Real.pi) := by
      rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2 * Real.pi) * ‖w‖ :=
      mul_le_mul_of_nonneg_left hw.le (Real.exp_pos _).le

lemma p1tco_norm_div_lt_one {c w : ℂ} (hc : ‖c‖ < Real.exp (-4 * Real.pi))
    (hw : Real.exp (-2 * Real.pi) < ‖w‖) : ‖c / w‖ < 1 :=
  (p1tco_norm_div_lt hc hw).trans p1tco_exp_neg_two_pi_lt_one

/-- **Injectivity of the chart coordinates** (`p1Trip_coord_inj`): for `0 < |c|, |c'| < e^{-4π}`
and `κ, κ' ∈ Λ_λ`, `(M_{c/λ}(0), M_{c/λ}(c/(λκ)))` determines `(c, κ)`.  The first coordinate
`m(c/λ)` determines `c` (`p1tco_m_inj`), then the second determines `c/(λκ)`, hence `κ`. -/
theorem p1Trip_coord_inj {l c c' κ κ' : ℂ} (hc0 : c ≠ 0) (hc0' : c' ≠ 0)
    (hc : ‖c‖ < Real.exp (-4 * Real.pi)) (hc' : ‖c'‖ < Real.exp (-4 * Real.pi))
    (hκ : P1TripLam l κ) (hκ' : P1TripLam l κ')
    (h : p1tco_coord l c κ = p1tco_coord l c' κ') : c = c' ∧ κ = κ' := by
  have hl0 := p1tco_lam_ne_zero hκ
  have hd := p1tco_norm_div_lt_one hc hκ.2.2.1
  have hd' := p1tco_norm_div_lt_one hc' hκ.2.2.1
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [p1tco_coord] at h1 h2
  rw [p1tco_M_zero (p1tco_ne_one hd), p1tco_M_zero (p1tco_ne_one hd')] at h1
  have hdd := p1tco_m_inj (p1tco_ne_one hd) (p1tco_ne_one hd') h1
  have hcc : c = c' := by
    have := congrArg (· * l) hdd
    simpa [div_mul_cancel₀ _ hl0] using this
  subst hcc
  refine ⟨rfl, ?_⟩
  have hz := p1tco_M_inj (p1tco_ne_one hd) (p1tco_ne_I hd)
    (p1tco_ne_I (p1tco_norm_div_lt_one hc hκ.2.2.2))
    (p1tco_ne_I (p1tco_norm_div_lt_one hc hκ'.2.2.2)) h2
  have hlk : l * κ ≠ 0 := mul_ne_zero hl0 hκ.1
  have hlk' : l * κ' ≠ 0 := mul_ne_zero hl0 hκ'.1
  rw [div_eq_div_iff hlk hlk'] at hz
  exact mul_left_cancel₀ hl0 (mul_left_cancel₀ hc0 hz).symm

/-- The case `λ = 1`: `(c, κ) ↦ (M_c(0), M_c(c/κ))` is injective on `0 < |c| < e^{-4π}`,
`κ ∈ Λ₁`. -/
theorem p1tco_coord_inj_one {c c' κ κ' : ℂ} (hc0 : c ≠ 0) (hc0' : c' ≠ 0)
    (hc : ‖c‖ < Real.exp (-4 * Real.pi)) (hc' : ‖c'‖ < Real.exp (-4 * Real.pi))
    (hκ : P1TripLam 1 κ) (hκ' : P1TripLam 1 κ')
    (h : (nodeSa_M c 0, nodeSa_M c (c / κ)) = (nodeSa_M c' 0, nodeSa_M c' (c' / κ'))) :
    c = c' ∧ κ = κ' := by
  rw [← p1tco_coord_one, ← p1tco_coord_one] at h
  exact p1Trip_coord_inj hc0 hc0' hc hc' hκ hκ' h

/-- `|c(a)| < e^{-4π}` for `0 < |a| < 1/2` (in fact `|c(a)| < e^{-12π}`). -/
lemma p1tco_norm_c_lt {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ‖nodeSa_c a‖ < Real.exp (-4 * Real.pi) := by
  rw [nodeSa_norm_c, Real.exp_lt_exp]
  have := four_lt_glLength ha0 ha
  nlinarith [Real.pi_pos]

/-- **The coordinates determine the gluing parameter**: `(a, κ) ↦ p1tco_coord λ (c(a)) κ` is
injective on `0 < |a| < 1/2`, `κ ∈ Λ_λ`. -/
theorem p1tco_coord_a_inj {l a a' κ κ' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 2) (hκ : P1TripLam l κ) (hκ' : P1TripLam l κ')
    (h : p1tco_coord l (nodeSa_c a) κ = p1tco_coord l (nodeSa_c a') κ') : a = a' ∧ κ = κ' := by
  obtain ⟨hc, hk⟩ := p1Trip_coord_inj (nodeSa_c_ne_zero a) (nodeSa_c_ne_zero a')
    (p1tco_norm_c_lt ha0 ha) (p1tco_norm_c_lt ha0' ha') hκ hκ' h
  exact ⟨nodeSa_c_injective ha0 ha0' hc, hk⟩

end GWMemoir
