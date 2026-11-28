import GWMemoir.ScSmoothHatTwoShift

/-!
# Theorem 2.50(2): the derivative of `π̂_a ξ` in the gluing parameters `(R, ϑ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52.

On representatives, `π̂_{(R,ϑ)} ξ - ξ` is a sum of four terms (`repHat_eq_add`), each of the form
`τ_{α c} ∘ F(β) ∘ τ_{γ c}` (`stH`) for a smooth `F`, linear maps `α, γ` of `c = (R, ϑ)` and the
fixed cut-off `β` (the multiplier `F(β(s - R/2))` is a conjugate of `F(β(s))` by shifts).  Hence:

* `hasFDerivAt_stH`: `c ↦ (τ_{α c} F(β) τ_{γ c}) w` is differentiable from `H^{k+1,δ}` to
  `H^{k,δ}`, with derivative `-(∂_{α h} (S(c) w) + S(c) (∂_{γ h} w))`;
* `hasFDerivAt_repHat`: `c ↦ π̂_c ξ` is differentiable from `F_{m+1}` to `F_m` on representatives;
* `norm_repHatD_le` (**the decay of the derivative**): its derivative is bounded by
  `A e^{2δ_m} e^{-(δ_{m+1} - δ_m)(R/2 - 1)} (‖u‖ + ‖v‖)`, uniformly in `R ≥ 2` and `ϑ`: the four
  terms live where the weights `e^{δ_m |s|}` and `e^{δ_{m+1}|s|}` differ by that factor, as in
  the loss estimate `piHatLvl_incl_sub_le`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The terms `τ_{α c} ∘ F(β) ∘ τ_{γ c}` -/

section Term

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {d : ℝ}

/-- `τ_{α c} ∘ F(β(s)) ∘ τ_{γ c}` on `H^{n,δ}`. -/
def stH {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) (hd : 0 ≤ d)
    (c : ℝ × ℝ) : H n hd →L[ℝ] H n hd :=
  (shH (α c).1 (α c).2).comp ((mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF n)).comp
    (shH (γ c).1 (γ c).2))

/-- `∂_e w = e₁ ∂_s w + e₂ ∂_t w`. -/
abbrev dirH {n : ℕ} {hd : 0 ≤ d} (W : H (n + 1) hd) : ℝ × ℝ →L[ℝ] H n hd :=
  dirCLM (dsH n hd W) (dtH n hd W)

lemma norm_dirH_le {n : ℕ} {hd : 0 ≤ d} (W : H (n + 1) hd) (e : ℝ × ℝ) :
    ‖dirH W e‖ ≤ 2 * ‖e‖ * ‖W‖ := by
  rw [dirCLM_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have := mul_le_mul (norm_fst_le e) (norm_dsH_le W) (norm_nonneg _) (norm_nonneg _)
  have := mul_le_mul (norm_snd_le e) (norm_dtH_le W) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- The derivative `h ↦ -(∂_{α h} (S(c₀) w) + S(c₀) (∂_{γ h} w))` of a term. -/
def dStH {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ} {hd : 0 ≤ d}
    (c₀ : ℝ × ℝ) (W : H (n + 1) hd) : ℝ × ℝ →L[ℝ] H n hd :=
  -((dirH (stH hβ hF α γ (n + 1) hd c₀ W)).comp α + (stH hβ hF α γ n hd c₀).comp ((dirH W).comp γ))

/-- **The derivative of a term**: for `w ∈ H^{n+1,δ}`, `c ↦ (τ_{α c} F(β) τ_{γ c}) w` is
differentiable from `H^{n+1,δ}` to `H^{n,δ}`. -/
theorem hasFDerivAt_stH {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) {n : ℕ}
    {hd : 0 ≤ d} (W : H (n + 1) hd) (c₀ : ℝ × ℝ) :
    HasFDerivAt (fun c => stH hβ hF α γ n hd c (inclH hd hd (Nat.le_succ n) le_rfl W))
      (dStH hβ hF α γ c₀ W) c₀ := by
  set ι := inclH hd hd (Nat.le_succ n) le_rfl
  set M := mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF n) (hδ := hd)
  set M' := mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF (n + 1)) (hδ := hd)
  set T : ℝ × ℝ → H n hd →L[ℝ] H n hd := fun c => (shH (α c).1 (α c).2).comp M
  set v : ℝ × ℝ → H n hd := fun c => shH (γ c).1 (γ c).2 (ι W)
  have hf : (fun c => stH hβ hF α γ n hd c (ι W)) = fun c => T c (v c) := rfl
  have hC : ∀ᶠ c in 𝓝 c₀, ‖T c‖ ≤ Fintype.card (CylinderSobolev.idx n) *
      Real.exp (d * (‖α c₀‖ + 1)) * ‖M‖ := by
    filter_upwards [(α.continuous.tendsto c₀).eventually (norm_shH_le_near (k := n) (hd := hd)
      (α c₀))] with c hc
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hT : ∀ y, ContinuousAt (fun c => T c y) c₀ := fun y =>
    (continuousAt_shH_apply (α c₀) (M y)).comp α.continuous.continuousAt
  have hv : HasFDerivAt v ((-(dirCLM (shH (γ c₀).1 (γ c₀).2 (dsH n hd W))
      (shH (γ c₀).1 (γ c₀).2 (dtH n hd W)))).comp γ) c₀ :=
    (hasFDerivAt_shH W (γ c₀)).comp c₀ γ.hasFDerivAt
  have hvc : v c₀ = ι (shH (γ c₀).1 (γ c₀).2 W) := (inclH_shH _ _ _ _ W).symm
  have hMι : ∀ Z : H (n + 1) hd, M (ι Z) = ι (M' Z) := fun Z => (inclH_mulHL _ _ _ _ Z).symm
  have hL : HasFDerivAt (fun c => T c (v c₀))
      ((-(dirCLM (shH (α c₀).1 (α c₀).2 (dsH n hd (M' (shH (γ c₀).1 (γ c₀).2 W))))
        (shH (α c₀).1 (α c₀).2 (dtH n hd (M' (shH (γ c₀).1 (γ c₀).2 W)))))).comp α) c₀ := by
    have e : (fun c => T c (v c₀)) =
        fun c => shH (α c).1 (α c).2 (ι (M' (shH (γ c₀).1 (γ c₀).2 W))) := by
      funext c
      simp only [T, ContinuousLinearMap.comp_apply, hvc, hMι]
    rw [e]
    exact (hasFDerivAt_shH (M' (shH (γ c₀).1 (γ c₀).2 W)) (α c₀)).comp c₀ α.hasFDerivAt
  rw [hf]
  refine (hasFDerivAt_apply_of T hC hT hv hL).congr_fderiv ?_
  ext <;> simp [dStH, T, stH, M, M', dsH_shH, dtH_shH, map_add, map_smul] <;> abel

end Term

/-! ## 2. The four terms of `π̂ - id` -/

/-- `c ↦ (c₁/2, 0)`. -/
def lA : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
/-- `c ↦ (-c₁/2, 0)`. -/
def lB : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((-(1 / 2) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
/-- `c ↦ (c₁/2, c₂)`. -/
def lC : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
/-- `c ↦ (-c₁/2, -c₂)`. -/
def lD : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-(1 / 2) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma lA_apply (c : ℝ × ℝ) : lA c = (c.1 / 2, 0) := by simp [lA, div_eq_inv_mul]
lemma lB_apply (c : ℝ × ℝ) : lB c = (-(c.1 / 2), 0) := by simp [lB, div_eq_inv_mul]
lemma lC_apply (c : ℝ × ℝ) : lC c = (c.1 / 2, c.2) := by simp [lC, div_eq_inv_mul]
lemma lD_apply (c : ℝ × ℝ) : lD c = (-(c.1 / 2), -c.2) := by simp [lD, div_eq_inv_mul]

lemma norm_pair_le {x y : ℝ} {h : ℝ × ℝ} (hx : |x| ≤ ‖h‖) (hy : |y| ≤ ‖h‖) :
    ‖((x, y) : ℝ × ℝ)‖ ≤ ‖h‖ :=
  norm_prod_le_iff.2 ⟨by rwa [Real.norm_eq_abs], by rwa [Real.norm_eq_abs]⟩

lemma abs_fst_le (h : ℝ × ℝ) : |h.1| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le h
lemma abs_snd_le (h : ℝ × ℝ) : |h.2| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le h
lemma abs_half_le (h : ℝ × ℝ) : |h.1 / 2| ≤ ‖h‖ := by
  rw [abs_div, abs_two]; linarith [abs_fst_le h, abs_nonneg h.1]

lemma norm_lA_le (h : ℝ × ℝ) : ‖lA h‖ ≤ ‖h‖ := by
  rw [lA_apply]; exact norm_pair_le (abs_half_le h) (by simp)
lemma norm_lB_le (h : ℝ × ℝ) : ‖lB h‖ ≤ ‖h‖ := by
  rw [lB_apply]; exact norm_pair_le (by rw [abs_neg]; exact abs_half_le h) (by simp)
lemma norm_lC_le (h : ℝ × ℝ) : ‖lC h‖ ≤ ‖h‖ := by
  rw [lC_apply]; exact norm_pair_le (abs_half_le h) (abs_snd_le h)
lemma norm_lD_le (h : ℝ × ℝ) : ‖lD h‖ ≤ ‖h‖ := by
  rw [lD_apply]; exact norm_pair_le (by rw [abs_neg]; exact abs_half_le h)
    (by rw [abs_neg]; exact abs_snd_le h)

section Conj

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ℕ} {d : ℝ} {hd : 0 ≤ d}
variable {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)

lemma shH_congr {a b a' b' : ℝ} (ha : a = a') (hb : b = b') (u : H k hd) :
    shH a b u = shH a' b' u := by subst ha hb; rfl

lemma mulβ_conj (R : ℝ) (w : H k hd) :
    mulHL (fun s => F (βa β R s)) (multβ hβ R hF k) w =
      shH (R / 2) 0 (mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF k) (shH (-(R / 2)) 0 w)) := by
  have := mulHL_eq_conj (multβ hβ R hF k) (multβ hβ 0 hF k) (R / 2)
    (fun s => by simp only [βa]; congr 2; ring) w
  rw [this, neg_zero]

lemma stH_AB (c : ℝ × ℝ) (w : H k hd) :
    stH hβ hF lA lB k hd c w = mulHL (fun s => F (βa β c.1 s)) (multβ hβ c.1 hF k) w := by
  rw [mulβ_conj hβ hF, stH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lA_apply, lB_apply]

lemma stH_AC (c : ℝ × ℝ) (w : H k hd) :
    stH hβ hF lA lC k hd c w =
      mulHL (fun s => F (βa β c.1 s)) (multβ hβ c.1 hF k) (shH c.1 c.2 w) := by
  rw [mulβ_conj hβ hF, stH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lA_apply, lC_apply, shH_comp_shH]
  congr 2
  exact shH_congr (by ring) (by ring) w

lemma stH_DB (c : ℝ × ℝ) (w : H k hd) :
    stH hβ hF lD lB k hd c w =
      shH (-c.1) (-c.2) (mulHL (fun s => F (βa β c.1 s)) (multβ hβ c.1 hF k) w) := by
  rw [mulβ_conj hβ hF, stH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lD_apply, lB_apply, shH_comp_shH]
  exact shH_congr (by ring) (by ring) _

lemma stH_DC (c : ℝ × ℝ) (w : H k hd) :
    stH hβ hF lD lC k hd c w = shH (-c.1) (-c.2)
      (mulHL (fun s => F (βa β c.1 s)) (multβ hβ c.1 hF k) (shH c.1 c.2 w)) := by
  rw [mulβ_conj hβ hF, stH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    lD_apply, lC_apply, shH_comp_shH, shH_comp_shH (-(c.1 / 2)) 0]
  dsimp only
  rw [shH_congr (show -(c.1 / 2) = -c.1 + c.1 / 2 by ring) (show -c.2 = -c.2 + 0 by ring)]
  congr 2
  exact shH_congr (by ring) (by ring) w

end Conj

/-! ## 3. Norms through `L²` values -/

section Vals

variable {k : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'}

lemma guSum_congr_val (wt : ℝ → ℝ) (w : H k hd) (w' : H k hd')
    (h : valCLM k hd w = valCLM k hd' w') : guSum wt w = guSum wt w' := by
  unfold guSum guDv
  refine Finset.sum_congr rfl fun p _ => eLpNorm_congr_ae ?_
  have h' : (H.toSub w : Lp ℝ 2 cyl) = H.toSub w' := h
  have : dv (H.toSub w) p =ᵐ[cyl] dv (H.toSub w') p :=
    dv_unique (H.toSub w) p (by rw [h']; exact (dv_spec (H.toSub w') p).1) (dv_memLp _ _)
  filter_upwards [this] with x hx
  rw [hx]

/-- A weighted estimate `guSum_d X ≤ B guSum_{d'} w` gives `‖X‖_{k,d} ≤ B N ‖w'‖_{k,d'}` for any
`w'` with the `L²` value of `w`. -/
lemma norm_le_of_guSum {X w : H k hd} {w' : H k hd'} (hw : valCLM k hd w = valCLM k hd' w')
    {B : ℝ} (hB : 0 ≤ B) (h : guSum (guE d) X ≤ ENNReal.ofReal B * guSum (guE d') w) :
    ‖X‖ ≤ B * Fintype.card (CylinderSobolev.idx k) * ‖w'‖ := by
  have h1 := (ofReal_norm_le_guSum X).trans h
  rw [guSum_congr_val _ w w' hw] at h1
  have h2 := h1.trans (mul_le_mul_right (guSum_guE_le w') _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hB] at h2
  rw [mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

lemma valCLM_dirH {n : ℕ} (W : H (n + 1) hd) (w : H (n + 1) hd')
    (hw : valCLM (n + 1) hd W = valCLM (n + 1) hd' w) (e : ℝ × ℝ) :
    valCLM n hd (dirH W e) = valCLM n hd' (dirH w e) := by
  simp only [dirCLM_apply, map_add, map_smul]
  have h1 : valCLM n hd (dsH n hd W) = valCLM n hd' (dsH n hd' w) := val_dsH_eq W w hw
  have h2 : valCLM n hd (dtH n hd W) = valCLM n hd' (dtH n hd' w) := val_dtH_eq W w hw
  rw [h1, h2]

/-- The bound on the derivative of one term. -/
lemma norm_dS_le {β : ℝ → ℝ} (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {n : ℕ}
    (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hα : ∀ h, ‖α h‖ ≤ ‖h‖) (hγ : ∀ h, ‖γ h‖ ≤ ‖h‖)
    {K0 K1 B : ℝ} (hK0 : 0 ≤ K0) (hB : 0 ≤ B) (c₀ : ℝ × ℝ)
    (W : H (n + 1) hd) (w : H (n + 1) hd') (hw : valCLM (n + 1) hd W = valCLM (n + 1) hd' w)
    (h0 : ∀ (x : H n hd) (x' : H n hd'), valCLM n hd x = valCLM n hd' x' →
      ‖stH hβ hF α γ n hd c₀ x‖ ≤ K0 * B * ‖x'‖)
    (h1 : ‖stH hβ hF α γ (n + 1) hd c₀ W‖ ≤ K1 * B * ‖w‖) (h : ℝ × ℝ) :
    ‖dStH hβ hF α γ c₀ W h‖ ≤ 2 * (K0 + K1) * B * ‖w‖ * ‖h‖ := by
  rw [dStH, neg_apply, norm_neg, add_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  have e1 := norm_dirH_le (stH hβ hF α γ (n + 1) hd c₀ W) (α h)
  have e2 := h0 _ _ (valCLM_dirH W w hw (γ h))
  have e3 := norm_dirH_le w (γ h)
  have hαh := hα h
  have hγh := hγ h
  have n1 : 2 * ‖α h‖ * ‖stH hβ hF α γ (n + 1) hd c₀ W‖ ≤ 2 * ‖h‖ * (K1 * B * ‖w‖) := by
    gcongr
  have n2 : K0 * B * ‖dirH w (γ h)‖ ≤ K0 * B * (2 * ‖h‖ * ‖w‖) := by
    have : ‖dirH w (γ h)‖ ≤ 2 * ‖h‖ * ‖w‖ :=
      e3.trans (by gcongr)
    gcongr
  nlinarith

end Vals

/-! ## 4. The derivative of `π̂_c ξ` in `c = (R, ϑ)` -/

section Rep

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ)

local notation "hdm" => δ_nonneg δ h0 hmono m
local notation "hdm1" => δ_nonneg δ h0 hmono (m + 1)

include h0 hmono in
lemma decayN1 (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k hdm) (x' : H k hdm1),
    valCLM k hdm x = valCLM k hdm1 x' →
      ‖stH hβ contDiff_A1f lA lB k hdm c x‖ ≤ K * decayB δ m c.1 * ‖x'‖ := by
  obtain ⟨K, hK, h⟩ := decayT1 δ h0 hmono hβ m (k := k) (hd := hdm)
  refine ⟨K * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have := norm_le_of_guSum (X := stH hβ contDiff_A1f lA lB k hdm c x) (B := K * decayB δ m c.1) hx
    (by have := decayB_pos δ m c.1; positivity) (by rw [stH_AB]; exact h c.1 hc x)
  exact this.trans_eq (by ring)

include h0 hmono in
lemma decayN2 (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k hdm) (x' : H k hdm1),
    valCLM k hdm x = valCLM k hdm1 x' →
      ‖stH hβ contDiff_A2f lA lC k hdm c x‖ ≤ K * decayB δ m c.1 * ‖x'‖ := by
  obtain ⟨K, hK, h⟩ := decayT2 δ h0 hmono hβ m (k := k) (hd := hdm)
  refine ⟨K * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have := norm_le_of_guSum (X := stH hβ contDiff_A2f lA lC k hdm c x) (B := K * decayB δ m c.1) hx
    (by have := decayB_pos δ m c.1; positivity) (by rw [stH_AC]; exact h c.1 hc c.2 x)
  exact this.trans_eq (by ring)

include h0 hmono in
lemma decayN3 (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k hdm) (x' : H k hdm1),
    valCLM k hdm x = valCLM k hdm1 x' →
      ‖stH hβ contDiff_B1f lD lB k hdm c x‖ ≤ K * decayB δ m c.1 * ‖x'‖ := by
  obtain ⟨K, hK, h⟩ := decayT3 δ h0 hmono hβ m (k := k) (hd := hdm)
  refine ⟨K * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have := norm_le_of_guSum (X := stH hβ contDiff_B1f lD lB k hdm c x) (B := K * decayB δ m c.1) hx
    (by have := decayB_pos δ m c.1; positivity) (by rw [stH_DB]; exact h c.1 hc c.2 x)
  exact this.trans_eq (by ring)

include h0 hmono in
lemma decayN4 (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ (x : H k hdm) (x' : H k hdm1),
    valCLM k hdm x = valCLM k hdm1 x' →
      ‖stH hβ contDiff_B2f lD lC k hdm c x‖ ≤ K * decayB δ m c.1 * ‖x'‖ := by
  obtain ⟨K, hK, h⟩ := decayT4 δ h0 hmono hβ m (k := k) (hd := hdm)
  refine ⟨K * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have := norm_le_of_guSum (X := stH hβ contDiff_B2f lD lC k hdm c x) (B := K * decayB δ m c.1) hx
    (by have := decayB_pos δ m c.1; positivity) (by rw [stH_DC]; exact h c.1 hc c.2 x)
  exact this.trans_eq (by ring)

/-- **`π̂_c ξ - ξ` as a sum of four terms**, on representatives. -/
theorem repHat_eq_add (c : ℝ × ℝ) (U V : H (ℓ + m) hdm) :
    repHat ℓ δ h0 hmono hβ m c U V = (qPo ℓ δ h0 hmono m U, qNo ℓ δ h0 hmono m V) +
      (qPo ℓ δ h0 hmono m (stH hβ contDiff_A1f lA lB (ℓ + m) hdm c U +
          stH hβ contDiff_A2f lA lC (ℓ + m) hdm c V),
        qNo ℓ δ h0 hmono m (stH hβ contDiff_B1f lD lB (ℓ + m) hdm c U +
          stH hβ contDiff_B2f lD lC (ℓ + m) hdm c V)) := by
  rw [stH_AB, stH_AC, stH_DB, stH_DC]
  have eX : mulHL _ (m3 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c U V) - U =
      mulHL _ (multβ hβ c.1 contDiff_A1f (ℓ + m)) U +
        mulHL _ (multβ hβ c.1 contDiff_A2f (ℓ + m)) (shH c.1 c.2 V) := by
    have e1 := mulHL_comb (m3 hβ c.1 (ℓ + m)) (m1 hβ c.1 (ℓ + m))
      (multβ hβ c.1 contDiff_A1f (ℓ + m)) (c := 1) (fun s => rfl) U
    have e2 := mulHL_comb (m3 hβ c.1 (ℓ + m)) (m2 hβ c.1 (ℓ + m))
      (multβ hβ c.1 contDiff_A2f (ℓ + m)) (c := 0) (fun s => by simp [A2f]) (shH c.1 c.2 V)
    rw [one_smul] at e1
    rw [zero_smul, sub_zero] at e2
    rw [wHat, map_add, ← e1, ← e2]
    abel
  have eY : shH (-c.1) (-c.2) (mulHL _ (m4 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c U V)) - V =
      shH (-c.1) (-c.2) (mulHL _ (multβ hβ c.1 contDiff_B1f (ℓ + m)) U) +
        shH (-c.1) (-c.2) (mulHL _ (multβ hβ c.1 contDiff_B2f (ℓ + m)) (shH c.1 c.2 V)) := by
    have e3 := mulHL_comb (m4 hβ c.1 (ℓ + m)) (m1 hβ c.1 (ℓ + m))
      (multβ hβ c.1 contDiff_B1f (ℓ + m)) (c := 0) (fun s => by simp [B1f]) U
    have e4 := mulHL_comb (m4 hβ c.1 (ℓ + m)) (m2 hβ c.1 (ℓ + m))
      (multβ hβ c.1 contDiff_B2f (ℓ + m)) (c := 1) (fun s => rfl) (shH c.1 c.2 V)
    rw [zero_smul, sub_zero] at e3
    rw [one_smul] at e4
    rw [wHat, map_add, ← e3, ← e4, map_add, map_sub, shH_shH]
    abel
  refine Prod.ext ?_ ?_
  · change qPo ℓ δ h0 hmono m (mulHL _ (m3 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c U V)) =
      qPo ℓ δ h0 hmono m U + qPo ℓ δ h0 hmono m _
    rw [← map_add, ← eX, add_sub_cancel]
  · change qNo ℓ δ h0 hmono m (shH (-c.1) (-c.2)
        (mulHL _ (m4 hβ c.1 (ℓ + m)) (wHat ℓ δ h0 hmono hβ m c U V))) =
      qNo ℓ δ h0 hmono m V + qNo ℓ δ h0 hmono m _
    rw [← map_add, ← eY, add_sub_cancel]

/-- The weight-only inclusion `H^{ℓ+m+1,δ_{m+1}} → H^{ℓ+m+1,δ_m}`. -/
abbrev inclW : H (ℓ + m + 1) hdm1 →L[ℝ] H (ℓ + m + 1) hdm :=
  inclH hdm hdm1 le_rfl (hmono.monotone (Nat.le_succ m))

/-- The derivative of `c ↦ π̂_c ξ` at `c₀`, for `ξ = ([u], [v]) ∈ F_{m+1}`, into `F_m`. -/
def repHatD (u v : H (ℓ + m + 1) hdm1) (c₀ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] (scFHat ℓ δ h0 hmono) m :=
  ((qPo ℓ δ h0 hmono m).comp (dStH hβ contDiff_A1f lA lB c₀ (inclW ℓ δ h0 hmono m u) +
      dStH hβ contDiff_A2f lA lC c₀ (inclW ℓ δ h0 hmono m v))).prod
    ((qNo ℓ δ h0 hmono m).comp (dStH hβ contDiff_B1f lD lB c₀ (inclW ℓ δ h0 hmono m u) +
      dStH hβ contDiff_B2f lD lC c₀ (inclW ℓ δ h0 hmono m v)))

/-- **`c ↦ π̂_c ξ` is differentiable** from `F_{m+1}` to `F_m`, on representatives. -/
theorem hasFDerivAt_repHat (u v : H (ℓ + m + 1) hdm1) (c₀ : ℝ × ℝ) :
    HasFDerivAt (fun c => repHat ℓ δ h0 hmono hβ m c
        (inclH hdm hdm1 (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m)) u)
        (inclH hdm hdm1 (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m)) v))
      (repHatD ℓ δ h0 hmono hβ m u v c₀) c₀ := by
  have hι : ∀ w : H (ℓ + m + 1) hdm1,
      inclH hdm hdm1 (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m)) w =
        inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl (inclW ℓ δ h0 hmono m w) :=
    fun w => valCLM_injective rfl
  have e : (fun c => repHat ℓ δ h0 hmono hβ m c
        (inclH hdm hdm1 (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m)) u)
        (inclH hdm hdm1 (Nat.le_succ (ℓ + m)) (hmono.monotone (Nat.le_succ m)) v)) =
      fun c => (qPo ℓ δ h0 hmono m (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl
          (inclW ℓ δ h0 hmono m u)),
        qNo ℓ δ h0 hmono m (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl
          (inclW ℓ δ h0 hmono m v))) +
      (qPo ℓ δ h0 hmono m (stH hβ contDiff_A1f lA lB (ℓ + m) hdm c
          (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl (inclW ℓ δ h0 hmono m u)) +
          stH hβ contDiff_A2f lA lC (ℓ + m) hdm c
          (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl (inclW ℓ δ h0 hmono m v))),
        qNo ℓ δ h0 hmono m (stH hβ contDiff_B1f lD lB (ℓ + m) hdm c
          (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl (inclW ℓ δ h0 hmono m u)) +
          stH hβ contDiff_B2f lD lC (ℓ + m) hdm c
          (inclH hdm hdm (Nat.le_succ (ℓ + m)) le_rfl (inclW ℓ δ h0 hmono m v)))) := by
    funext c
    rw [hι u, hι v, repHat_eq_add]
  rw [e]
  refine ((hasFDerivAt_const _ _).add
    ((((qPo ℓ δ h0 hmono m).hasFDerivAt.comp c₀
      ((hasFDerivAt_stH hβ contDiff_A1f lA lB _ c₀).add
        (hasFDerivAt_stH hβ contDiff_A2f lA lC _ c₀)))).prodMk
    (((qNo ℓ δ h0 hmono m).hasFDerivAt.comp c₀
      ((hasFDerivAt_stH hβ contDiff_B1f lD lB _ c₀).add
        (hasFDerivAt_stH hβ contDiff_B2f lD lC _ c₀)))))).congr_fderiv ?_
  rw [zero_add]
  rfl

lemma norm_qPo_le (x : H (ℓ + m) hdm) : ‖qPo ℓ δ h0 hmono m x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

lemma norm_qNo_le (x : H (ℓ + m) hdm) : ‖qNo ℓ δ h0 hmono m x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

/-- **The decay of the derivative**: `‖∂_c π̂_c ξ‖_{F_m} ≤ A e^{2δ_m} e^{-(δ_{m+1}-δ_m)(R/2-1)}
(‖u‖ + ‖v‖)` for `ξ = ([u], [v])`, uniformly in `R ≥ 2` and `ϑ`. -/
theorem norm_repHatD_le : ∃ A, 0 ≤ A ∧ ∀ c₀ : ℝ × ℝ, 2 ≤ c₀.1 → ∀ u v : H (ℓ + m + 1) hdm1,
    ‖repHatD ℓ δ h0 hmono hβ m u v c₀‖ ≤ A * decayB δ m c₀.1 * (‖u‖ + ‖v‖) := by
  obtain ⟨K10, hK10, h10⟩ := decayN1 δ h0 hmono hβ m (ℓ + m)
  obtain ⟨K11, hK11, h11⟩ := decayN1 δ h0 hmono hβ m (ℓ + m + 1)
  obtain ⟨K20, hK20, h20⟩ := decayN2 δ h0 hmono hβ m (ℓ + m)
  obtain ⟨K21, hK21, h21⟩ := decayN2 δ h0 hmono hβ m (ℓ + m + 1)
  obtain ⟨K30, hK30, h30⟩ := decayN3 δ h0 hmono hβ m (ℓ + m)
  obtain ⟨K31, hK31, h31⟩ := decayN3 δ h0 hmono hβ m (ℓ + m + 1)
  obtain ⟨K40, hK40, h40⟩ := decayN4 δ h0 hmono hβ m (ℓ + m)
  obtain ⟨K41, hK41, h41⟩ := decayN4 δ h0 hmono hβ m (ℓ + m + 1)
  set A := 2 * (K10 + K11 + K20 + K21 + K30 + K31 + K40 + K41)
  refine ⟨A, by positivity, fun c₀ hc u v => ?_⟩
  set B := decayB δ m c₀.1
  have hB : 0 ≤ B := (decayB_pos δ m c₀.1).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hu : valCLM _ hdm (inclW ℓ δ h0 hmono m u) = valCLM _ hdm1 u := rfl
  have hv : valCLM _ hdm (inclW ℓ δ h0 hmono m v) = valCLM _ hdm1 v := rfl
  have d1 := norm_dS_le hβ contDiff_A1f lA lB norm_lA_le norm_lB_le hK10 hB c₀ _ u hu
    (h10 c₀ hc) (h11 c₀ hc _ u hu) h
  have d2 := norm_dS_le hβ contDiff_A2f lA lC norm_lA_le norm_lC_le hK20 hB c₀ _ v hv
    (h20 c₀ hc) (h21 c₀ hc _ v hv) h
  have d3 := norm_dS_le hβ contDiff_B1f lD lB norm_lD_le norm_lB_le hK30 hB c₀ _ u hu
    (h30 c₀ hc) (h31 c₀ hc _ u hu) h
  have d4 := norm_dS_le hβ contDiff_B2f lD lC norm_lD_le norm_lC_le hK40 hB c₀ _ v hv
    (h40 c₀ hc) (h41 c₀ hc _ v hv) h
  have nu := norm_nonneg u
  have nv := norm_nonneg v
  have nh := norm_nonneg h
  rw [show ∀ z : (scFHat ℓ δ h0 hmono) m, ‖z‖ = max ‖z.1‖ ‖z.2‖ from fun _ => rfl]
  refine max_le ?_ ?_
  · change ‖qPo ℓ δ h0 hmono m (dStH hβ contDiff_A1f lA lB c₀ (inclW ℓ δ h0 hmono m u) h +
      dStH hβ contDiff_A2f lA lC c₀ (inclW ℓ δ h0 hmono m v) h)‖ ≤ _
    refine (norm_qPo_le ℓ δ h0 hmono m _).trans ((norm_add_le _ _).trans ?_)
    have : 2 * (K10 + K11) * B * ‖u‖ * ‖h‖ + 2 * (K20 + K21) * B * ‖v‖ * ‖h‖ ≤
        A * B * (‖u‖ + ‖v‖) * ‖h‖ := by
      have key : A * B * (‖u‖ + ‖v‖) * ‖h‖ - (2 * (K10 + K11) * B * ‖u‖ * ‖h‖ +
          2 * (K20 + K21) * B * ‖v‖ * ‖h‖) = 2 * B * ‖h‖ * ((K10 + K11) * ‖v‖ +
          (K20 + K21) * ‖u‖ + (K30 + K31 + K40 + K41) * (‖u‖ + ‖v‖)) := by simp only [A]; ring
      have : 0 ≤ 2 * B * ‖h‖ * ((K10 + K11) * ‖v‖ +
          (K20 + K21) * ‖u‖ + (K30 + K31 + K40 + K41) * (‖u‖ + ‖v‖)) := by positivity
      linarith
    linarith
  · change ‖qNo ℓ δ h0 hmono m (dStH hβ contDiff_B1f lD lB c₀ (inclW ℓ δ h0 hmono m u) h +
      dStH hβ contDiff_B2f lD lC c₀ (inclW ℓ δ h0 hmono m v) h)‖ ≤ _
    refine (norm_qNo_le ℓ δ h0 hmono m _).trans ((norm_add_le _ _).trans ?_)
    have : 2 * (K30 + K31) * B * ‖u‖ * ‖h‖ + 2 * (K40 + K41) * B * ‖v‖ * ‖h‖ ≤
        A * B * (‖u‖ + ‖v‖) * ‖h‖ := by
      have key : A * B * (‖u‖ + ‖v‖) * ‖h‖ - (2 * (K30 + K31) * B * ‖u‖ * ‖h‖ +
          2 * (K40 + K41) * B * ‖v‖ * ‖h‖) = 2 * B * ‖h‖ * ((K30 + K31) * ‖v‖ +
          (K40 + K41) * ‖u‖ + (K10 + K11 + K20 + K21) * (‖u‖ + ‖v‖)) := by simp only [A]; ring
      have : 0 ≤ 2 * B * ‖h‖ * ((K30 + K31) * ‖v‖ +
          (K40 + K41) * ‖u‖ + (K10 + K11 + K20 + K21) * (‖u‖ + ‖v‖)) := by positivity
      linarith
    linarith

end Rep

end GWMemoir.Neck
