import GWMemoir.SaDiskGenPair

/-!
# The node pairs of the disks shrunk by less than 1 at a nodal point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space `E`,
pp. 46–51),
Theorem 2.57 (p. 58) and the proof of Lemma 3.17 (pp. 72–74).

A neck block of the disk structure at the node stores `β(s)(η - c)`, `β` the cut-off
`Real.smoothTransition`.  Its class on `s > 0` determines the section there, `η - c = r/β`, but
the reading `c + r` is the section only where `β = 1`.  Shrinking the disk at `x` by `h_x ≥ 1`,
the new neck `s'' > 0` sits over `s > h_x ≥ 1` and the shifted pair `r(· + h_x)` is `η'' - c`
(`GWMemoir.sdgSh`).  For `0 < h_x < 1` the piece `0 < s'' < 1 - h_x` sits over `h_x < s < 1`, and
the shifted pair is `β(s'' + h_x)(η'' - c)` there.

The reading used here divides by `β` before shifting.  With `g_h(s) = β(s) + β(h - s) > 0` and
`μ_h = 1/g_h` (`sdlMu`), a smooth multiplier equal to `1` off a compact set,

  `μ_h β = 1` on `s ≥ h`  (`sdlMu_mul_st`),  `μ_h = 1` on `s ≥ max(1, h)`  (`sdlMu_one`).

The node pair of a section in the shrunk disks is `sdlSH (c, [r⁺], [r⁻]) =
(c, [(μ_{h_x} r⁺)(· + h_x)], [(μ_{h_y}(-·) r⁻)(· - h_y)])`, the class of `η'' - c` on `s'' > 0`
at both ends.  For `h_x, h_y ≥ 1` it is `sdgSh` (`sdlSH_eq_sdgSh`).

* `sdlM`: the sc-operator `(c, [u⁺], [u⁻]) ↦ (c, [μ_{h_x} u⁺], [μ_{h_y}(-·) u⁻])` of `E`, and
  `sdlSH = sdgSh ∘ sdlM`.
* **`sdl_exact`**: for `h_x, h_y > 0` and `σ ≥ max(h_x, h_y) + 1`, if `z = (e, [ũ⁺], [ũ⁻])` has
  `ũ⁺ = -e` on `(0, σ + 1 - h_x)` and `ũ⁻ = -e` on `(-(σ + 1 - h_y), 0)`, then
  `sdlSH (sdgNI σ (sdgUn z)) = z`: reinserting `z` and reading it in the new coordinates gives
  `z` back.  The proof is that of `sdg_exact`, with `β(s + h_x) = 1` replaced by
  `μ_{h_x}(s + h_x) β(s + h_x) = 1`.
* `sdl_van_of_sdlMP`, `sdl_van_of_sdlMN`: two node pairs with the same reading agree on
  `s > h_x` (resp. `s > h_y`), since `μ > 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The weight -/

section Weight

/-- `g_h(s) = β(s) + β(h - s)`. -/
def sdlG (h s : ℝ) : ℝ := Real.smoothTransition s + Real.smoothTransition (h - s)

/-- **The weight** `μ_h = 1/g_h`. -/
def sdlMu (h s : ℝ) : ℝ := (sdlG h s)⁻¹

variable {h : ℝ}

lemma sdlG_lb (s : ℝ) : Real.smoothTransition (h / 2) ≤ sdlG h s := by
  have n1 := Real.smoothTransition.nonneg s
  have n2 := Real.smoothTransition.nonneg (h - s)
  simp only [sdlG]
  rcases le_total (h / 2) s with hs | hs
  · have := Real.smoothTransition.monotone hs; linarith
  · have := Real.smoothTransition.monotone (show h / 2 ≤ h - s by linarith); linarith

lemma st_half_pos (hh : 0 < h) : 0 < Real.smoothTransition (h / 2) :=
  Real.smoothTransition.pos_of_pos (by linarith)

lemma sdlG_pos (hh : 0 < h) (s : ℝ) : 0 < sdlG h s :=
  lt_of_lt_of_le (st_half_pos hh) (sdlG_lb s)

lemma sdlG_le (s : ℝ) : |sdlG h s| ≤ 2 := by
  have n1 := Real.smoothTransition.nonneg s
  have n2 := Real.smoothTransition.nonneg (h - s)
  have l1 := Real.smoothTransition.le_one s
  have l2 := Real.smoothTransition.le_one (h - s)
  rw [abs_le]; simp only [sdlG]; constructor <;> linarith

lemma sdlMu_pos (hh : 0 < h) (s : ℝ) : 0 < sdlMu h s := inv_pos.2 (sdlG_pos hh s)

lemma sdlG_mul_mu (hh : 0 < h) (s : ℝ) : sdlG h s * sdlMu h s = 1 :=
  mul_inv_cancel₀ (sdlG_pos hh s).ne'

/-- **`μ_h β = 1` on `s ≥ h`**. -/
lemma sdlMu_mul_st (hh : 0 < h) {s : ℝ} (hs : h ≤ s) :
    sdlMu h s * Real.smoothTransition s = 1 := by
  have e : sdlG h s = Real.smoothTransition s := by
    simp only [sdlG, Real.smoothTransition.zero_of_nonpos (by linarith : h - s ≤ 0), add_zero]
  rw [sdlMu, e]
  exact inv_mul_cancel₀ (Real.smoothTransition.pos_of_pos (by linarith)).ne'

lemma sdlG_one {s : ℝ} (h1 : 1 ≤ s) (h2 : h ≤ s) : sdlG h s = 1 := by
  simp only [sdlG, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos (by linarith : h - s ≤ 0), add_zero]

/-- **`μ_h = 1` on `s ≥ max(1, h)`**. -/
lemma sdlMu_one {s : ℝ} (h1 : 1 ≤ s) (h2 : h ≤ s) : sdlMu h s = 1 := by
  rw [sdlMu, sdlG_one h1 h2, inv_one]

lemma sdlG_one' {s : ℝ} (h1 : s ≤ 0) (h2 : s ≤ h - 1) : sdlG h s = 1 := by
  simp only [sdlG, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ h - s), zero_add]

lemma sdlG_locConst :
    ∀ s ∉ Icc (min 0 (h - 1)) (max 1 h), ∀ᶠ y in 𝓝 s, sdlG h y = sdlG h s := by
  intro s hs
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · have h1 : s < 0 := lt_of_lt_of_le hs (min_le_left _ _)
    have h2 : s < h - 1 := lt_of_lt_of_le hs (min_le_right _ _)
    filter_upwards [Iio_mem_nhds h1, Iio_mem_nhds h2] with y hy1 hy2
    rw [sdlG_one' (le_of_lt hy1) (le_of_lt hy2), sdlG_one' h1.le h2.le]
  · have h1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have h2 : h < s := lt_of_le_of_lt (le_max_right _ _) hs
    filter_upwards [Ioi_mem_nhds h1, Ioi_mem_nhds h2] with y hy1 hy2
    rw [sdlG_one (le_of_lt hy1) (le_of_lt hy2), sdlG_one h1.le h2.le]

lemma contDiff_sdlG : ContDiff ℝ ∞ (sdlG h) :=
  (Real.smoothTransition.contDiff (n := ⊤)).add
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id))

lemma contDiff_sdlMu (hh : 0 < h) : ContDiff ℝ ∞ (sdlMu h) :=
  contDiff_sdlG.inv fun s => (sdlG_pos hh s).ne'

lemma sdlMu_abs_le (hh : 0 < h) (s : ℝ) : |sdlMu h s| ≤ (Real.smoothTransition (h / 2))⁻¹ := by
  rw [abs_of_pos (sdlMu_pos hh s), sdlMu]
  exact inv_anti₀ (st_half_pos hh) (sdlG_lb s)

lemma mult_sdlG (m : ℕ) : Mult m (sdlG h) :=
  mult_of_deriv contDiff_sdlG sdlG_le (hasCompactSupport_deriv_of_locConst sdlG_locConst) m

lemma mult_sdlMu (hh : 0 < h) (m : ℕ) : Mult m (sdlMu h) :=
  mult_of_deriv (contDiff_sdlMu hh) (sdlMu_abs_le hh)
    (hasCompactSupport_deriv_of_locConst fun s hs =>
      (sdlG_locConst (h := h) s hs).mono fun y hy => by simp only [sdlMu]; rw [hy]) m

lemma mult_sdlMuN (hh : 0 < h) (m : ℕ) : Mult m fun s => sdlMu h (-s) :=
  mult_of_deriv ((contDiff_sdlMu hh).comp contDiff_neg) (fun s => sdlMu_abs_le hh (-s))
    (hasCompactSupport_deriv_of_locConst (a := -max 1 h) (b := -min 0 (h - 1)) fun s hs => by
      have h' : -s ∉ Icc (min 0 (h - 1)) (max 1 h) := fun h2 =>
        hs ⟨by linarith [h2.2], by linarith [h2.1]⟩
      exact ((continuous_neg.tendsto s).eventually (sdlG_locConst (h := h) (-s) h')).mono
        fun y hy => by change sdlMu h (-y) = sdlMu h (-s); rw [sdlMu, sdlMu, hy]) m

end Weight

/-! ## 2. The operators -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {hx hy : ℝ} (hx0 : 0 < hx)
  (hy0 : 0 < hy)

/-- `[u⁺] ↦ [μ_{h_x} u⁺]` on `H(ℝ⁺ × S¹)`. -/
def sdlMP : ScOperator (scHalfPos δ h0 hmono) (scHalfPos δ h0 hmono) :=
  tr257_qOp δ h0 hmono (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (glue257_mulSc 3 δ h0 hmono (sdlMu hx) (mult_sdlMu hx0)) fun m _ hu =>
      van_mulHL hu (mult_sdlMu hx0 (3 + m)) fun _ hs hs' => absurd hs hs'

/-- `[u⁻] ↦ [μ_{h_y}(-·) u⁻]` on `H(ℝ⁻ × S¹)`. -/
def sdlMN : ScOperator (scHalfNeg δ h0 hmono) (scHalfNeg δ h0 hmono) :=
  tr257_qOp δ h0 hmono (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio
    (glue257_mulSc 3 δ h0 hmono (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0)) fun m _ hu =>
      van_mulHL hu (mult_sdlMuN hy0 (3 + m)) fun _ hs hs' => absurd hs hs'

/-- **The de-weighting** `(c, [u⁺], [u⁻]) ↦ (c, [μ_{h_x} u⁺], [μ_{h_y}(-·) u⁻])` on `E`. -/
def sdlM : ScOperator (scPair δ h0 hmono) (scPair δ h0 hmono) :=
  tr257_pairOp δ h0 hmono (sdlMP δ h0 hmono hx0) (sdlMN δ h0 hmono hy0)

/-- **The node pair in the coordinates of the shrunk disks**, `sdgSh ∘ sdlM`. -/
def sdlSH : ScOperator (scPair δ h0 hmono) (scPair δ h0 hmono) :=
  (sdgSh δ h0 hmono hx0.le hy0.le).comp (sdlM δ h0 hmono hx0 hy0)

lemma sdlSH_apply (x : (scPair δ h0 hmono) 0) :
    sdlSH δ h0 hmono hx0 hy0 0 x = sdgSh δ h0 hmono hx0.le hy0.le 0 (sdlM δ h0 hmono hx0 hy0 0 x) :=
  rfl

lemma sdlM_apply (c : ℝ) (u v : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) :
    sdlM δ h0 hmono hx0 hy0 0 (c, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) =
      (c, qP δ h0 hmono 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u),
        qN δ h0 hmono 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) v)) := rfl

end Ops

/-! ## 3. Reinsertion in the new coordinates -/

section Exact

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The one-sided computation**: for `c > 0`, `σ ≥ c + 1` and `u = -e` on `(0, σ + 1 - c)`,
the function `(μ_c (χ_σ (χ_0 u)(· - c) - e (β - χ_σ)))(· + c)` agrees with `u` on `s > 0`. -/
theorem sdl_exact_core {c σ e : ℝ} (hc : 0 < c) (hσ : c + 1 ≤ σ) (u : H0)
    (hC : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (σ + 1 - c) → (vl u) x = -e) :
    Van (Ioi 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH (-c) 0 (mulHL (sdlMu c) (mult_sdlMu hc (3 + 0)) (mulHL _ (mult_reinsCut σ (3 + 0))
        (shH c 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) u)) -
          e • saEP δ h0 hmono (by linarith : 0 ≤ σ) 0)) - u)) := by
  set w : H0 := mulHL _ (mult_reinsCut 0 (3 + 0)) u
  set F : H0 := mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w) -
    e • saEP δ h0 hmono (by linarith : 0 ≤ σ) 0
  set G : H0 := mulHL (sdlMu c) (mult_sdlMu hc (3 + 0)) F
  have hq := (measurePreserving_shT (-c) 0).quasiMeasurePreserving
  have hvF : (vl F) =ᵐ[cyl] fun y => reinsCut σ y.1 * (vl w) (Neck.shT c 0 y) -
      e * saEPsi σ y.1 := by
    have e1 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
      (mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w)) (e • saEP δ h0 hmono (by linarith) 0)
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w)))
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (e • saEP δ h0 hmono (by linarith) 0)),
      val_mulHL _ (mult_reinsCut σ (3 + 0)) (shH c 0 w), val_shH c 0 w,
      Lp.coeFn_smul e (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (by linarith : 0 ≤ σ) 0)),
      val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi (by linarith : 0 ≤ σ))] with y h1 h2 h3 h4 h5
    have e2 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) e
      (saEP δ h0 hmono (by linarith : 0 ≤ σ) 0)
    change (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) F) y = _
    simp only [F]
    rw [e1, h1, Pi.sub_apply, h2, h3, e2, h4, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun r => reinsCut σ y.1 * _ - e * r) h5
  have hvG : (vl G) =ᵐ[cyl] fun y => sdlMu c y.1 *
      (reinsCut σ y.1 * (vl w) (Neck.shT c 0 y) - e * saEPsi σ y.1) := by
    filter_upwards [val_mulHL (sdlMu c) (mult_sdlMu hc (3 + 0)) F, hvF] with y h1 h2
    rw [h1, h2]
  have hvG' := hq.ae_eq_comp hvG
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (shH (-c) 0 G) u
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-c) 0 G))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u), val_shH (-c) 0 G, hvG',
    val_mulHL _ (mult_reinsCut 0 (3 + 0)) u, hC, ae_snd_mem] with x x1 x2 x3 x4 x5 x6 hx
  simp only [mem_Ioi] at hx
  erw [e0, x1, Pi.sub_apply, x2]
  simp only [Function.comp] at x3
  rw [x3]
  have hs : Neck.shT c 0 (Neck.shT (-c) 0 x) = x := by
    have := shT_shT' (R := c) (ϑ := 0) x6
    rwa [neg_zero] at this
  rw [hs, x4]
  have hfst : (Neck.shT (-c) 0 x).1 = x.1 + c := by simp [Neck.shT]
  rw [hfst]
  simp only [saEPsi]
  have hμβ := sdlMu_mul_st hc (show c ≤ x.1 + c by linarith)
  by_cases h1 : σ + 1 ≤ x.1 + c
  · rw [reinsCut_one h1, reinsCut_one (by linarith : (0 : ℝ) + 1 ≤ x.1),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x.1 + c),
      sdlMu_one (by linarith) (by linarith)]
    ring
  · push Not at h1
    have hu := x5 ⟨hx, by linarith⟩
    rw [hu]
    by_cases h2 : x.1 + c ≤ σ
    · rw [reinsCut_zero h2]; linear_combination (-e) * hμβ
    · push Not at h2
      rw [reinsCut_one (by linarith : (0 : ℝ) + 1 ≤ x.1)]
      linear_combination (-e) * hμβ

/-- Multiplication by `μ_h(-·)` after the reflection is the reflection after multiplication by
`μ_h`. -/
lemma sdl_mulN_refl {h : ℝ} (hh : 0 < h) (W : H0) :
    mulHL (fun s => sdlMu h (-s)) (mult_sdlMuN hh (3 + 0)) (reflH 0 0 W) =
      reflH 0 0 (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W) := by
  apply valCLM_injective
  have hq := (measurePreserving_rfT 0 0).quasiMeasurePreserving
  have h4 := hq.ae_eq_comp (val_mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W)
  refine Lp.ext ?_
  filter_upwards [val_mulHL _ (mult_sdlMuN hh (3 + 0)) (reflH 0 0 W), val_reflH 0 0 W,
    val_reflH 0 0 (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W), h4] with x x1 x2 x3 x4
  rw [x1, x3, x2]
  simp only [Function.comp] at x4
  rw [x4]
  simp only [rfT, zero_sub]

/-- `g_h μ_h = 1`: multiplication by `g_h` undoes multiplication by `μ_h`. -/
lemma sdl_mulG_mulMu {h : ℝ} (hh : 0 < h) (W : H0) :
    mulHL (sdlG h) (mult_sdlG (3 + 0)) (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W) = W := by
  apply valCLM_injective
  refine Lp.ext ?_
  filter_upwards [val_mulHL _ (mult_sdlG (h := h) (3 + 0))
      (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W),
    val_mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W] with x x1 x2
  rw [x1, x2, ← mul_assoc, sdlG_mul_mu hh, one_mul]

/-- A function whose `μ_h`-multiple vanishes on `I × S¹` vanishes there. -/
lemma sdl_van_of_mul {h : ℝ} (hh : 0 < h) {I : Set ℝ} {W : H0}
    (hv : Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) W))) :
    Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) W) := by
  have := van_mulHL hv (mult_sdlG (h := h) (3 + 0)) (J := I) fun _ hs hs' => absurd hs hs'
  rwa [sdl_mulG_mulMu (δ := δ) (h0 := h0) (hmono := hmono) hh] at this

variable {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)

/-- **Reinserting and reading in the new coordinates gives the pair back**: for `h_x, h_y > 0`,
`σ ≥ max(h_x, h_y) + 1` and `z = (e, [u], [v])` with `u = -e` on `(0, σ + 1 - h_x)` and
`v = -e` on `(-(σ + 1 - h_y), 0)`, `sdlSH (sdgNI σ (sdgUn z)) = z`. -/
theorem sdl_exact {σ e : ℝ} (hσx : hx + 1 ≤ σ) (hσy : hy + 1 ≤ σ)
    (u v : H0) (hu : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (σ + 1 - hx) → (vl u) x = -e)
    (hv : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (-(σ + 1 - hy)) 0 → (vl v) x = -e) :
    sdlSH δ h0 hmono hx0 hy0 0 (sdgNI δ h0 hmono (by linarith : 0 ≤ σ)
      (sdgUn δ h0 hmono (hx := hx) (hy := hy) 0 (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v))) =
      (e, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) := by
  have hσ0 : 0 ≤ σ := by linarith
  rw [sdlSH_apply, sdgSh_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (LP δ h0 hmono 0).mkQ (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0))
        (mulHL _ (mult_reinsCut σ (3 + 0)) (shH hx 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) u)) -
          e • saEP δ h0 hmono hσ0 0))) = (LP δ h0 hmono 0).mkQ u
    exact (Submodule.Quotient.eq _).2 (memL.2 (sdl_exact_core hx0 hσx u hu))
  · have hr := sdg_cond_refl (δ := δ) (h0 := h0) (hmono := hmono) hv
    set W : H0 := mulHL _ (mult_reinsCut σ (3 + 0))
      (shH hy 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))) - e • saEP δ h0 hmono hσ0 0
    have e1 : mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 (reflH 0 0 (shH hy 0
        (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))))) - e • saEP δ h0 hmono hσ0 0 = W := by
      rw [reflH_reflH]
    change (LN δ h0 hmono 0).mkQ (shH hy 0 (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) (reflH 0 0 (mulHL _ (mult_reinsCut σ (3 + 0))
        (reflH 0 0 (reflH 0 0 (shH hy 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))))) -
          e • saEP δ h0 hmono hσ0 0)))) = (LN δ h0 hmono 0).mkQ v
    rw [e1, sdl_mulN_refl (δ := δ) (h0 := h0) (hmono := hmono) hy0]
    set W' : H0 := mulHL (sdlMu hy) (mult_sdlMu hy0 (3 + 0)) W
    have e2 : (shH hy 0 (reflH 0 0 W') : H0) = reflH 0 0 (shH (-hy) 0 W') := by
      rw [shH_comp_reflH, reflH_comp_shH]
      simp only [zero_add, add_zero, zero_sub, neg_neg, sub_self]
    have e3 : (reflH 0 0 (shH (-hy) 0 W') : H0) - v =
        reflH 0 0 (shH (-hy) 0 W' - reflH 0 0 v) := by
      rw [map_sub (reflH 0 0 : H0 →L[ℝ] H0) (shH (-hy) 0 W') (reflH 0 0 v), reflH_reflH]
    rw [e2]
    refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
    erw [e3]
    exact van_reflH (sdl_exact_core hy0 hσy (reflH 0 0 v) hr) 0 0 fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith

/-- **Equal readings agree on `s > h_x`**: if the `+` parts of `sdlSH` of two pairs with
representatives `x, y` agree, then `x - y` vanishes on `s > h_x`. -/
lemma sdl_van_of_sdlMP {x y : H0}
    (hw : saShP δ h0 hmono hx0.le 0 ((LP δ h0 hmono 0).mkQ
        (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) x)) =
      saShP δ h0 hmono hx0.le 0 ((LP δ h0 hmono 0).mkQ
        (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) y))) :
    Van (Ioi hx) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (x - y)) := by
  have h1 := sa_van_of_saShP hx0.le hw
  rw [← map_sub] at h1
  exact sdl_van_of_mul (δ := δ) (h0 := h0) (hmono := hmono) hx0 h1

/-- **Equal readings agree on `s > h_y`**, at the nodal point `y`. -/
lemma sdl_van_of_sdlMN {x y : H0}
    (hw : saShN δ h0 hmono hy0.le 0 ((LN δ h0 hmono 0).mkQ
        (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) (reflH 0 0 x))) =
      saShN δ h0 hmono hy0.le 0 ((LN δ h0 hmono 0).mkQ
        (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) (reflH 0 0 y)))) :
    Van (Ioi hy) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (x - y)) := by
  rw [sdl_mulN_refl (δ := δ) (h0 := h0) (hmono := hmono) hy0,
    sdl_mulN_refl (δ := δ) (h0 := h0) (hmono := hmono) hy0] at hw
  have h1 := sa_van_of_saShN hy0.le hw
  rw [← map_sub] at h1
  exact sdl_van_of_mul (δ := δ) (h0 := h0) (hmono := hmono) hy0 h1

/-- `μ_h u - u` vanishes where `μ_h = 1`. -/
lemma sdl_van_mul_sub {h : ℝ} (hh : 0 < h) {I : Set ℝ} (hI : ∀ s ∈ I, sdlMu h s = 1) (u : H0) :
    Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u - u)) := by
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u),
    val_mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u] with x x1 x2 hx
  erw [map_sub, x1, Pi.sub_apply, x2, hI _ hx, one_mul, sub_self]

/-- **For `h_x, h_y ≥ 1` the reading is the shifted pair**: `sdlSH = sdgSh`. -/
theorem sdlSH_eq_sdgSh (hx1 : 1 ≤ hx) (hy1 : 1 ≤ hy) (z : (scPair δ h0 hmono) 0) :
    sdlSH δ h0 hmono hx0 hy0 0 z = sdgSh δ h0 hmono hx0.le hy0.le 0 z := by
  obtain ⟨c, p, q⟩ := z
  obtain ⟨u, rfl⟩ : ∃ u, qP δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨v, rfl⟩ : ∃ u, qN δ h0 hmono 0 u = q := Submodule.mkQ_surjective _ q
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (LP δ h0 hmono 0).mkQ (shH (-hx) (-0) (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)) =
      (LP δ h0 hmono 0).mkQ (shH (-hx) (-0) u)
    rw [neg_zero]
    refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
    erw [(map_sub (shH (-hx) 0 : H0 →L[ℝ] H0)
      (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u) u).symm]
    exact van_shH (sdl_van_mul_sub (δ := δ) (h0 := h0) (hmono := hmono) hx0 (I := Ioi hx)
      (fun s hs => sdlMu_one
      (by simp only [mem_Ioi] at hs; linarith) (le_of_lt hs)) u) (-hx) 0 fun s hs => by
        simp only [mem_Ioi] at hs ⊢; linarith
  · change (LN δ h0 hmono 0).mkQ (shH hy (-0) (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) v)) = (LN δ h0 hmono 0).mkQ (shH hy (-0) v)
    rw [neg_zero]
    refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
    erw [(map_sub (shH hy 0 : H0 →L[ℝ] H0)
      (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) v) v).symm]
    refine van_shH (I := Iio (-hy)) ?_ hy 0 fun s hs => by
      simp only [mem_Iio] at hs ⊢; linarith
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) v))
        (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) v),
      val_mulHL _ (mult_sdlMuN hy0 (3 + 0)) v] with x x1 x2 hx
    simp only [mem_Iio] at hx
    erw [map_sub, x1, Pi.sub_apply, x2]
    rw [sdlMu_one (by linarith) (by linarith), one_mul, sub_self]

end Exact

end GWMemoir
