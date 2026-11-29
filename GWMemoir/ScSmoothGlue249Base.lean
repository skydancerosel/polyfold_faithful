import GWMemoir.ScSmoothGlue249Rank

/-!
# Theorem 2.49(2): `π_a` as `π̂_a` plus a term of rank one

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.49, p. 50.

On `E = ℝ ⊕ F` (`F = H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`) the projection
`π_a = Φ_a⁻¹ ∘ (⊕_a, 0) ∘ Φ_a` is
`π_a(c, r) = (c + [r]_a, π̂_a r - [r]_a e_a)`, `[r]_a = ½([r⁺]_{R/2} + [r⁻]_{-R/2})`,
with `e_a` the classes of the plateaus `ρ(s) F₃(β(s - R/2))`, `ρ(-s) F₄(β(s + R/2))`
(`piLvl_apply`, `eP_eq`, `eN_eq`).

* `piOp a`, `Jop a`, `Vop a`: `π_a`, `(c, r) ↦ (c, π̂_a r)` and `π_a - Jop a` as sc-operators;
  `Vop_rep`: `Vop a (c, [u], [v]) = ½([u]_{R/2} + [v]_{-R/2}) (1, -e_a)`.
* `famC_piOp`: `(a, x) ↦ π_a x` is continuous on `B_{1/2} × E_m` for every `m`, when `δ_0 > 0`
  (from the uniform bound `pi_uniform_a` and the dense set of test functions).
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Glue249

/-! ## 1. The plateaus of `e_a` -/

section Plateaus

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

lemma platD_pos : PlatD β F3 1 :=
  ⟨contDiff_F3, Or.inl rfl, fun s' h => by rw [hβ.zero_of_ge (by linarith), F3_zero]⟩

lemma platD_neg : PlatD β F4 (-1) :=
  ⟨contDiff_F4, Or.inr rfl, fun s' h => by rw [hβ.one_of_le s' (by linarith), F4_one]⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {R : ℝ} (hR2 : 2 ≤ R) (m : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

include hR2 in
/-- `e_a⁺ = [ρ(s) F₃(β(s - R/2))]`. -/
theorem eP_eq : eP δ h0 hmono hβ (R := R) m =
    qP δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R)) := by
  unfold eP
  rw [mulHL_toH]
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  have e := map_sub (valCLM (3 + m) (hdm m))
    (toH (3 + m) (hdm m) ((isTest_chiZ R).mul_s (m3 hβ R (3 + m)).smooth))
    (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R))
  unfold Van
  filter_upwards [Lp.coeFn_sub (valCLM (3 + m) (hdm m)
        (toH (3 + m) (hdm m) ((isTest_chiZ R).mul_s (m3 hβ R (3 + m)).smooth)))
      (valCLM (3 + m) (hdm m) (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R))),
    GWMemoir.Neck.val_toH (m := 3 + m) (hδ := hdm m)
      ((isTest_chiZ R).mul_s (m3 hβ R (3 + m)).smooth),
    GWMemoir.Neck.val_toH (m := 3 + m) (hδ := hdm m) (isTest_plat hβ (platD_pos hβ) R)]
    with x h1 h2 h3 hx
  erw [e, h1, Pi.sub_apply, h2, h3]
  simp only [mem_Ioi] at hx
  simp only [plat, one_mul, βa]
  rw [trCut_eq_one (by linarith), show x.1 - 1 / 2 * R = x.1 - R / 2 by ring]
  by_cases hs : x.1 ≤ R
  · rw [chiZ_one ⟨hx.le, hs⟩]; ring
  · rw [hβ.zero_of_ge (by linarith), F3_zero]; ring

include hR2 in
/-- `e_a⁻ = [ρ(-s) F₄(β(s + R/2))]`. -/
theorem eN_eq (ϑ : ℝ) : eN δ h0 hmono hβ (R := R) ϑ m =
    qN δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R)) := by
  unfold eN
  rw [mulHL_toH, shH_toH]
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  have e := map_sub (valCLM (3 + m) (hdm m))
    (toH (3 + m) (hdm m)
      (((isTest_chiZ R).mul_s (m4 hβ R (3 + m)).smooth).add_const (-(-R), -(-ϑ))))
    (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R))
  unfold Van
  filter_upwards [Lp.coeFn_sub (valCLM (3 + m) (hdm m)
        (toH (3 + m) (hdm m)
          (((isTest_chiZ R).mul_s (m4 hβ R (3 + m)).smooth).add_const (-(-R), -(-ϑ)))))
      (valCLM (3 + m) (hdm m) (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R))),
    GWMemoir.Neck.val_toH (m := 3 + m) (hδ := hdm m)
      (((isTest_chiZ R).mul_s (m4 hβ R (3 + m)).smooth).add_const (-(-R), -(-ϑ))),
    GWMemoir.Neck.val_toH (m := 3 + m) (hδ := hdm m) (isTest_plat hβ (platD_neg hβ) R)]
    with x h1 h2 h3 hx
  erw [e, h1, Pi.sub_apply, h2, h3]
  simp only [mem_Iio] at hx
  simp only [plat, βa, Prod.fst_add, neg_neg, neg_mul, one_mul]
  rw [trCut_eq_one (by linarith), show x.1 + R - R / 2 = x.1 - -1 / 2 * R by ring]
  by_cases hs : 0 ≤ x.1 + R
  · rw [chiZ_one ⟨hs, by linarith⟩]; ring
  · rw [hβ.one_of_le _ (by linarith), F4_one]; ring

end Plateaus

/-! ## 2. The formula for `π_a` -/

section Formula

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

/-- `[r]_a = ½([r⁺]_{R/2} + [r⁻]_{-R/2})` on `F_m`. -/
def trA : (scFHat 3 δ h0 hmono) m →L[ℝ] ℝ :=
  (TP δ h0 hmono hR2 m).comp (ContinuousLinearMap.fst ℝ _ _) +
    (TN δ h0 hmono hR2 m).comp (ContinuousLinearMap.snd ℝ _ _)

lemma piHatLvl_apply (p : (scHalfPos δ h0 hmono) m) (q : (scHalfNeg δ h0 hmono) m) :
    piHatLvl 3 δ h0 hmono hβ hR2 ϑ m (p, q) =
      (PP δ h0 hmono hβ hR2 m (AP δ h0 hmono hβ m p + AN δ h0 hmono hβ ϑ m q),
        PN δ h0 hmono hβ hR2 ϑ m (AP δ h0 hmono hβ m p + AN δ h0 hmono hβ ϑ m q)) := by
  change (PPh 3 δ h0 hmono hβ hR2 m (APh 3 δ h0 hmono hβ m p + ANh 3 δ h0 hmono hβ ϑ m q) -
      WPh 3 δ h0 hmono hβ (R := R) m 0,
    PNh 3 δ h0 hmono hβ hR2 ϑ m (APh 3 δ h0 hmono hβ m p + ANh 3 δ h0 hmono hβ ϑ m q) +
      WNh 3 δ h0 hmono hβ (R := R) ϑ m 0) = _
  rw [map_zero, map_zero, sub_zero, add_zero]
  rfl

/-- `[⊕_a(c, r)]_{R/2} = c + [r]_a`. -/
lemma TZ_glue (c : ℝ) (p : (scHalfPos δ h0 hmono) m) (q : (scHalfNeg δ h0 hmono) m) :
    TZ δ h0 hmono hR2 m (c • gZ δ h0 hmono (R := R) m + AP δ h0 hmono hβ m p +
      AN δ h0 hmono hβ ϑ m q) = c + trA δ h0 hmono hR2 m (p, q) := by
  obtain ⟨a, rfl⟩ : ∃ a, qP δ h0 hmono m a = p := Submodule.mkQ_surjective _ p
  obtain ⟨b, rfl⟩ : ∃ b, qN δ h0 hmono m b = q := Submodule.mkQ_surjective _ q
  change trH (hm3 m) (R / 2) (c • toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R) +
      mulHL _ (m1 hβ R (3 + m)) a + mulHL _ (m2 hβ R (3 + m)) (shH R ϑ b)) =
    c + ((1 / 2 : ℝ) • trH (hm3 m) (R / 2) a + (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) b)
  rw [map_add, map_add, map_smul, trH_mulHL, trH_mulHL, trH_shH,
    trH_chi (h0 := h0) (hmono := hmono) hβ hR2 m, βa_half' hβ hR2,
    show R / 2 - R = -(R / 2) by ring, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The formula for `π_a`**: `π_a(c, r) = (c + [r]_a, π̂_a r - [r]_a e_a)`. -/
theorem piLvl_apply (c : ℝ) (p : (scHalfPos δ h0 hmono) m) (q : (scHalfNeg δ h0 hmono) m) :
    piLvl δ h0 hmono hβ hR2 ϑ m (c, p, q) =
      (c + trA δ h0 hmono hR2 m (p, q),
        PP δ h0 hmono hβ hR2 m (AP δ h0 hmono hβ m p + AN δ h0 hmono hβ ϑ m q) -
          trA δ h0 hmono hR2 m (p, q) • eP δ h0 hmono hβ (R := R) m,
        PN δ h0 hmono hβ hR2 ϑ m (AP δ h0 hmono hβ m p + AN δ h0 hmono hβ ϑ m q) -
          trA δ h0 hmono hR2 m (p, q) • eN δ h0 hmono hβ (R := R) ϑ m) := by
  change Psi δ h0 hmono hβ hR2 ϑ m (c • gZ δ h0 hmono (R := R) m + AP δ h0 hmono hβ m p +
    AN δ h0 hmono hβ ϑ m q, (0 : ℝ), 0) = _
  rw [psi_apply, sub_zero, TZ_glue, map_zero, map_zero, sub_zero, add_zero,
    map_add, map_add, map_smul, map_add, map_add, map_smul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change c • eP δ h0 hmono hβ (R := R) m + _ + _ - _ = _
    simp only [map_add]
    module
  · change c • eN δ h0 hmono hβ (R := R) ϑ m + _ + _ - _ = _
    simp only [map_add]
    module

/-- `π_a` commutes with the inclusions. -/
theorem piLvl_incl (x : (scPair δ h0 hmono) (m + 1)) :
    (scPair δ h0 hmono).incl m (piLvl δ h0 hmono hβ hR2 ϑ (m + 1) x) =
      piLvl δ h0 hmono hβ hR2 ϑ m ((scPair δ h0 hmono).incl m x) := by
  apply (gluingScIso δ h0 hmono hβ hR2 ϑ m).injective
  change Phi δ h0 hmono hβ hR2 ϑ m _ = Phi δ h0 hmono hβ hR2 ϑ m _
  rw [← phi_incl, phi_piLvl, phi_piLvl, ← phi_incl]
  exact Prod.ext rfl (map_zero ((scCylC δ h0 hmono).incl m))

end Formula

/-! ## 3. The operators `π_a`, `Jop a`, `Vop a` -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- `π_a` as an sc-operator `E → E` (`π_a = id` for `a = 0` and for `|a| ≥ 1/2`). -/
def piOp (a : ℂ) : ScOperator Ep Ep where
  lvl m := if h : a ≠ 0 ∧ ‖a‖ < 1 / 2 then
      piLvl δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
    else ContinuousLinearMap.id ℝ _
  incl_comm m x := by
    split_ifs with h
    · exact piLvl_incl δ h0 hmono hβ _ _ m x
    · rfl

/-- `(c, r) ↦ (c, π̂_a r)`. -/
def Jop (a : ℂ) : ScOperator Ep Ep :=
  (inlSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp (fstSc _ _) +
    (inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp
      ((piHatOp 3 δ h0 hmono hβ a).comp (sndSc _ _))

/-- The term of rank one, `π_a - Jop a`. -/
def Vop (a : ℂ) : ScOperator Ep Ep := piOp δ h0 hmono hβ a + smulSc (-1) (Jop δ h0 hmono hβ a)

/-- The vector `(1, -e_a)`, in terms of the plateaus. -/
def eVec (R : ℝ) (m : ℕ) : Ep m :=
  ((1 : ℝ), -qP δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R)),
    -qN δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R)))

lemma Jop_apply (a : ℂ) (m : ℕ) (c : ℝ) (r : (scFHat 3 δ h0 hmono) m) :
    Jop δ h0 hmono hβ a m (c, r) = (c, piHatT 3 δ h0 hmono hβ m a r) := by
  change ((c, 0) : ℝ × (scFHat 3 δ h0 hmono) m) + (0, piHatT 3 δ h0 hmono hβ m a r) = _
  simp

lemma piOp_of_not {a : ℂ} (h : ¬(a ≠ 0 ∧ ‖a‖ < 1 / 2)) (m : ℕ) (x : Ep m) :
    piOp δ h0 hmono hβ a m x = x := by
  simp only [piOp, dif_neg h]; rfl

lemma piOp_of_mem {a : ℂ} (h : a ≠ 0 ∧ ‖a‖ < 1 / 2) (m : ℕ) (x : Ep m) :
    piOp δ h0 hmono hβ a m x =
      piLvl δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m x := by
  simp only [piOp, dif_pos h]

lemma Vop_of_not {a : ℂ} (h : ¬(a ≠ 0 ∧ ‖a‖ < 1 / 2)) (m : ℕ) (x : Ep m) :
    Vop δ h0 hmono hβ a m x = 0 := by
  obtain ⟨c, r⟩ := x
  change piOp δ h0 hmono hβ a m (c, r) + (-1 : ℝ) • Jop δ h0 hmono hβ a m (c, r) = 0
  erw [piOp_of_not δ h0 hmono hβ h, Jop_apply]
  have : piHatT 3 δ h0 hmono hβ m a r = r := by
    unfold piHatT; rw [dif_neg h]; rfl
  erw [this]
  exact Prod.ext (by change c + -1 * c = 0; ring)
    (by change r + (-1 : ℝ) • r = 0; rw [neg_one_smul, add_neg_cancel])

/-- **The term of rank one** on representatives: for `0 < |a| < 1/2`,
`Vop a (c, [u], [v]) = ½([u]_{R/2} + [v]_{-R/2}) (1, -e_a)`. -/
theorem Vop_rep {a : ℂ} (h : a ≠ 0 ∧ ‖a‖ < 1 / 2) (m : ℕ) (c : ℝ) (u v : H (3 + m) (hdm m)) :
    Vop δ h0 hmono hβ a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
      ((1 / 2 : ℝ) * trH (hm3 m) (glLength a / 2) u +
        (1 / 2 : ℝ) * trH (hm3 m) (-(glLength a / 2)) v) • eVec δ h0 hmono hβ (glLength a) m := by
  have hR2 := two_le_glLength h.1 h.2
  change piOp δ h0 hmono hβ a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) +
    (-1 : ℝ) • Jop δ h0 hmono hβ a m (c, (qP δ h0 hmono m u, qN δ h0 hmono m v)) = _
  erw [piOp_of_mem δ h0 hmono hβ h, Jop_apply, piLvl_apply]
  have hpi : piHatT 3 δ h0 hmono hβ m a (qP δ h0 hmono m u, qN δ h0 hmono m v) =
      piHatLvl 3 δ h0 hmono hβ hR2 (glTwist a) m (qP δ h0 hmono m u, qN δ h0 hmono m v) := by
    unfold piHatT; rw [dif_pos h]
  have htr : trA δ h0 hmono hR2 m (qP δ h0 hmono m u, qN δ h0 hmono m v) =
      (1 / 2 : ℝ) * trH (hm3 m) (glLength a / 2) u +
        (1 / 2 : ℝ) * trH (hm3 m) (-(glLength a / 2)) v := rfl
  erw [hpi, piHatLvl_apply, htr, eP_eq hβ δ h0 hmono hR2, eN_eq hβ δ h0 hmono hR2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change c + _ + (-1 : ℝ) * c = _ * (1 : ℝ)
    ring
  · change _ - _ + (-1 : ℝ) • _ = _ • -_
    module
  · change _ - _ + (-1 : ℝ) • _ = _ • -_
    module

end Ops

/-! ## 4. Continuity of `(a, x) ↦ π_a x` -/

section Cont

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma piOp_eq (a : ℂ) (m : ℕ) (x : Ep m) :
    piOp δ h0 hmono hβ a m x = Jop δ h0 hmono hβ a m x + Vop δ h0 hmono hβ a m x := by
  change _ = Jop δ h0 hmono hβ a m x +
    (piOp δ h0 hmono hβ a m x + (-1 : ℝ) • Jop δ h0 hmono hβ a m x)
  rw [neg_one_smul]; abel

/-- The uniform bound on `π_a`, for `δ_m > 0`. -/
lemma piOp_bound (m : ℕ) (hd : 0 < δ m) : ∃ C, ∀ a, ‖piOp δ h0 hmono hβ a m‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := pi_uniform_a (h0 := h0) (hmono := hmono) hβ m hd
  refine ⟨max C 1, fun a => ?_⟩
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [piOp_of_mem δ h0 hmono hβ h]
    exact (hb h.1 h.2 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [piOp_of_not δ h0 hmono hβ h]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)

/-- `R ↦ (1, -e_R)` is continuous for `R > 2`. -/
lemma continuousAt_eVec (m : ℕ) {R₀ : ℝ} (hR₀ : 2 < R₀) :
    ContinuousAt (fun R => eVec δ h0 hmono hβ R m) R₀ := by
  have hP := (hasDerivAt_plat (n := 3 + m) (hd := hdm m) hβ (platD_pos hβ) hR₀).continuousAt
  have hN := (hasDerivAt_plat (n := 3 + m) (hd := hdm m) hβ (platD_neg hβ) hR₀).continuousAt
  have hP' : ContinuousAt (fun R => -qP δ h0 hmono m
      (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R))) R₀ :=
    ((qP δ h0 hmono m).continuous.continuousAt.comp hP).neg
  have hN' : ContinuousAt (fun R => -qN δ h0 hmono m
      (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R))) R₀ :=
    ((qN δ h0 hmono m).continuous.continuousAt.comp hN).neg
  exact continuousAt_const.prodMk (hP'.prodMk hN')

lemma Jop_continuousAt_ne {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) (m : ℕ) (x : Ep m) :
    ContinuousAt (fun a => Jop δ h0 hmono hβ a m x) a₀ := by
  obtain ⟨c, r⟩ := x
  have e : (fun a => Jop δ h0 hmono hβ a m (c, r)) =
      fun a => ((c, piHatT 3 δ h0 hmono hβ m a r) : ℝ × (scFHat 3 δ h0 hmono) m) :=
    funext fun a => Jop_apply δ h0 hmono hβ a m c r
  rw [e]
  exact continuousAt_const.prodMk (continuousAt_piHatT_ne 3 δ h0 hmono hβ m ha₀ ha r)

lemma Vop_continuousAt_ne {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) (m : ℕ) (c : ℝ)
    (u v : H (3 + m) (hdm m)) :
    ContinuousAt (fun a => Vop δ h0 hmono hβ a m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)) a₀ := by
  have hR := continuousAt_glLength ha₀
  have hR4 : 2 < glLength a₀ := by linarith [four_lt_glLength ha₀ ha]
  have hs : ∀ ε : ℝ, ContinuousAt (fun a : ℂ => ε * (glLength a / 2)) a₀ := fun ε =>
    continuousAt_const.mul (hR.div_const 2)
  have htr : ∀ (ε : ℝ) (w : H (3 + m) (hdm m)),
      ContinuousAt (fun a => trH (hm3 m) (ε * (glLength a / 2)) w) a₀ := by
    intro ε w
    have hpair := (hs ε).prodMk (continuousAt_const (y := w))
    have hc := continuous_trH_joint (k := 3 + m) (d := δ m) (hd := hdm m) (hm3 m)
    have := hc.continuousAt.comp hpair
    rw [Function.comp_def] at this
    exact this
  have h1 : ContinuousAt (fun a => trH (hm3 m) (glLength a / 2) u) a₀ := by
    simpa only [one_mul] using htr 1 u
  have h2 : ContinuousAt (fun a => trH (hm3 m) (-(glLength a / 2)) v) a₀ := by
    simpa only [neg_one_mul] using htr (-1) v
  have hE : ContinuousAt (fun a => eVec δ h0 hmono hβ (glLength a) m) a₀ :=
    (continuousAt_eVec δ h0 hmono hβ m hR4).comp hR
  have hF : ContinuousAt (fun a => ((1 / 2 : ℝ) * trH (hm3 m) (glLength a / 2) u +
      (1 / 2 : ℝ) * trH (hm3 m) (-(glLength a / 2)) v) • eVec δ h0 hmono hβ (glLength a) m) a₀ :=
    ((continuousAt_const.mul h1).add (continuousAt_const.mul h2)).smul hE
  have hU : ∀ᶠ a in 𝓝 a₀, a ≠ 0 ∧ ‖a‖ < 1 / 2 :=
    (isOpen_ne.and (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ha₀, ha⟩
  refine hF.congr ?_
  filter_upwards [hU] with a h
  exact (Vop_rep δ h0 hmono hβ h m c u v).symm

/-- On a test function, the trace `[u]_σ` vanishes for `|σ|` beyond its support. -/
lemma trH_toH_far (m : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {S : ℝ}
    (hS : ∀ s t, S < |s| → φ (s, t) = 0) {σ : ℝ} (hσ : S < |σ|) :
    trH (hm3 m) σ (toH (3 + m) (hdm m) hφ) = 0 := by
  rw [trH_toH]
  have : ∀ t, φ (σ, t) = 0 := fun t => hS σ t hσ
  simp [this]

/-- At `a = 0`, on pairs of test functions `π_a x = x` for `a` near `0`. -/
lemma piOp_continuousAt_zero (m : ℕ) (c : ℝ) {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ)
    (hψ : IsTest ψ) :
    ContinuousAt (fun a => piOp δ h0 hmono hβ a m
      (c, qP δ h0 hmono m (toH (3 + m) (hdm m) hφ),
        qN δ h0 hmono m (toH (3 + m) (hdm m) hψ))) 0 := by
  have hr : ((qP δ h0 hmono m (toH (3 + m) (hdm m) hφ),
      qN δ h0 hmono m (toH (3 + m) (hdm m) hψ)) : (scFHat 3 δ h0 hmono) m) ∈
        testPairs 3 δ h0 hmono m :=
    ⟨⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩⟩
  have hJ : ContinuousAt (fun a => Jop δ h0 hmono hβ a m
      (c, qP δ h0 hmono m (toH (3 + m) (hdm m) hφ),
        qN δ h0 hmono m (toH (3 + m) (hdm m) hψ))) 0 := by
    have e : (fun a => Jop δ h0 hmono hβ a m (c, qP δ h0 hmono m (toH (3 + m) (hdm m) hφ),
        qN δ h0 hmono m (toH (3 + m) (hdm m) hψ))) =
        fun a => ((c, piHatT 3 δ h0 hmono hβ m a (qP δ h0 hmono m (toH (3 + m) (hdm m) hφ),
          qN δ h0 hmono m (toH (3 + m) (hdm m) hψ))) : ℝ × (scFHat 3 δ h0 hmono) m) :=
      funext fun a => Jop_apply δ h0 hmono hβ a m c _
    rw [e]
    exact continuousAt_const.prodMk (continuousAt_piHatT_zero 3 δ h0 hmono hβ m hr)
  obtain ⟨S1, hS1⟩ := hφ.bddSupp
  obtain ⟨S2, hS2⟩ := hψ.bddSupp
  refine hJ.congr ?_
  filter_upwards [eventually_le_glLength (2 * (|S1| + |S2|) + 2),
    Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha hb
  rw [Metric.mem_ball, dist_zero_right] at hb
  erw [piOp_eq δ h0 hmono hβ a m]
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · have hR := ha h.1
    have hpos : 0 ≤ glLength a / 2 := by linarith [abs_nonneg S1, abs_nonneg S2]
    have e1 : S1 < |glLength a / 2| := by
      rw [abs_of_nonneg hpos]; linarith [le_abs_self S1, abs_nonneg S2]
    have e2 : S2 < |-(glLength a / 2)| := by
      rw [abs_neg, abs_of_nonneg hpos]; linarith [le_abs_self S2, abs_nonneg S1]
    have hV := Vop_rep δ h0 hmono hβ h m c (toH (3 + m) (hdm m) hφ) (toH (3 + m) (hdm m) hψ)
    rw [trH_toH_far δ h0 hmono m hφ hS1 e1, trH_toH_far δ h0 hmono m hψ hS2 e2] at hV
    erw [hV]
    simp
  · erw [Vop_of_not δ h0 hmono hβ h m _, add_zero]

/-- **Continuity of `(a, x) ↦ π_a x`** on `B_{1/2} × E_m`, for `δ_m > 0`. -/
theorem continuousAt_piOp (m : ℕ) (hd : 0 < δ m) {a₀ : ℂ} (ha : ‖a₀‖ < 1 / 2) (x₀ : Ep m) :
    ContinuousAt (fun q : ℂ × Ep m => piOp δ h0 hmono hβ q.1 m q.2) (a₀, x₀) := by
  obtain ⟨C, hC⟩ := piOp_bound δ h0 hmono hβ m hd
  by_cases h : a₀ = 0
  · subst h
    refine continuousAt_apply_of_dense (fun a => piOp δ h0 hmono hβ a m)
      (Eventually.of_forall hC) ((dense_univ (X := ℝ)).prod (dense_testPairs 3 δ h0 hmono m))
      (fun x hx => ?_) x₀
    obtain ⟨c, p, q⟩ := x
    obtain ⟨-, ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩⟩ := hx
    exact piOp_continuousAt_zero δ h0 hmono hβ m c hφ hψ
  · refine continuousAt_apply_of_dense (fun a => piOp δ h0 hmono hβ a m)
      (Eventually.of_forall hC) dense_univ (fun x _ => ?_) x₀
    have e : (fun a => piOp δ h0 hmono hβ a m x) =
        fun a => Jop δ h0 hmono hβ a m x + Vop δ h0 hmono hβ a m x :=
      funext fun a => piOp_eq δ h0 hmono hβ a m x
    rw [e]
    refine (Jop_continuousAt_ne δ h0 hmono hβ h ha m x).add ?_
    obtain ⟨c, p, q⟩ := x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact Vop_continuousAt_ne δ h0 hmono hβ h ha m c u v

end Cont

/-! ## 5. The families `π`, `Jop`, `Vop` -/

section Fam

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Ep" => scPair δ h0 hmono
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- `π` is a continuous family on `B_{1/2}`, for `δ_0 > 0`. -/
theorem famC_piOp (hδ : 0 < δ 0) : FamC (B2) (piOp δ h0 hmono hβ) := fun m p hp =>
  (continuousAt_piOp δ h0 hmono hβ m (lt_of_lt_of_le hδ (hmono.monotone (Nat.zero_le m)))
    (a₀ := p.1) hp.1 p.2).continuousWithinAt

/-- `Jop` is in the class `IsScFam n`. -/
theorem isScFam_Jop (n : ℕ) : IsScFam n ℂ Ep Ep (B2) (Jop δ h0 hmono hβ) :=
  (isScFam_const n _ _).add ((isScFam_piHatOp 3 δ h0 hmono hβ n).sandwich _ _)

/-- `Vop = π - Jop` is a continuous family on `B_{1/2}`, for `δ_0 > 0`. -/
theorem famC_Vop (hδ : 0 < δ 0) : FamC (B2) (Vop δ h0 hmono hβ) := fun m =>
  (famC_piOp δ h0 hmono hβ hδ m).add
    (((isScFam_Jop δ h0 hmono hβ 0).famC m).const_smul (-1 : ℝ))

/-- `Jop + Vop = π`. -/
lemma Jop_add_Vop (a : ℂ) : Jop δ h0 hmono hβ a + Vop δ h0 hmono hβ a = piOp δ h0 hmono hβ a :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun x => by
    change Jop δ h0 hmono hβ a 0 x + (piOp δ h0 hmono hβ a 0 x +
      (-1 : ℝ) • Jop δ h0 hmono hβ a 0 x) = _
    rw [neg_one_smul]; abel)

end Fam

end Glue249

end GWMemoir.Neck
