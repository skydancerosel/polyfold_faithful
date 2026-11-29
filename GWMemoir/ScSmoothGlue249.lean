import GWMemoir.ScSmoothGlue249Base

/-!
# Theorem 2.49(2): `(a, h) ↦ π_a h` is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.49, p. 50:
the map `π : B_{1/2} ⊕ E → E`, `(a, h) ↦ π_a h`, is sc-smooth, where
`E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` (pairs with a common asymptotic
constant) and the gluing profile is the exponential one.  The weights are those of the memoir,
`0 < δ_0 < δ_1 < ⋯` (p. 49).

The proof follows the one of Theorem 2.50(2).  We write `π_a = Jop a + Vop a`, where
`Jop a (c, r) = (c, π̂_a r)` is in the class `IsScFam n` by Theorem 2.50(2), and `Vop a` has rank
one: on representatives `(c, u, v)`,
`Vop a (c, [u], [v]) = ½([u]_{R/2} + [v]_{-R/2}) (1, -e_a)`
(`Vop_rep`).  On the shifted level this is a sum of six rank-one families `rkFam`, with the
traces taken in the weight `δ_{m+1}` after the loss of one Sobolev order (`lossSc`); their
derivatives in `a` are the families `rkDerL`, again in the class.  The level-`0` continuity of
`Vop` comes from that of `π` (`famC_piOp`).  Descent along the level-wise surjective
`Qrep : ℝ ⊕ H ⊕ H → E` gives `Vop`, hence `π`, in the class `IsScFam n` for every `n`.

* `isScFam_piOp`: `π` is in the class `IsScFam n` for every `n`, when `δ_0 > 0`.
* `isScSmooth_piSc`: `π` is sc-smooth on `B_{1/2} ⊕ E`, for every cut-off `β`, when `δ_0 > 0`.
* `memoir_theorem_2_49_two`: `MemoirTheorem249Two` holds when `δ_0 > 0`.

The statement `MemoirTheorem249Two` allows `δ_0 = 0`.  The uniform bound on `π_a` used here
(`pi_uniform_a`) needs `δ_m > 0`: for `δ_0 = 0` the plateau vectors `e_a` have `H^{3,0}`-norm of
order `R^{1/2}`, and we do not obtain the level-`0` continuity at `a = 0`.  The memoir assumes
`0 < δ_0` (p. 49), and we keep that hypothesis.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Glue249

/-! ## 1. Representatives and the loss of one Sobolev order -/

section Rep

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "hdu" m => δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m

/-- The representatives `ℝ ⊕ H^{3+m,δ_m} ⊕ H^{3+m,δ_m}`. -/
abbrev Erep : ScBanach := (ScBanach.const ℝ).prod (Xr 3 δ h0 hmono)

/-- `(c, u, v) ↦ (c, [u], [v])`. -/
def Qrep : ScOperator (Erep δ h0 hmono) Ep :=
  (inlSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp (fstSc _ _) +
    (inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp
      ((qSc 3 δ h0 hmono).comp (sndSc _ _))

lemma Qrep_apply (m : ℕ) (c : ℝ) (x : (Xr 3 δ h0 hmono) m) :
    Qrep δ h0 hmono m (c, x) = (c, qSc 3 δ h0 hmono m x) := by
  change ((c, 0) : ℝ × (scFHat 3 δ h0 hmono) m) + (0, qSc 3 δ h0 hmono m x) = _
  simp

lemma Qrep_surjective (m : ℕ) : Function.Surjective (Qrep δ h0 hmono m) := by
  rintro ⟨c, r⟩
  obtain ⟨x, rfl⟩ := qSc_surjective 3 δ h0 hmono m r
  exact ⟨(c, x), Qrep_apply δ h0 hmono m c x⟩

/-- The inclusion `H^{k+m+1,δ_{m+1}} → H^{k+m,δ_{m+1}}`, losing one Sobolev order. -/
def lossSc (k : ℕ) : ScOperator (Zs δ h0 hmono k).shift (Ws δ h0 hmono k) :=
  ofValShSc (fun m => inclH (hdu m) (hdm (m + 1)) (by omega) le_rfl) fun _ _ _ h => h

/-- The component `u` of `(c, u, v)`. -/
def prU : ScOperator (Erep δ h0 hmono) (Zs δ h0 hmono 3) :=
  (fstSc _ _).comp (sndSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono))

/-- The component `v` of `(c, u, v)`. -/
def prV : ScOperator (Erep δ h0 hmono) (Zs δ h0 hmono 3) :=
  (sndSc _ _).comp (sndSc (ScBanach.const ℝ) (Xr 3 δ h0 hmono))

/-- `(c, z) ↦ (c, 0)`. -/
def L1 : ScOperator (VSc δ h0 hmono 3) Ep :=
  (inlSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp (fstSc _ _)

/-- `(c, z) ↦ (0, -[z], 0)`. -/
def LP : ScOperator (VSc δ h0 hmono 3) Ep :=
  smulSc (-1) ((inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp
    ((ePo 3 δ h0 hmono).comp (sndSc _ _)))

/-- `(c, z) ↦ (0, 0, -[z])`. -/
def LN : ScOperator (VSc δ h0 hmono 3) Ep :=
  smulSc (-1) ((inrSc (ScBanach.const ℝ) (scFHat 3 δ h0 hmono)).comp
    ((eNo 3 δ h0 hmono).comp (sndSc _ _)))

variable {δ h0 hmono} {β : ℝ → ℝ}

/-- The rank-one term `x ↦ [R x]_{εR/2} · L(v_R)` on `Erep¹`, with `k = k' = 3`. -/
def mkT (ε : ℝ) (hε : |ε| = 1) (R : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3))
    (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) :
    RkD δ h0 hmono (β := β) (Erep δ h0 hmono).shift Ep :=
  ⟨ε, hε, 3, by norm_num, R, v, 3, L⟩

lemma mkT_tr (ε : ℝ) (hε : |ε| = 1) (R : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3))
    (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) (σ : ℝ) (m : ℕ)
    (ξ : (Erep δ h0 hmono) (m + 1)) :
    (mkT ε hε R v L).tr σ m ξ = trH (hk_m (by norm_num : 1 ≤ 3) m) σ (R m ξ) := rfl

lemma tr_lossU (m : ℕ) (σ : ℝ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    trH (hk_m (by norm_num : 1 ≤ 3) m) σ
        (((lossSc δ h0 hmono 3).comp (prU δ h0 hmono).shift) m ξ) =
      trH (hm3 m) σ ((Zs δ h0 hmono 3).incl m ξ.2.1) :=
  trH_eq_of_val _ _ σ rfl

lemma tr_lossV (m : ℕ) (σ : ℝ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    trH (hk_m (by norm_num : 1 ≤ 3) m) σ
        (((lossSc δ h0 hmono 3).comp (prV δ h0 hmono).shift) m ξ) =
      trH (hm3 m) σ ((Zs δ h0 hmono 3).incl m ξ.2.2) :=
  trH_eq_of_val _ _ σ rfl

end Rep

/-! ## 2. The term of rank one as six rank-one families -/

section Six

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

lemma abs_one' : |(1 : ℝ)| = 1 := abs_one
lemma abs_neg_one' : |(-1 : ℝ)| = 1 := by norm_num

/-- The trace operator of the `u`-terms. -/
abbrev RU : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3) :=
  (lossSc δ h0 hmono 3).comp (prU δ h0 hmono).shift

/-- The trace operator of the `v`-terms. -/
abbrev RV : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3) :=
  (lossSc δ h0 hmono 3).comp (prV δ h0 hmono).shift

/-- Its derivative in `R` (for the `u`-terms). -/
abbrev RU' : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3) :=
  (dsW δ h0 hmono 3).comp (prU δ h0 hmono).shift

/-- Its derivative in `R` (for the `v`-terms). -/
abbrev RV' : ScOperator (Erep δ h0 hmono).shift (Ws δ h0 hmono 3) :=
  (dsW δ h0 hmono 3).comp (prV δ h0 hmono).shift

/-- The six terms. -/
def tU1 := mkT (β := β) 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono)) .one
  (L1 δ h0 hmono)
def tUP := mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono))
  (.plat F3 1 (platD_pos hβ)) (LP δ h0 hmono)
def tUN := mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono))
  (.plat F4 (-1) (platD_neg hβ)) (LN δ h0 hmono)
def tV1 := mkT (β := β) (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono)) .one
  (L1 δ h0 hmono)
def tVP := mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono))
  (.plat F3 1 (platD_pos hβ)) (LP δ h0 hmono)
def tVN := mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono))
  (.plat F4 (-1) (platD_neg hβ)) (LN δ h0 hmono)

/-- The constant coefficient `½`. -/
abbrev gh : ℂ → ℝ := fun _ => 1 / 2

local notation "rk" t => rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh t

/-- The three vectors add up to `(1, -e_R)`. -/
lemma vec_sum (R : ℝ) (m : ℕ) :
    L1 δ h0 hmono m (vecL hβ (VecD.one) 3 R m) +
      LP δ h0 hmono m (vecL hβ (.plat F3 1 (platD_pos hβ)) 3 R m) +
        LN δ h0 hmono m (vecL hβ (.plat F4 (-1) (platD_neg hβ)) 3 R m) =
      eVec δ h0 hmono hβ R m := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (1 : ℝ) + (-1 : ℝ) * 0 + (-1 : ℝ) * 0 = 1
    ring
  · change (0 : (scHalfPos δ h0 hmono) m) + (-1 : ℝ) • qP δ h0 hmono m
        (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R)) + (-1 : ℝ) • 0 =
      -qP δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_pos hβ) R))
    simp
  · change (0 : (scHalfNeg δ h0 hmono) m) + (-1 : ℝ) • 0 + (-1 : ℝ) • qN δ h0 hmono m
        (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R)) =
      -qN δ h0 hmono m (toH (3 + m) (hdm m) (isTest_plat hβ (platD_neg hβ) R))
    simp

lemma rk_U (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) {a : ℂ}
    (hΩ : a ∈ omg (ContinuousLinearMap.id ℝ ℂ)) (m : ℕ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    (rk (mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono)) v L)) a m ξ =
      (1 / 2 : ℝ) • (trH (hm3 m) (glLength a / 2) ((Zs δ h0 hmono 3).incl m ξ.2.1) •
        L m (vecL hβ v 3 (glLength a) m)) := by
  rw [rkFam_of_mem hβ _ hΩ]
  have e : (1 : ℝ) * glLength a / 2 = glLength a / 2 := by ring
  change (1 / 2 : ℝ) • (trH (hk_m (by norm_num : 1 ≤ 3) m) ((1 : ℝ) * glLength a / 2)
      ((RU (δ := δ) (h0 := h0) (hmono := hmono)) m ξ) • L m (vecL hβ v 3 (glLength a) m)) = _
  rw [e, tr_lossU]

lemma rk_V (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) {a : ℂ}
    (hΩ : a ∈ omg (ContinuousLinearMap.id ℝ ℂ)) (m : ℕ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    (rk (mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono)) v L)) a m ξ =
      (1 / 2 : ℝ) • (trH (hm3 m) (-(glLength a / 2)) ((Zs δ h0 hmono 3).incl m ξ.2.2) •
        L m (vecL hβ v 3 (glLength a) m)) := by
  rw [rkFam_of_mem hβ _ hΩ]
  have e : (-1 : ℝ) * glLength a / 2 = -(glLength a / 2) := by ring
  change (1 / 2 : ℝ) • (trH (hk_m (by norm_num : 1 ≤ 3) m) ((-1 : ℝ) * glLength a / 2)
      ((RV (δ := δ) (h0 := h0) (hmono := hmono)) m ξ) • L m (vecL hβ v 3 (glLength a) m)) = _
  rw [e, tr_lossV]

/-- **`Vop` on the shifted level is the sum of six rank-one families.** -/
theorem Vop_incl (a : ℂ) (m : ℕ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    Vop δ h0 hmono hβ a m (Qrep δ h0 hmono m ((Erep δ h0 hmono).incl m ξ)) =
      (rk tU1) a m ξ + (rk (tUP hβ)) a m ξ + (rk (tUN hβ)) a m ξ + (rk tV1) a m ξ +
        (rk (tVP hβ)) a m ξ + (rk (tVN hβ)) a m ξ := by
  have eQ : Qrep δ h0 hmono m ((Erep δ h0 hmono).incl m ξ) =
      (ξ.1, qP δ h0 hmono m ((Zs δ h0 hmono 3).incl m ξ.2.1),
        qN δ h0 hmono m ((Zs δ h0 hmono 3).incl m ξ.2.2)) :=
    Qrep_apply δ h0 hmono m ξ.1 _
  rw [eQ]
  by_cases h : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · have hΩ : a ∈ omg (ContinuousLinearMap.id ℝ ℂ) := h
    erw [Vop_rep δ h0 hmono hβ h m]
    rw [tU1, tUP, tUN, tV1, tVP, tVN, rk_U hβ _ _ hΩ,
      rk_U hβ _ _ hΩ, rk_U hβ _ _ hΩ, rk_V hβ _ _ hΩ, rk_V hβ _ _ hΩ, rk_V hβ _ _ hΩ,
      ← vec_sum hβ (glLength a) m]
    simp only [smul_add, add_smul, smul_smul]
    abel
  · have hΩ : a ∉ omg (ContinuousLinearMap.id ℝ ℂ) := h
    erw [Vop_of_not δ h0 hmono hβ h m]
    simp only [rkFam_of_not hβ _ hΩ, add_zero]

end Six

/-! ## 3. The class of `Vop` and of `π` -/

section Class

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "Ep" => scPair δ h0 hmono
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- `Vop` on representatives. -/
def Vr (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep := (Vop δ h0 hmono hβ a).comp (Qrep δ h0 hmono)

/-- The derivative family of `Vr`: the same-level derivatives of the six rank-one families. -/
def VrD (q : ℂ × ℂ) : ScOperator (Erep δ h0 hmono).shift Ep :=
  rkDerL hβ tU1 (ContinuousLinearMap.id ℝ ℂ) gh
      (RU' (δ := δ) (h0 := h0) (hmono := hmono)) q +
    rkDerL hβ (tUP hβ) (ContinuousLinearMap.id ℝ ℂ) gh
      (RU' (δ := δ) (h0 := h0) (hmono := hmono)) q +
    rkDerL hβ (tUN hβ) (ContinuousLinearMap.id ℝ ℂ) gh
      (RU' (δ := δ) (h0 := h0) (hmono := hmono)) q +
    rkDerL hβ tV1 (ContinuousLinearMap.id ℝ ℂ) gh
      (RV' (δ := δ) (h0 := h0) (hmono := hmono)) q +
    rkDerL hβ (tVP hβ) (ContinuousLinearMap.id ℝ ℂ) gh
      (RV' (δ := δ) (h0 := h0) (hmono := hmono)) q +
    rkDerL hβ (tVN hβ) (ContinuousLinearMap.id ℝ ℂ) gh
      (RV' (δ := δ) (h0 := h0) (hmono := hmono)) q

lemma coefB_gh : CoefB (ContinuousLinearMap.id ℝ ℂ) gh :=
  (Coef.const 0 (ContinuousLinearMap.id ℝ ℂ) (1 / 2 : ℝ)).coefB

lemma gh_diff : ∀ p ∈ omg (ContinuousLinearMap.id ℝ ℂ), DifferentiableAt ℝ gh p :=
  fun _ _ => differentiableAt_const _

theorem famC_Vr (hδ : 0 < δ 0) : FamC (B2) (Vr δ h0 hmono hβ) := by
  intro m
  have h1 := famC_Vop δ h0 hmono hβ hδ m
  have h2 : ContinuousOn (fun p : ℂ × (Erep δ h0 hmono) m => (p.1, Qrep δ h0 hmono m p.2))
      (B2 ×ˢ univ) :=
    (continuous_fst.prodMk ((Qrep δ h0 hmono m).continuous.comp continuous_snd)).continuousOn
  have := h1.comp h2 fun _ hp => ⟨hp.1, mem_univ _⟩
  rw [Function.comp_def] at this
  exact this

/-- The derivative of a `u`-term. -/
lemma lossyU (hδ : 0 < δ 0) (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) {a : ℂ}
    (ha : a ∈ B2) (m : ℕ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    ∃ L' : ℂ →L[ℝ] Ep m, HasFDerivAt (fun a' => rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh
        (mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono)) v L) a' m ξ) L' a ∧
      ∀ b, L' b = rkDerL hβ (mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono)) v L)
        (ContinuousLinearMap.id ℝ ℂ) gh (RU' (δ := δ) (h0 := h0) (hmono := hmono)) (a, b) m ξ :=
  rkFam_hasFDerivAt_lossy hβ hδ (mkT 1 abs_one' (RU (δ := δ) (h0 := h0) (hmono := hmono)) v L)
    coefB_gh gh_diff _ ha m ξ ξ.2.1 rfl rfl

/-- The derivative of a `v`-term. -/
lemma lossyV (hδ : 0 < δ 0) (v : VecD β) (L : ScOperator (VSc δ h0 hmono 3) Ep) {a : ℂ}
    (ha : a ∈ B2) (m : ℕ) (ξ : (Erep δ h0 hmono) (m + 1)) :
    ∃ L' : ℂ →L[ℝ] Ep m, HasFDerivAt (fun a' => rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh
        (mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono)) v L) a' m ξ) L' a ∧
      ∀ b, L' b = rkDerL hβ (mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono)) v L)
        (ContinuousLinearMap.id ℝ ℂ) gh (RV' (δ := δ) (h0 := h0) (hmono := hmono)) (a, b) m ξ :=
  rkFam_hasFDerivAt_lossy hβ hδ (mkT (-1) abs_neg_one' (RV (δ := δ) (h0 := h0) (hmono := hmono))
    v L) coefB_gh gh_diff _ ha m ξ ξ.2.2 rfl rfl

theorem famD_Vr (hδ : 0 < δ 0) : FamD (B2) (Vr δ h0 hmono hβ) (VrD δ h0 hmono hβ) := by
  intro m ξ a ha
  obtain ⟨L₁, h₁, v₁⟩ := lossyU δ h0 hmono hβ hδ .one (L1 δ h0 hmono) ha m ξ
  obtain ⟨L₂, h₂, v₂⟩ := lossyU δ h0 hmono hβ hδ (.plat F3 1 (platD_pos hβ)) (LP δ h0 hmono) ha m ξ
  obtain ⟨L₃, h₃, v₃⟩ := lossyU δ h0 hmono hβ hδ (.plat F4 (-1) (platD_neg hβ)) (LN δ h0 hmono)
    ha m ξ
  obtain ⟨L₄, h₄, v₄⟩ := lossyV δ h0 hmono hβ hδ .one (L1 δ h0 hmono) ha m ξ
  obtain ⟨L₅, h₅, v₅⟩ := lossyV δ h0 hmono hβ hδ (.plat F3 1 (platD_pos hβ)) (LP δ h0 hmono) ha m ξ
  obtain ⟨L₆, h₆, v₆⟩ := lossyV δ h0 hmono hβ hδ (.plat F4 (-1) (platD_neg hβ)) (LN δ h0 hmono)
    ha m ξ
  have e : (fun a' => Vr δ h0 hmono hβ a' m ((Erep δ h0 hmono).incl m ξ)) = fun a' =>
      rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh tU1 a' m ξ +
        rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh (tUP hβ) a' m ξ +
        rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh (tUN hβ) a' m ξ +
        rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh tV1 a' m ξ +
        rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh (tVP hβ) a' m ξ +
        rkFam hβ (ContinuousLinearMap.id ℝ ℂ) gh (tVN hβ) a' m ξ :=
    funext fun a' => Vop_incl hβ a' m ξ
  refine ⟨L₁ + L₂ + L₃ + L₄ + L₅ + L₆, ?_, fun b => ?_⟩
  · rw [e]
    exact ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  · simp only [add_apply, v₁, v₂, v₃, v₄, v₅, v₆]
    rfl

theorem isScFam_VrD (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n (ℂ × ℂ) (Erep δ h0 hmono).shift Ep (B2 ×ˢ univ) (VrD δ h0 hmono hβ) := by
  have hg := Coef.const (n + 1) (ContinuousLinearMap.id ℝ ℂ) (1 / 2 : ℝ)
  rw [← ballπ_fst]
  exact (((((isScFam_rkDerL hβ hδ tU1 hg _).add (isScFam_rkDerL hβ hδ (tUP hβ) hg _)).add
    (isScFam_rkDerL hβ hδ (tUN hβ) hg _)).add (isScFam_rkDerL hβ hδ tV1 hg _)).add
    (isScFam_rkDerL hβ hδ (tVP hβ) hg _)).add (isScFam_rkDerL hβ hδ (tVN hβ) hg _)

theorem isScFam_Vr (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (Erep δ h0 hmono) Ep (B2) (Vr δ h0 hmono hβ) := by
  cases n with
  | zero => exact famC_Vr δ h0 hmono hβ hδ
  | succ n =>
    exact ⟨famC_Vr δ h0 hmono hβ hδ, VrD δ h0 hmono hβ, famD_Vr δ h0 hmono hβ hδ,
      isScFam_VrD δ h0 hmono hβ hδ n⟩

/-- **`Vop` is in the class `IsScFam n`**, by descent along `Qrep`. -/
theorem isScFam_Vop (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ Ep Ep (B2) (Vop δ h0 hmono hβ) :=
  IsScFam.descend (isOpen_ballπ _) (Qrep δ h0 hmono) (Qrep_surjective δ h0 hmono)
    (fun _ _ _ _ => rfl) (isScFam_Vr δ h0 hmono hβ hδ n)

/-- **`π` is in the class `IsScFam n`** for every `n`, when `δ_0 > 0`. -/
theorem isScFam_piOp (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ Ep Ep (B2) (piOp δ h0 hmono hβ) := by
  have h := (isScFam_Jop δ h0 hmono hβ n).add (isScFam_Vop δ h0 hmono hβ hδ n)
  have e : (fun a => Jop δ h0 hmono hβ a + Vop δ h0 hmono hβ a) = piOp δ h0 hmono hβ :=
    funext (Jop_add_Vop δ h0 hmono hβ)
  rwa [e] at h

lemma famMap_piOp : famMap (piOp δ h0 hmono hβ) = piSc δ h0 hmono hβ := by
  funext p
  change piOp δ h0 hmono hβ p.1 0 p.2 = _
  unfold piSc
  by_cases h : p.1 ≠ 0 ∧ ‖p.1‖ < 1 / 2
  · rw [piOp_of_mem δ h0 hmono hβ h, dif_pos h]
  · rw [piOp_of_not δ h0 hmono hβ h, dif_neg h]

lemma famDom_ballπ_pair :
    famDom Ep (B2) = {p : ((ScBanach.const ℂ).prod Ep) 0 | ‖p.1‖ < 1 / 2} := rfl

/-- **Theorem 2.49(2)** (Memoir Theorem 2.49, p. 50), for every cut-off `β` and weights with
`δ_0 > 0`: `(a, h) ↦ π_a h` is sc-smooth on `B_{1/2} ⊕ E`. -/
theorem isScSmooth_piSc (hδ : 0 < δ 0) :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep) {p | ‖p.1‖ < 1 / 2}
      (piSc δ h0 hmono hβ) := fun n => by
  rw [← famDom_ballπ_pair, ← famMap_piOp]
  exact (isScFam_piOp δ h0 hmono hβ hδ n).isSck (isOpen_ballπ _)

end Class

end Glue249

/-- **Theorem 2.49(2)** (Memoir Theorem 2.49, p. 50): the map `π : B_{1/2} ⊕ E → E`,
`(a, h) ↦ π_a h`, is sc-smooth, for `E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`,
the exponential gluing profile, every cut-off `β`, and weights `0 < δ_0 < δ_1 < ⋯` as in the
memoir (p. 49). -/
theorem memoir_theorem_2_49_two (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0) : MemoirTheorem249Two δ h0 hmono hβ :=
  Glue249.isScSmooth_piSc δ h0 hmono hβ hδ

end GWMemoir.Neck
