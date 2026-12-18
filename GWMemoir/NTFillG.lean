import GWMemoir.NTBundle
import GWMemoir.NTFillGAbs

/-!
# The filled section of a tree chart with the filler on the anti-glued part of `x` only

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6), (4.18)
(pp. 103–116), Propositions 4.7, 4.23, 4.25 (pp. 102–121), for genus `0`, `Q = ℙ¹ = S²`,
`J = jStd`, on a chart `C : NTChart T c` on a tree of round spheres.

## The section

At the node `j`, `T⁽ʲ⁾_a = (1 + Θ_a)(D + K_a)` for `0 < |a| < r⁽ʲ⁾`, with `Θ_a = 1 − π̂_a` the
projection of the forms on the node pair onto their hat anti-gluing part along the hat gluing
part (`ntSmHatScale`, `ntSmGlueThetaMap`).  The filled section of `GWMemoir.ntFill`,

  `f̃(a, x) = ntN x + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`,

applies the filler to `⊖_{aⱼ}(eⱼ + R₂ⱼ x)` (`GWMemoir.nt_fill_zero_anti`).  The section here
takes off the anti-glued part of `T⁽ʲ⁾_{aⱼ} eⱼ`:

  `f′(a, x) = f̃(a, x) − Σⱼ Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`   (`ntFillG`, `ntEAnti`).

The term taken off depends on `a` only, has smooth values, vanishes at `a = 0` and is flat
there (it is carried by the far part of the necks, `ntEAntiJ_isFar`).  On the node pair of `j`
it has hat gluing part `0` and hat anti-gluing part `⊖̂_{aⱼ}(T⁽ʲ⁾_{aⱼ} eⱼ)`, so at a zero of
`f′` with `aⱼ ≠ 0` the two equations (4.18) on `(1, R − 1) × S¹` read

  `½ ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = ⊕̂_{aⱼ}(K₂ⱼ x + D eⱼ)`,  `∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ)`

(`nt_fillG_zero_hat`, `nt_fillG_zero_anti`): the filler acts on the anti-glued part of
`R₂ⱼ x` alone, while the glued part sees `eⱼ + R₂ⱼ x`.

## Main results

* `ntThJ`, `ntThJ_val`: `(a, ξ) ↦ (1 − π̂_a) ξ` at the node `j`; `ntEAntiJ`, `ntEAnti`,
  `ntFillG`;
* `ntEAnti_zero`, `ntEAnti_smooth`, **`isScSmooth_ntEAnti`**, `ntFillG_eq` (the form
  `ppMap S N (c − g)`), **`isScSmooth_ntFillG`**, `ntFillG_zero` (`f′(0, x) = ntN x`),
  `ntFillG_centre`, `ntFillG_e_zero` (for `e = 0`, `f′ = f̃`);
* `ntEAntiJ_isFar`, **`ntEAnti_flat`**, **`ntFillG_scDeriv`**, **`nt_derivOpAtG`**:
  `D f′(0, 0)(a, v) = ntD v`;
* `ntEAnti_Q₂`: `Q₂ⱼ` of the term taken off is `(1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`;
  **`ntFillG_I2`**: `T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) − (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ =
  Q₂ⱼ f′(a, x) + K₂ⱼ x + T⁽ʲ⁾_0 eⱼ` on the domain of the patching;
* **`nt_fillG_zero_hat`**, **`nt_fillG_zero_anti`**: the two equations above at a zero of `f′`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist isCutoff_stdCutoff Van mulHL van_mulHL van_add van_neg
  mult_of_hasCompactSupport)

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "UU" j => ntFiUp C j (ntFiMod C j).hdF
set_option quotPrecheck false in
local notation "FJ" j => fibreSc jStd C.A C.δ C.h0 C.hmono (ntFiMod C j).hdF

/-! ## 1. The term taken off and the section -/

section Def

/-- **`(a, ξ) ↦ (1 − π̂_a) ξ` at the node `j`** on the fibre along the constant map `e₂`
(`0` unless `0 < |a| < r⁽ʲ⁾`). -/
abbrev ntThJ (j : Fin T.k) : (linFamDom (FJ j)) 0 → (FJ j) 0 :=
  ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j)

/-- **`(1 − π̂_a) ξ` on the blocks** for `0 < |a| < r⁽ʲ⁾`: the idempotent `ntThL` of the node
pair of `j`. -/
lemma ntThJ_val (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (ξ : (FJ j) 0) :
    (ntThJ C j (a, ξ)).1 = ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 ξ.1 := by
  have hs : ntSmSmall (ntBNode C j) a := ⟨ha, ha0⟩
  change (ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j) (a, ξ)).1 = _
  rw [ntSmGlueThetaMap, dif_pos hs]
  change (ξ.1 + (1 : ℝ) • ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
      (ntNodeX C.A j) (ntNodeY C.A j) 0 ξ.1) - ξ.1 = _
  rw [one_smul, add_sub_cancel_left]

/-- `(1 − π̂_0) = 0`. -/
lemma ntThJ_zero (j : Fin T.k) (ξ : (FJ j) 0) : ntThJ C j ((0 : ℂ), ξ) = 0 := by
  change ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j) ((0 : ℂ), ξ) = 0
  rw [ntSmGlueThetaMap, dif_neg fun h => h.1 rfl]

/-- `(1 − π̂_a) ξ` is a smooth point for a smooth point `ξ`. -/
lemma ntThJ_smooth (j : Fin T.k) (a : ℂ) {ξ : (FJ j) 0} (hξ : ξ ∈ (FJ j).smooth) :
    ntThJ C j (a, ξ) ∈ (FJ j).smooth := by
  change ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j) (a, ξ) ∈ _
  unfold ntSmGlueThetaMap
  split_ifs with h
  · exact Submodule.sub_mem _
      ((ntSmHatScale jStd C.δ C.h0 C.hmono (ntBNode C j) h.1 h.2).toScOperator.map_smooth hξ) hξ
  · exact Submodule.zero_mem _

/-- **The term at the node `j`**: `Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`. -/
def ntEAntiJ (e : Fin T.k → SC 0) (j : Fin T.k) (a : VV) : (ntFib C) 0 :=
  (UU j) 0 (ntThJ C j (a j, (TT j) (a j) 0 (e j)))

/-- **The term taken off**: `g(a) = Σⱼ Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`. -/
def ntEAnti (e : Fin T.k → SC 0) (a : VV) : (ntFib C) 0 :=
  ∑ j, ntEAntiJ C e j a

/-- **The filled section with the filler on the anti-glued part of `x` only**:
`f′(a, x) = f̃(a, x) − Σⱼ Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`. -/
def ntFillG (hcap : NTNodeDiscs c) (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) :
    (ntFib C) 0 :=
  ntFill C hcap e p - ntEAnti C e p.1

lemma ntEAntiJ_of_eq_zero (e : Fin T.k → SC 0) (j : Fin T.k) {a : VV} (ha : a j = 0) :
    ntEAntiJ C e j a = 0 := by
  unfold ntEAntiJ
  rw [ha, ntThJ_zero, map_zero]

/-- **At `a = 0` nothing is taken off.** -/
lemma ntEAnti_zero (e : Fin T.k → SC 0) : ntEAnti C e 0 = 0 :=
  Finset.sum_eq_zero fun j _ => ntEAntiJ_of_eq_zero C e j rfl

/-- **For `e = 0` nothing is taken off.** -/
lemma ntEAnti_e_zero (a : VV) : ntEAnti C (fun _ => 0) a = 0 :=
  Finset.sum_eq_zero fun j _ => by
    unfold ntEAntiJ
    have : ((TT j) (a j) 0 (0 : SC 0)) = 0 := map_zero _
    rw [this]
    by_cases h : ntSmSmall (ntBNode C j) (a j)
    · change (UU j) 0 (ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j) (a j, 0)) = 0
      rw [ntSmGlueThetaMap, dif_pos h, map_zero, sub_zero, map_zero]
    · change (UU j) 0 (ntSmGlueThetaMap jStd C.δ C.h0 C.hmono (ntBNode C j) (a j, 0)) = 0
      rw [ntSmGlueThetaMap, dif_neg h, map_zero]

/-- **The term taken off has smooth values**, for smooth points `eⱼ`. -/
lemma ntEAnti_smooth {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (a : VV) :
    ntEAnti C e a ∈ (ntFib C).smooth :=
  Submodule.sum_mem _ fun j _ => (UU j).map_smooth
    (ntThJ_smooth C j _ (((TT j) (a j)).map_smooth (he j)))

variable (hcap : NTNodeDiscs c)

/-- **`f′ = ppMap S N (c − g)`**: the same linear family and nonlinear part as `f̃`. -/
theorem ntFillG_eq (e : Fin T.k → SC 0) :
    ntFillG C hcap e = ppMap (ntS C) (ntDiscN C hcap) fun a => ntc C e a - ntEAnti C e a := by
  funext p
  rw [ntFillG, nt_fill_eq]
  simp only [ppMap]
  abel

/-- **At `a = 0`, `f′(0, x) = ntN x`.** -/
theorem ntFillG_zero (e : Fin T.k → SC 0) (x : (ntEuSc C) 0) :
    ntFillG C hcap e ((0 : VV), x) = ntN C hcap x := by
  rw [ntFillG, ntFill_zero]
  change ntN C hcap x - ntEAnti C e 0 = _
  rw [ntEAnti_zero, sub_zero]

/-- **`f′` vanishes at the centre.** -/
theorem ntFillG_centre (e : Fin T.k → SC 0) : ntFillG C hcap e 0 = 0 := by
  rw [ntFillG, ntFin_fill_centre]
  change 0 - ntEAnti C e 0 = 0
  rw [ntEAnti_zero, sub_zero]

/-- **For `e = 0`, `f′ = f̃`.** -/
theorem ntFillG_e_zero : ntFillG C hcap (fun _ => 0) = ntFill C hcap (fun _ => 0) := by
  funext p
  rw [ntFillG, ntEAnti_e_zero, sub_zero]

end Def

/-! ## 2. sc-smoothness -/

section Smooth

/-- **`a ↦ Θ⁺ⱼ (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ` is sc-smooth** on `{‖a‖ < ntA0 C} ⊂ ℂ^{T.k} ⊕ E_c`. -/
theorem isScSmooth_ntEAntiJ {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (j : Fin T.k) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) fun p => ntEAntiJ C e j p.1 := by
  have hU : IsScDomain (parDom VV (ntEuSc C)) (parU VV (ntEuSc C) (ntA0 C)) := isScDomain_parU
  have hj : ∀ p ∈ parU VV (ntEuSc C) (ntA0 C), ‖p.1 j‖ < (ntFiMod C j).r := fun p hp =>
    ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  have hfst : IsScSmooth (E := parDom VV (ntEuSc C)) (F := ScBanach.const ℂ)
      (parU VV (ntEuSc C) (ntA0 C)) fun p => p.1 j :=
    ((ScOperator.ofConst (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.k => ℂ) j)).comp
      ((ScBanach.const VV).prodFstOp (ntEuSc C))).isScSmooth hU
  have hcst : IsScSmooth (E := parDom VV (ntEuSc C)) (F := SC)
      (parU VV (ntEuSc C) (ntA0 C)) fun _ => e j :=
    isScSmooth_const_of_mem_smooth hU (he j)
  have h1 := hfst.scPair hU hcst
  have h2 := IsScSmooth.comp hU isScDomain_parU (ntFiMod C j).M.hTs h1 fun p hp => hj p hp
  have h3 := hfst.scPair hU h2
  have h4 := IsScSmooth.comp hU isScDomain_linFamU
    (ntSmGlueThetaScSmooth_std jStd C.δ C.h0 C.hmono (ntBNode C j)) h3 fun p hp => hj p hp
  have h5 := IsScSmooth.comp hU (isScDomain_univ _)
    ((UU j).isScSmooth (isScDomain_univ _)) h4 (mapsTo_univ _ _)
  exact h5.congr hU fun p _ => rfl

/-- **The term taken off is sc-smooth** on `{‖a‖ < ntA0 C} ⊂ ℂ^{T.k} ⊕ E_c`. -/
theorem isScSmooth_ntEAnti {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) fun p => ntEAnti C e p.1 :=
  (IsScSmooth.finsetSum isScDomain_parU Finset.univ fun j _ =>
    isScSmooth_ntEAntiJ C he j).congr isScDomain_parU fun p _ => by
      simp only [ntEAnti]

variable (hcap : NTNodeDiscs c)

/-- **`f′` is sc-smooth** on `{‖a‖ < ntA0 C} × E_c`, for smooth points `eⱼ`. -/
theorem isScSmooth_ntFillG {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) (ntFillG C hcap e) :=
  ((isScSmooth_ntFill C hcap he).sub isScDomain_parU (isScSmooth_ntEAnti C he)).congr
    isScDomain_parU fun _ _ => rfl

/-- **`f′` is sc-smooth on `ntDom C hcap`.** -/
theorem isScSmooth_ntFillG_dom {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (ntDom C hcap) (ntFillG C hcap e) :=
  IsScSmooth.of_subset (isScDomain_ntDom C hcap) inter_subset_left (isScSmooth_ntFillG C hcap he)

end Smooth

/-! ## 3. Flatness at `a = 0` and the linearization at the centre -/

section Flat

/-- **The term at the node `j` is carried by the far part of the necks**, for `‖aⱼ‖ < r⁽ʲ⁾`
and `σ + 2 < R(aⱼ)/2 + s₀` when `aⱼ ≠ 0`. -/
lemma ntEAntiJ_isFar (e : Fin T.k → SC 0) (j : Fin T.k) {a : VV}
    (ha0 : ‖a j‖ < (ntFiMod C j).r) {σ : ℝ}
    (hσ : a j ≠ 0 → ∀ j', σ + 2 < glLength (a j) / 2 + C.A.s0 j') :
    ntIsFar σ ((ntEAntiJ C e j a).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  by_cases ha : a j = 0
  · rw [ntEAntiJ_of_eq_zero C e j ha]
    exact ntFi_isFar_zero σ
  · unfold ntEAntiJ
    rw [ntFiUp_coe, ntThJ_val C j ha ha0]
    exact ntFi_isFar_up C j (ntIsFar_ntThL (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (hβ := isCutoff_stdCutoff) (ϑ := glTwist (a j)) (ntNodeX_ne_ntNodeY C.A j) (hσ ha) _)

/-- **The term at the node `j` is flat at `a = 0`**, along every direction `b`. -/
theorem ntEAntiJ_flat {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (j : Fin T.k)
    (b : VV) : HasDerivAt (fun t : ℝ => ntEAntiJ C e j (t • b)) 0 0 := by
  have hd := nt_hasDerivAt_fst (ntA0_pos C) (isScSmooth_ntEAntiJ C he j).isSc1 b
  set d : (ntFib C) 0 := scDeriv (parU VV (ntEuSc C) (ntA0 C)) (fun p => ntEAntiJ C e j p.1)
    (0 : (parDom VV (ntEuSc C)) 1) (b, (0 : (ntEuSc C) 0)) with hddef
  suffices hz : d = 0 by rw [hz] at hd; exact hd
  have key : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ℓ : (ntFib C) 0 →L[ℝ] Y),
      (∀ᶠ t : ℝ in 𝓝 0, ℓ (ntEAntiJ C e j (t • b)) = 0) → ℓ d = 0 := by
    intro Y _ _ ℓ hℓ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 : HasDerivAt (fun _ : ℝ => (0 : Y)) (ℓ d) 0 :=
      h1.congr_of_eventuallyEq (hℓ.mono fun t ht => ht.symm)
    exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : Y))
  set sub : (ntFib C) 0 →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) 0 :=
    ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
      (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) 0).subtypeL with hsub
  have hfar : ∀ σ : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ntIsFar σ ((ntEAntiJ C e j (t • b)).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) :=
    fun σ => by
      filter_upwards [ntFi_eventually_far C b σ j] with t ht
      exact ntEAntiJ_isFar C e j
        (((norm_le_pi_norm (t • b) j).trans_lt ht.1).trans_le (ntA0_le C j)) ht.2
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun jk => ?_)
  · exact key ((ContinuousLinearMap.fst ℝ _ _).comp sub) ((hfar 0).mono fun t ht => ht.1)
  · refine p1ncd_eq_zero_of_bumps _ fun f hf hc => ?_
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ s, σ < s → f s = 0 := by
      obtain ⟨R, hR⟩ := (hc.isCompact.isBounded).subset_closedBall (0 : ℝ)
      refine ⟨R, fun s hs => ?_⟩
      by_contra hne
      have := hR (subset_tsupport f (mem_support.2 hne))
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith [le_abs_self s]
    exact key (((mulHL f (mult_of_hasCompactSupport hf hc (2 + 0))).comp
        (ContinuousLinearMap.proj jk)).comp ((ContinuousLinearMap.snd ℝ _ _).comp sub))
      ((hfar σ).mono fun t ht => Neck.eq_zero_of_van_univ
        (van_mulHL (ht.2 jk) (mult_of_hasCompactSupport hf hc (2 + 0))
          fun s _ hs => hσ s (not_le.1 hs)))

/-- **The term taken off is flat at `a = 0`**: `t ↦ g(t b)` has the derivative `0` at
`t = 0`. -/
theorem ntEAnti_flat {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (b : VV) :
    HasDerivAt (fun t : ℝ => ntEAnti C e (t • b)) 0 0 := by
  have h := HasDerivAt.sum (u := Finset.univ) fun j _ => ntEAntiJ_flat C he j b
  rw [Finset.sum_const_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    rw [Finset.sum_apply]
    rfl)

variable (hcap : NTNodeDiscs c)

/-- **The derivative of `f′` at `(0, 0)`** on `ntDom` is the derivative of `ntN` at `0` on the
ball. -/
theorem ntFillG_scDeriv {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (p : (parDom VV (ntEuSc C)) 0) :
    scDeriv (ntDom C hcap) (ntFillG C hcap e) (0 : (parDom VV (ntEuSc C)) 1) p =
      scDeriv {x : (ntEuSc C) 0 | ‖x‖ < ntRad C hcap} (ntN C hcap) (0 : (ntEuSc C) 1) p.2 := by
  have hh : IsScSmooth (parU VV (ntEuSc C) (ntA0 C))
      fun p => ntGl C e p - ntEAnti C e p.1 :=
    (isScSmooth_ntGl C he).sub isScDomain_parU (isScSmooth_ntEAnti C he)
  refine nt_scDeriv_fill (ntA0_pos C) (isOpen_lt continuous_norm continuous_const)
    (show ‖(0 : (ntEuSc C) 0)‖ < ntRad C hcap by rw [norm_zero]; exact ntRad_pos C hcap)
    (isScSmooth_ntN_ball C hcap _).isSc1 hh.isSc1
    (fun x => by
      change ntGl C e ((0 : VV), x) - ntEAnti C e 0 = 0
      rw [ntGl_zero, ntEAnti_zero, sub_zero])
    (fun b => by
      have h := (ntGl_flat C he b).sub (ntEAnti_flat C he b)
      rw [sub_zero] at h
      exact h)
    (isScSmooth_ntFillG_dom C hcap he).isSc1
    (fun p _ => by
      change ntN C hcap p.2 + ntGl C e p - ntEAnti C e p.1 = _
      rw [add_sub_assoc])
    (ntDom_zero_mem C hcap 1) p

/-- **The linearization of `f′` at the centre**: `D f′(0, 0)(a, v) = ntD v`, for smooth
points `eⱼ`. -/
theorem nt_derivOpAtG {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth)
    (hx0 : (0 : (parDom VV (ntEuSc C)) 1) ∈ (parDom VV (ntEuSc C)).lvlSet (ntDom C hcap) 1)
    (p : (parDom VV (ntEuSc C)) 0) :
    derivOpAt (isScSmooth_ntFillG_dom C hcap he) hx0
        (parDom VV (ntEuSc C)).zero_mem_smoothLvl_one 0 p = ntD C 0 p.2 := by
  rw [derivOpAt_zero, ntFillG_scDeriv C hcap he p, ntDer_scDeriv_N]

end Flat

/-! ## 4. The node part of `f′` and its zeros -/

section Node

/-- **`Q₂ⱼ Θ⁺ᵢ (1 − π̂_{aᵢ}) ξ`**: `(1 − π̂_{aⱼ}) ξ` for `i = j`, `0` for `i ≠ j`. -/
lemma ntEAntiJ_Q₂ (e : Fin T.k → SC 0) (i j : Fin T.k) {a : VV} (ha : ‖a‖ < ntA0 C) :
    ntRegQ₂ C j 0 (ntEAntiJ C e i a) =
      if i = j then ntThJ C j (a j, (TT j) (a j) 0 (e j)) else 0 := by
  have ha0 : ‖a i‖ < (ntFiMod C i).r :=
    ((norm_le_pi_norm a i).trans_lt ha).trans_le (ntA0_le C i)
  by_cases hai : a i = 0
  · rw [ntEAntiJ_of_eq_zero C e i hai, map_zero]
    split_ifs with hij
    · subst hij
      rw [hai, ntThJ_zero]
    · rfl
  split_ifs with hij
  · subst hij
    refine Subtype.ext ?_
    rw [ntRegQ₂_coe]
    unfold ntEAntiJ
    rw [ntFiUp_coe, ntThJ_val C i hai ha0]
    have hxy := ntNodeX_ne_ntNodeY C.A i
    set y := (((TT i) (a i) 0 (e i)) : (FJ i) 0).1
    have h1 : (ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (a i)) (glTwist (a i))
        (ntNodeX C.A i) (ntNodeY C.A i) 0 y).1 = 0 := rfl
    have h2 : ∀ o, ¬ ntNeckOf C i o.1 →
        (ntThL C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (a i)) (glTwist (a i))
          (ntNodeX C.A i) (ntNodeY C.A i) 0 y).2 o = 0 := fun o ho => by
      have hx : o.1 ≠ ntNodeX C.A i := fun h => ho (h ▸ ntPtd_neckOf_X C i)
      have hy : o.1 ≠ ntNodeY C.A i := fun h => ho (h ▸ ntPtd_neckOf_Y C i)
      change ntThBlk C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (a i)) (glTwist (a i))
        (ntNodeX C.A i) (ntNodeY C.A i) 0 o y = 0
      rw [ntThBlk, if_neg hx, if_neg hy]
      rfl
    rw [ntPtd_Q₂_up_self C i h1 h2]
  · refine Subtype.ext ?_
    rw [ntRegQ₂_coe]
    have hfar := ntEAntiJ_isFar C e i ha0
      (σ := glLength (a i) / 2 - ∑ j, |C.A.s0 j| - 3) (fun _ j' => by
        have hj : |C.A.s0 j'| ≤ ∑ j, |C.A.s0 j| :=
          Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j')
        linarith [neg_abs_le (C.A.s0 j')])
    unfold ntEAntiJ at hfar ⊢
    rw [ntFiUp_coe] at hfar ⊢
    exact ntPtd_Q₂_up_of_ne C hij hfar.1

/-- **`Q₂ⱼ` of the term taken off is `(1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ`**, for `‖a‖ < ntA0 C`. -/
theorem ntEAnti_Q₂ (e : Fin T.k → SC 0) (j : Fin T.k) {a : VV} (ha : ‖a‖ < ntA0 C) :
    ntRegQ₂ C j 0 (ntEAnti C e a) = ntThJ C j (a j, (TT j) (a j) 0 (e j)) := by
  unfold ntEAnti
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by rw [ntEAntiJ_Q₂ C e i j ha, if_neg hij])
    (fun h => absurd (Finset.mem_univ j) h), ntEAntiJ_Q₂ C e j j ha, if_pos rfl]

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The second identity for `f′`**: on the domain of the patching and under `NTCapBall`,
`T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) − (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ = Q₂ⱼ f′(a, x) + K₂ⱼ x + T⁽ʲ⁾_0 eⱼ`. -/
theorem ntFillG_I2 (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) (j : Fin T.k)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW) :
    (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) =
      ntRegQ₂ C j 0 (ntFillG C hcap e p) + (ntPtdK₂j C j).toScOperator 0 p.2 +
        (TT j) 0 0 (e j) := by
  rw [ntPtd_I2 C hcap hb e j p hp, ntFillG, map_sub, ntEAnti_Q₂ C e j hp.1]
  abel

/-- **At a zero of `f′` the node operator is read off**: on the domain of the patching and
under `NTCapBall`, `f′(a, x) = 0` gives
`T⁽ʲ⁾_{aⱼ}(eⱼ + R₂ⱼ x) − (1 − π̂_{aⱼ}) T⁽ʲ⁾_{aⱼ} eⱼ = K₂ⱼ x + T⁽ʲ⁾_0 eⱼ`. -/
theorem nt_fillG_zero_node (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (h0 : ntFillG C hcap e p = 0) :
    (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) =
      (ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j) := by
  rw [ntFillG_I2 C hcap hb e j hp, h0, map_zero, zero_add]

lemma ntFJ_val_sub (j : Fin T.k) (x y : (FJ j) 0) :
    (x - y).1 = x.1 - y.1 := rfl

/-- `⊕̂_a (1 − π̂_a) ξ = 0` and `⊖̂_a (1 − π̂_a) ξ = ⊖̂_a ξ` at the node `j`, `0 < |a| < r⁽ʲ⁾`. -/
lemma ntThJ_hat_anti (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (ξ : (FJ j) 0) (k : Fin (Module.finrank ℝ E2)) :
    ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
        (ntNodeY C.A j) 0 k (ntThJ C j (a, ξ)).1 = 0 ∧
      ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
        (ntNodeY C.A j) 0 k (ntThJ C j (a, ξ)).1 =
      ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
        (ntNodeY C.A j) 0 k ξ.1 := by
  rw [ntThJ_val C j ha ha0]
  exact ⟨ntSmGlHat_theta (ntNodeX_ne_ntNodeY C.A j) _ k,
    ntSmGlAnti_theta (ntNodeX_ne_ntNodeY C.A j) _ k⟩

/-- **The filler at a zero of `f′`**: on the domain of the patching, under `NTCapBall`, if
`f′(a, x) = 0` and `aⱼ ≠ 0`, then almost everywhere on `(1, R - 1) × S¹` (`R` the gluing length
of `aⱼ`)

  `∂̄₀ ⊖_{aⱼ}(R₂ⱼ x) = ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ)`.

The smooth point `eⱼ` no longer enters through its anti-glued part (compare
`GWMemoir.nt_fill_zero_anti`). -/
theorem nt_fillG_zero_anti (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (h0 : ntFillG C hcap e p = 0) (ha : p.1 j ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
            (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
            (ntFiDn C j 0 p.2).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_anti C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have h2 := nt_node_anti C j ha ha0 (e j) k
  have hz := congrArg Subtype.val (nt_fillG_zero_node C hcap hb e j hp h0)
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).2
  have h3 : (e j + ntFiDn C j 0 p.2).1 = (e j).1 + (ntFiDn C j 0 p.2).1 := rfl
  rw [h3] at h1
  have h4 := van_add h1 (van_neg h2)
  convert h4 using 2
  rw [← hz, ntFJ_val_sub C j]
  simp only [map_sub, map_add, hth]
  abel

/-- **The glued part at a zero of `f′`**: on the domain of the patching, under `NTCapBall`, if
`f′(a, x) = 0` and `aⱼ ≠ 0`, then almost everywhere on `(1, R - 1) × S¹`

  `½ ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = ⊕̂_{aⱼ}(K₂ⱼ x + D eⱼ)`. -/
theorem nt_fillG_zero_hat (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (h0 : ntFillG C hcap e p = 0) (ha : p.1 j ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    Van (Ioo 1 (glLength (p.1 j) - 1)) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1 -
        (1 / 2 : ℝ) • ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_hat C j ha ha0 (e j + ntFiDn C j 0 p.2) k
  have hz := congrArg Subtype.val (nt_fillG_zero_node C hcap hb e j hp h0)
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).1
  convert h1 using 3
  rw [← hz, ntFJ_val_sub C j, map_sub, hth, sub_zero]

end Node

end GWMemoir
