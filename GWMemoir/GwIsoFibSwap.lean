import GWMemoir.GwIsoKSwap
import GWMemoir.ScSmoothHatAll

/-!
# The pull-back by `R` on the node pair of the forms commutes with `π̂_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space `F` of pairs
`(ξ⁺, ξ⁻)` of `(0,1)`-forms read on `ℝ⁺ × S¹` and `ℝ⁻ × S¹`, the hat gluing
`Φ̂_a = (⊕̂_a, ⊖̂_a)` and the projection `π̂_a` of Theorem 2.50, pp. 49–52) and §3.1 (the action of
the automorphism `R(z) = 1/z` of the self-node, Definition 3.11).

At the self-node the memoir takes positive polar coordinates `(s, t)` at `e₂` and negative ones
`(s', t')` at `-e₂`, and `R` carries the point `(s', t')` of the second half-cylinder to the point
`(-s', -t')` of the first (`gwIso_R_polar_sig`).  A form is read on the half-cylinders by its
value
on `∂_s`, and `R` reverses `∂_s`; so the pull-back by `R` reads on the pairs as

  `T(ξ⁺, ξ⁻) = (-ξ⁻(-s, -t), -ξ⁺(-s', -t'))`   (`gwIsoFib_swap`).

With `β(-s) + β(s) = 1` the hat gluing and anti-gluing transform under the reflection
`(s, t) ↦ (R - s, ϑ - t)` of `Z_a` and `C_a`:

  `⊕̂_a(T ξ) = -⊕̂_a(ξ)(R - s, ϑ - t)`,  `⊖̂_a(T ξ) = ⊖̂_a(ξ)(R - s, ϑ - t)`
  (`gwIsoFib_phiHat_swap`).

Hence `π̂_a`, the projection onto `ker ⊖̂_a` along `ker ⊕̂_a`, commutes with `T` for every gluing
parameter (`gwIsoFib_piHatLvl_swap`, `gwIsoFib_piHatT_swap`).

* `gwIsoFib_swap_swap`: `T` is an involution; `gwIsoFib_swap_incl`: it commutes with the
  inclusions of the levels, so it is an sc-operator (`gwIsoFib_swapOp`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The reflections on the quotients and the exchange of the half-cylinders -/

section Swap

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)

local notation "Hk" => H (ℓ + m) (δ_nonneg δ h0 hmono m)

/-- `[u⁻] ↦ [u⁻(-s, -t)]`, from `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` to `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`. -/
def gwIsoFib_rNP : (scHalfNegOff ℓ δ h0 hmono) m →L[ℝ] (scHalfPosOff ℓ δ h0 hmono) m :=
  (LNo ℓ δ h0 hmono m).liftQL ((qPo ℓ δ h0 hmono m).comp (reflH 0 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memLo.2 (van_reflH (memLo.1 hu) 0 0 fun s hs => by
      simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith))

/-- `[u⁺] ↦ [u⁺(-s', -t')]`, from `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)` to `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)`. -/
def gwIsoFib_rPN : (scHalfPosOff ℓ δ h0 hmono) m →L[ℝ] (scHalfNegOff ℓ δ h0 hmono) m :=
  (LPo ℓ δ h0 hmono m).liftQL ((qNo ℓ δ h0 hmono m).comp (reflH 0 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memLo.2 (van_reflH (memLo.1 hu) 0 0 fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith))

/-- `[v] ↦ [v(R - s, ϑ - t)]` on `H^{ℓ+m}(Z_a)`, `Z_a = [0, R] × S¹`. -/
def gwIsoFib_rZ (R ϑ : ℝ) : (scFinOff ℓ δ h0 hmono R) m →L[ℝ] (scFinOff ℓ δ h0 hmono R) m :=
  (LZo ℓ δ h0 hmono R m).liftQL ((qZo ℓ δ h0 hmono (R := R) m).comp (reflH R ϑ)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memLo.2 (van_reflH (memLo.1 hu) R ϑ fun s hs => by
      simp only [mem_Ioo] at hs ⊢; constructor <;> linarith [hs.1, hs.2]))

/-- **The pull-back by `R` on the node pair of the forms**:
`(ξ⁺, ξ⁻) ↦ (-ξ⁻(-s, -t), -ξ⁺(-s', -t'))`. -/
def gwIsoFib_swap : (scFHat ℓ δ h0 hmono) m →L[ℝ] (scFHat ℓ δ h0 hmono) m :=
  -(((gwIsoFib_rNP ℓ δ h0 hmono m).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((gwIsoFib_rPN ℓ δ h0 hmono m).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The reflection of `Ĝ^a = H(Z_a) ⊕ H(C_a)`: `(v, w) ↦ (-v(R - s, ϑ - t), w(R - s, ϑ - t))`. -/
def gwIsoFib_refG (R ϑ : ℝ) : (scGHat ℓ δ h0 hmono R) m →L[ℝ] (scGHat ℓ δ h0 hmono R) m :=
  ((-(gwIsoFib_rZ ℓ δ h0 hmono m R ϑ)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((reflH R ϑ).comp (ContinuousLinearMap.snd ℝ ((scFinOff ℓ δ h0 hmono R) m)
      (H (ℓ + m) (δ_nonneg δ h0 hmono m))))

variable {ℓ δ h0 hmono m}

lemma gwIsoFib_rNP_mk (u : Hk) :
    gwIsoFib_rNP ℓ δ h0 hmono m (qNo ℓ δ h0 hmono m u) = qPo ℓ δ h0 hmono m (reflH 0 0 u) := rfl

lemma gwIsoFib_rPN_mk (u : Hk) :
    gwIsoFib_rPN ℓ δ h0 hmono m (qPo ℓ δ h0 hmono m u) = qNo ℓ δ h0 hmono m (reflH 0 0 u) := rfl

lemma gwIsoFib_rZ_mk (R ϑ : ℝ) (u : Hk) :
    gwIsoFib_rZ ℓ δ h0 hmono m R ϑ (qZo ℓ δ h0 hmono (R := R) m u) =
      qZo ℓ δ h0 hmono (R := R) m (reflH R ϑ u) := rfl

lemma gwIsoFib_swap_mk (u w : Hk) :
    gwIsoFib_swap ℓ δ h0 hmono m (qPo ℓ δ h0 hmono m u, qNo ℓ δ h0 hmono m w) =
      (qPo ℓ δ h0 hmono m (reflH 0 0 (-w)), qNo ℓ δ h0 hmono m (reflH 0 0 (-u))) := by
  refine Prod.ext ?_ ?_
  · change -qPo ℓ δ h0 hmono m (reflH 0 0 w) = qPo ℓ δ h0 hmono m (reflH 0 0 (-w))
    rw [map_neg, map_neg]
  · change -qNo ℓ δ h0 hmono m (reflH 0 0 u) = qNo ℓ δ h0 hmono m (reflH 0 0 (-u))
    rw [map_neg, map_neg]

lemma gwIsoFib_exists_mk (x : (scFHat ℓ δ h0 hmono) m) : ∃ u w : Hk,
    x = (qPo ℓ δ h0 hmono m u, qNo ℓ δ h0 hmono m w) := by
  obtain ⟨p, q⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : Hk, qPo ℓ δ h0 hmono m u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : Hk, qNo ℓ δ h0 hmono m w = q := Submodule.mkQ_surjective _ q
  exact ⟨u, w, rfl⟩

/-- **The pull-back by `R` is an involution** on the node pairs. -/
theorem gwIsoFib_swap_swap (x : (scFHat ℓ δ h0 hmono) m) :
    gwIsoFib_swap ℓ δ h0 hmono m (gwIsoFib_swap ℓ δ h0 hmono m x) = x := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFib_swap_mk, gwIsoFib_swap_mk]
  refine Prod.ext ?_ ?_
  · change qPo ℓ δ h0 hmono m (reflH 0 0 (-reflH 0 0 (-u))) = qPo ℓ δ h0 hmono m u
    rw [map_neg, reflH_reflH, neg_neg]
  · change qNo ℓ δ h0 hmono m (reflH 0 0 (-reflH 0 0 (-w))) = qNo ℓ δ h0 hmono m w
    rw [map_neg, reflH_reflH, neg_neg]

/-- The pull-back by `R` commutes with the inclusions of the levels. -/
theorem gwIsoFib_swap_incl (x : (scFHat ℓ δ h0 hmono) (m + 1)) :
    (scFHat ℓ δ h0 hmono).incl m (gwIsoFib_swap ℓ δ h0 hmono (m + 1) x) =
      gwIsoFib_swap ℓ δ h0 hmono m ((scFHat ℓ δ h0 hmono).incl m x) := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFib_swap_mk]
  refine Prod.ext ?_ ?_
  · change qPo ℓ δ h0 hmono m (inclH _ _ _ _ (reflH 0 0 (-w))) =
      -qPo ℓ δ h0 hmono m (reflH 0 0 (inclH _ _ _ _ w))
    rw [← map_neg, ← map_neg]
    refine congrArg _ (valCLM_injective ?_)
    change rfLp 0 0 (valCLM _ _ (-w)) = rfLp 0 0 (valCLM _ _ (-(inclH _ _ _ _ w)))
    simp only [map_neg]; rfl
  · change qNo ℓ δ h0 hmono m (inclH _ _ _ _ (reflH 0 0 (-u))) =
      -qNo ℓ δ h0 hmono m (reflH 0 0 (inclH _ _ _ _ u))
    rw [← map_neg, ← map_neg]
    refine congrArg _ (valCLM_injective ?_)
    change rfLp 0 0 (valCLM _ _ (-u)) = rfLp 0 0 (valCLM _ _ (-(inclH _ _ _ _ u)))
    simp only [map_neg]; rfl

variable (ℓ δ h0 hmono) in
/-- **The pull-back by `R` as an sc-operator** of the node pairs `F`. -/
def gwIsoFib_swapOp : ScOperator (scFHat ℓ δ h0 hmono) (scFHat ℓ δ h0 hmono) where
  lvl n := gwIsoFib_swap ℓ δ h0 hmono n
  incl_comm _ x := gwIsoFib_swap_incl x

lemma gwIsoFib_toBase_swap (m : ℕ) (x : (scFHat ℓ δ h0 hmono) m) :
    (scFHat ℓ δ h0 hmono).toBase m (gwIsoFib_swap ℓ δ h0 hmono m x) =
      gwIsoFib_swap ℓ δ h0 hmono 0 ((scFHat ℓ δ h0 hmono).toBase m x) :=
  (gwIsoFib_swapOp ℓ δ h0 hmono).toBase_comm m x

end Swap

/-! ## 2. The hat gluing transforms under the exchange -/

section Phi

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

local notation "Hk" => H (ℓ + m) (δ_nonneg δ h0 hmono m)
local notation "qP" => qPo ℓ δ h0 hmono m
local notation "qN" => qNo ℓ δ h0 hmono m
local notation "qZ" => qZo ℓ δ h0 hmono (R := R) m

/-- **The hat gluing transforms under the exchange**: `Φ̂_a(T ξ) = refl(Φ̂_a ξ)`, i.e.
`⊕̂_a(T ξ) = -⊕̂_a(ξ)(R - s, ϑ - t)` and `⊖̂_a(T ξ) = ⊖̂_a(ξ)(R - s, ϑ - t)`. -/
theorem gwIsoFib_phiHat_swap (x : (scFHat ℓ δ h0 hmono) m) :
    PhiHat ℓ δ h0 hmono hβ hR2 ϑ m (gwIsoFib_swap ℓ δ h0 hmono m x) =
      gwIsoFib_refG ℓ δ h0 hmono m R ϑ (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m x) := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFib_swap_mk, phiHat_apply, phiHat_apply]
  have hb1 := gwIsoK_βa_refl hβ (R := R)
  have hb2 : ∀ s, (1 - βa β R (R - s)) = 1 * βa β R s := fun s => by rw [hb1]; ring
  have hb5 : ∀ s, (βa β R (R - s) - 1) = (-1) * βa β R s := fun s => by rw [hb1]; ring
  have hb52 : ∀ s, (βa β R s - 1) = (-1) * (1 - βa β R s) := fun s => by ring
  have m1' := m1 hβ R (ℓ + m)
  have m2' := m2 hβ R (ℓ + m)
  have m5' := m5 hβ R (ℓ + m)
  refine Prod.ext ?_ ?_
  · change qZ (mulHL _ m1' (reflH 0 0 (-w))) + qZ (mulHL _ m2' (shH R ϑ (reflH 0 0 (-u)))) =
      -gwIsoFib_rZ ℓ δ h0 hmono m R ϑ (qZ (mulHL _ m1' u) + qZ (mulHL _ m2' (shH R ϑ w)))
    simp only [map_neg, map_add, gwIsoFib_rZ_mk]
    rw [gwIsoK_reflH_mulHL R ϑ 1 m1' m2' hb1, one_smul,
      gwIsoK_reflH_mulHL R ϑ 1 m2' m1' hb2, one_smul, reflH_comp_shH, sub_self, sub_self,
      shH_comp_reflH, zero_add, zero_add]
    abel
  · change mulHL _ m5' (reflH 0 0 (-w)) + mulHL _ m1' (shH R ϑ (reflH 0 0 (-u))) =
      reflH R ϑ (mulHL _ m5' u + mulHL _ m1' (shH R ϑ w))
    simp only [map_neg, map_add]
    rw [gwIsoK_reflH_mulHL R ϑ (-1) m5' m1' hb5,
      gwIsoK_reflH_mulHL R ϑ 1 m1' m2' hb1, reflH_comp_shH, sub_self, sub_self,
      shH_comp_reflH, zero_add, zero_add, gwIsoK_mulHL_eq_smul (-1) m5' m2' hb52]
    simp only [neg_smul, one_smul, neg_neg]
    abel

/-- **`π̂_a` commutes with the pull-back by `R`**, on every level. -/
theorem gwIsoFib_piHatLvl_swap (x : (scFHat ℓ δ h0 hmono) m) :
    piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m (gwIsoFib_swap ℓ δ h0 hmono m x) =
      gwIsoFib_swap ℓ δ h0 hmono m (piHatLvl ℓ δ h0 hmono hβ hR2 ϑ m x) := by
  apply (hatGluingScIso ℓ δ h0 hmono hβ hR2 ϑ m).injective
  change PhiHat ℓ δ h0 hmono hβ hR2 ϑ m _ = PhiHat ℓ δ h0 hmono hβ hR2 ϑ m _
  rw [phiHat_piHatLvl, gwIsoFib_phiHat_swap, gwIsoFib_phiHat_swap, phiHat_piHatLvl]
  refine Prod.ext rfl ?_
  change (0 : Hk) = reflH R ϑ (0 : Hk)
  rw [map_zero]

end Phi

/-! ## 3. The family `a ↦ π̂_a` -/

section Fam

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
  (hβ : IsCutoff β)

/-- **`π̂_a` commutes with the pull-back by `R`** on level `m`, for every parameter `a`
(`π̂_a = id` unless `0 < |a| < 1/2`). -/
theorem gwIsoFib_piHatT_swap (m : ℕ) (a : ℂ) (x : (scFHat ℓ δ h0 hmono) m) :
    piHatT ℓ δ h0 hmono hβ m a (gwIsoFib_swap ℓ δ h0 hmono m x) =
      gwIsoFib_swap ℓ δ h0 hmono m (piHatT ℓ δ h0 hmono hβ m a x) := by
  unfold piHatT
  split_ifs with ha
  · exact gwIsoFib_piHatLvl_swap hβ _ _ x
  · rfl

/-- The same for `piHatSc` on level `0`. -/
theorem gwIsoFib_piHatSc_swap (a : ℂ) (x : (scFHat ℓ δ h0 hmono) 0) :
    piHatSc ℓ δ h0 hmono hβ (a, gwIsoFib_swap ℓ δ h0 hmono 0 x) =
      gwIsoFib_swap ℓ δ h0 hmono 0 (piHatSc ℓ δ h0 hmono hβ (a, x)) := by
  by_cases ha : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · simp only [piHatSc, dif_pos ha]
    exact gwIsoFib_piHatLvl_swap hβ _ _ x
  · simp only [piHatSc, dif_neg ha]

end Fam

end GWMemoir
