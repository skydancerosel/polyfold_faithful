import GWMemoir.GwIsoQClosed
import GWMemoir.GwIsoQSat
import GWMemoir.GwIsoMixAEval

/-!
# The shear family behind the splicing estimate at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing, pp. 43–47),
Appendix 5.1, Theorem 5.1 (p. 137) and Lemma 5.2, for the locally uniform bound of Theorem 3.13
(pp. 69–70) at the self-node (`GwIsoMixU_PreBound`).

The preimages of the glued maps factor as `Out ∘ Sh_b ∘ In` (`gwIsoQ_locPre_of_factor`).  This file
gives the middle piece `Sh_p`, `p = (L, ϑ)`, which carries all the dependence on the gluing
parameter.  On the cylinder it is the sum over `n ∈ {-1, 0, 1}` of the operators
`u ↦ b_{n,p} · (u ∘ ψ̄_{n,p})` of Theorem 5.1, where

* `ψ_{n,p}(s, t) = (s + (L/L₀ - 1) T(s) + nL, t + (ϑ - ϑ₀)/L₀ · T(s) + nϑ)` (`gwIsoQ_Psi`), with
  `T` the saturated identity of `GWMemoir.GwIsoQSat`; on the band `|s| ≤ S` this is the shear
  `C_p` translated by `nλ_p`, `λ_p = (L, ϑ)` (`gwIsoQ_Psi_band`);
* `b_{n,p}(s, t) = ρ(s) γ_L(sL/L₀ + nL)` (`gwIsoQ_coefN`), with a smooth compactly supported
  cut-off `ρ` and the telescoping partition `γ_L(x) = β(x - L/2) - β(x + L/2)` (`gwIsoQ_gam`,
  `gwIsoQ_gam_sum3`).

* **`gwIsoQ_c51Hyp`**: for every `n` the pair `(b_n, ψ_n)` satisfies `c51_Hyp` on
  `B = {p | 0 < p.1}`, for every `L₀ > 0`, `ϑ₀`, `S`, smooth `β` and smooth compactly supported
  `ρ`.  The maps are in the normal form `x + d(p) + r(p, x)` of Theorem 5.1
  (`gwIsoQ_normalForm`): `r` is bounded with bounded derivatives since `T` is, `D_x r = 0` for
  `|s| ≥ |S| + 2`, the first component of `ψ_{n,p}` is strictly increasing in `s`
  (`1 + (L/L₀ - 1) T' ≥ min(1, L/L₀) > 0`), and `ψ_{n,p}` shifts `t` by a function of `s`.
* `gwIsoQ_Sh1`, `gwIsoQ_Sh`: the family on `H^{k,δ}` and, coordinatewise, on `ι → H^{k,δ}`.
* **`gwIsoQ_Sh_loc`**: `p ↦ Sh_p` is bounded uniformly near every `p₀ ∈ B` and strongly continuous
  at `p₀` (`GwIsoQ_Loc`).
* **`gwIsoQ_Sh_b_loc`**: the same for `b ↦ Sh_{p(b)}`, `p(b) = (R(b) + 2, θ(b))`, at every
  `a ∈ W`.
* `gwIsoQ_Sh1_ae`: almost everywhere, `Sh_p u = Σ_n b_{n,p} · (u ∘ ψ̄_{n,p})` for `p ∈ B`.
* `gwIsoQ_Psi_xi`: on the band, `ψ_{0,p(a)}` is the lift `ξ_a = C_a ζ` (`gwIsoMixA_xi`) for
  `L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`; `gwIsoQ_Sh_witness`: the hypotheses are satisfiable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The telescoping partition -/

section Gam

variable {β : ℝ → ℝ}

/-- **The telescoping partition** `γ_L(x) = β(x - 1 - (L-2)/2) - β(x + L - 1 - (L-2)/2)`. -/
def gwIsoQ_gam (β : ℝ → ℝ) (L x : ℝ) : ℝ :=
  β (x - 1 - (L - 2) / 2) - β (x + L - 1 - (L - 2) / 2)

lemma gwIsoQ_gam_eq (β : ℝ → ℝ) (L x : ℝ) :
    gwIsoQ_gam β L x = β (x - L / 2) - β (x + L / 2) := by
  rw [gwIsoQ_gam, show x - 1 - (L - 2) / 2 = x - L / 2 by ring,
    show x + L - 1 - (L - 2) / 2 = x + L / 2 by ring]

lemma gwIsoQ_contDiff_gam (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => gwIsoQ_gam β q.1 q.2 := by
  unfold gwIsoQ_gam
  fun_prop

/-- `γ_L` vanishes for `|x| ≥ L/2 + 1`. -/
lemma gwIsoQ_gam_zero (hβ : IsCutoff β) {L x : ℝ} (hL : 0 ≤ L) (hx : L / 2 + 1 ≤ |x|) :
    gwIsoQ_gam β L x = 0 := by
  rw [gwIsoQ_gam_eq]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [hβ.zero_of_ge (by linarith), hβ.zero_of_ge (by linarith), sub_zero]
  · rw [abs_of_neg h] at hx
    rw [hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith), sub_self]

/-- **Three translates add up to `1`**: `γ_L(x - L) + γ_L(x) + γ_L(x + L) = 1` for
`|x| ≤ 3L/2 - 1`. -/
lemma gwIsoQ_gam_sum3 (hβ : IsCutoff β) {L x : ℝ} (hx : |x| ≤ 3 * L / 2 - 1) :
    ∑ n ∈ ({-1, 0, 1} : Finset ℤ), gwIsoQ_gam β L (x + n * L) = 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [gwIsoQ_gam_eq, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero,
    neg_mul, one_mul]
  have h1 := abs_le.1 hx
  have e1 : β (x + -L - L / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e2 : β (x + L + L / 2) = 0 := hβ.zero_of_ge (by linarith)
  rw [show x + -L + L / 2 = x - L / 2 by ring, show x + L - L / 2 = x + L / 2 by ring, e1, e2]
  ring

end Gam

/-! ## 2. The maps and the coefficients -/

section Maps

variable (L₀ ϑ₀ S : ℝ)

/-- **The saturated shear, translated**:
`ψ_{n,p}(s, t) = (s + (L/L₀ - 1) T(s) + nL, t + (ϑ - ϑ₀)/L₀ · T(s) + nϑ)`, `p = (L, ϑ)`. -/
def gwIsoQ_Psi (n : ℤ) (p x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + (p.1 / L₀ - 1) * gwIsoQ_sat S x.1 + n * p.1,
    x.2 + (p.2 - ϑ₀) / L₀ * gwIsoQ_sat S x.1 + n * p.2)

/-- **The coefficient** `b_{n,p}(s, t) = ρ(s) γ_L(sL/L₀ + nL)`. -/
def gwIsoQ_coefN (β ρ : ℝ → ℝ) (n : ℤ) (p x : ℝ × ℝ) : ℝ :=
  ρ x.1 * gwIsoQ_gam β p.1 (x.1 * p.1 / L₀ + n * p.1)

/-- The parameter domain `B = {(L, ϑ) | L > 0}`. -/
def gwIsoQ_B : Set (ℝ × ℝ) := {p | 0 < p.1}

lemma gwIsoQ_isOpen_B : IsOpen gwIsoQ_B := isOpen_lt continuous_const continuous_fst

/-- **On the band `|s| ≤ S`, `ψ_{n,p}` is the shear `C_p` translated by `n λ_p`**. -/
lemma gwIsoQ_Psi_band {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (n : ℤ) (p : ℝ × ℝ) {x : ℝ × ℝ}
    (hx : |x.1| ≤ S) :
    gwIsoQ_Psi L₀ ϑ₀ S n p x =
      (x.1 * p.1 / L₀ + n * p.1, x.2 + (p.2 - ϑ₀) / L₀ * x.1 + n * p.2) := by
  rw [gwIsoQ_Psi, gwIsoQ_sat_eq_self hx]
  ext
  · simp only; field_simp; ring
  · rfl

/-- The translate `n` is the translate `0` shifted by `n p`. -/
lemma gwIsoQ_Psi_n (n : ℤ) (p x : ℝ × ℝ) :
    gwIsoQ_Psi L₀ ϑ₀ S n p x = gwIsoQ_Psi L₀ ϑ₀ S 0 p x + ((n : ℝ) * p.1, (n : ℝ) * p.2) := by
  simp only [gwIsoQ_Psi, Int.cast_zero, zero_mul, add_zero, Prod.mk_add_mk]

/-- The translation part `d_n(p) = n p`. -/
def gwIsoQ_d (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ := ((n : ℝ) * p.1, (n : ℝ) * p.2)

/-- The bounded part `r(p, x) = ((L/L₀ - 1) T(s), (ϑ - ϑ₀)/L₀ · T(s))`. -/
def gwIsoQ_r (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((z.1.1 / L₀ - 1) * gwIsoQ_sat S z.2.1, (z.1.2 - ϑ₀) / L₀ * gwIsoQ_sat S z.2.1)

lemma gwIsoQ_Psi_eq_nf (n : ℤ) :
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) => gwIsoQ_Psi L₀ ϑ₀ S n q.1 q.2) =
      c51_nf (gwIsoQ_d n) (gwIsoQ_r L₀ ϑ₀ S) := by
  funext q
  simp only [gwIsoQ_Psi, c51_nf, gwIsoQ_d, gwIsoQ_r]
  ext <;> simp <;> ring

end Maps

/-! ## 3. Bounds of the class `c51_Bdd` -/

section Bdd

/-- **Functions of `(p, s)` vanishing for `|s| > R`** have all derivatives bounded, locally
uniformly in `p`. -/
lemma gwIsoQ_c51Bdd_of_vanish {B : Set (ℝ × ℝ)} {g : (ℝ × ℝ) × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {R : ℝ} (hR : ∀ q s, R < |s| → g (q, s) = 0) :
    c51_Bdd B fun z : (ℝ × ℝ) × (ℝ × ℝ) => g (z.1, z.2.1) := by
  intro n p₀ _
  set L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
  have hK : IsCompact (Metric.closedBall p₀ 1 ×ˢ Icc (-R) R) :=
    (isCompact_closedBall p₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).continuousOn
  have hzero : ∀ w : (ℝ × ℝ) × ℝ, R < |w.2| → iteratedFDeriv ℝ n g w = 0 := by
    intro w hw
    have hev : g =ᶠ[𝓝 w] fun _ => 0 := by
      have ho : IsOpen {w : (ℝ × ℝ) × ℝ | R < |w.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [ho.mem_nhds hw] with w' hw'
      exact hR w'.1 w'.2 hw'
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  refine ⟨max C 0 * ‖L‖ ^ n, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p₀ one_pos] with p hp x
  rw [show (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g (z.1, z.2.1)) = g ∘ L from rfl,
    L.iteratedFDeriv_comp_right hg _ (le_inf_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hLz : L (p, x) = (p, x.1) := rfl
  rw [hLz]
  rcases le_or_gt (|x.1|) R with h | h
  · exact (hC _ ⟨hp, abs_le.1 h⟩).trans (le_max_left _ _)
  · rw [hzero (p, x.1) h, norm_zero]; exact le_max_right _ _

end Bdd

/-! ## 4. The hypotheses of Theorem 5.1 -/

section Hyp

variable {L₀ : ℝ} (ϑ₀ S : ℝ)

lemma gwIsoQ_contDiff_r : ContDiff ℝ ∞ (gwIsoQ_r L₀ ϑ₀ S) := by
  have hT := gwIsoQ_contDiff_sat S
  unfold gwIsoQ_r
  fun_prop

/-- The derivative of the slice `x ↦ r(p, x)`. -/
lemma gwIsoQ_hasFDerivAt_r (p x : ℝ × ℝ) :
    HasFDerivAt (fun y => gwIsoQ_r L₀ ϑ₀ S (p, y))
      (((p.1 / L₀ - 1) • gwIsoQ_satD S x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((p.2 - ϑ₀) / L₀) • gwIsoQ_satD S x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
  have hT : HasFDerivAt (fun y : ℝ × ℝ => gwIsoQ_sat S y.1)
      (gwIsoQ_satD S x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (gwIsoQ_hasDerivAt_sat S x.1).comp_hasFDerivAt x (hasFDerivAt_fst)
  exact (hT.const_mul (p.1 / L₀ - 1)).prodMk (hT.const_mul ((p.2 - ϑ₀) / L₀))

lemma gwIsoQ_bdd_r : c51_Bdd gwIsoQ_B (gwIsoQ_r L₀ ϑ₀ S) := by
  have hT := gwIsoQ_contDiff_sat S
  set f₀ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => gwIsoQ_sat S z.2.1 with hf₀
  set g₁ : ℝ × ℝ → ℝ := fun q => q.1 / L₀ - 1 with hg₁
  set g₂ : ℝ × ℝ → ℝ := fun q => (q.2 - ϑ₀) / L₀ with hg₂
  set f₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => g₁ z.1 with hf₁
  set f₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => g₂ z.1 with hf₂
  have hTb : c51_Bdd gwIsoQ_B f₀ :=
    c51_Bdd.ofGlobal (B := gwIsoQ_B) hT (gwIsoQ_sat_iteratedFDeriv_bdd S)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
  have hTs : ContDiff ℝ ∞ f₀ := hT.comp (contDiff_fst.comp contDiff_snd)
  have hg1 : ContDiff ℝ ∞ g₁ := (contDiff_fst.div_const L₀).sub contDiff_const
  have hg2 : ContDiff ℝ ∞ g₂ := (contDiff_snd.sub contDiff_const).div_const L₀
  have hf1 : ContDiff ℝ ∞ f₁ := hg1.comp contDiff_fst
  have hf2 : ContDiff ℝ ∞ f₂ := hg2.comp contDiff_fst
  have hs1 : ContDiff ℝ ∞ fun z => f₁ z * f₀ z := hf1.mul hTs
  have hs2 : ContDiff ℝ ∞ fun z => f₂ z * f₀ z := hf2.mul hTs
  have h1 : c51_Bdd gwIsoQ_B fun z => f₁ z * f₀ z :=
    c51_Bdd.mul (G := f₁) (H := f₀) hf1 hTs (c51_Bdd.ofParam (g := g₁) hg1) hTb
  have h2 : c51_Bdd gwIsoQ_B fun z => f₂ z * f₀ z :=
    c51_Bdd.mul (G := f₂) (H := f₀) hf2 hTs (c51_Bdd.ofParam (g := g₂) hg2) hTb
  have h := c51_Bdd.add
    (G := fun z => ContinuousLinearMap.inl ℝ ℝ ℝ (f₁ z * f₀ z))
    (H := fun z => ContinuousLinearMap.inr ℝ ℝ ℝ (f₂ z * f₀ z))
    ((ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff.comp hs1)
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff.comp hs2)
    (c51_Bdd.clm_comp (G := fun z => f₁ z * f₀ z) hs1 h1 (ContinuousLinearMap.inl ℝ ℝ ℝ))
    (c51_Bdd.clm_comp (G := fun z => f₂ z * f₀ z) hs2 h2 (ContinuousLinearMap.inr ℝ ℝ ℝ))
  have e : (fun z => ContinuousLinearMap.inl ℝ ℝ ℝ (f₁ z * f₀ z) +
      ContinuousLinearMap.inr ℝ ℝ ℝ (f₂ z * f₀ z)) = gwIsoQ_r L₀ ϑ₀ S := by
    funext z
    ext <;> simp [gwIsoQ_r, hf₀, hf₁, hf₂, hg₁, hg₂]
  rwa [e] at h

/-- `1 + (L/L₀ - 1) φ > 0` for `L, L₀ > 0` and `φ ∈ [0, 1]`. -/
lemma gwIsoQ_slope_pos (hL₀ : 0 < L₀) {L : ℝ} (hL : 0 < L) (φ : ℝ) (h0 : 0 ≤ φ)
    (h1 : φ ≤ 1) : 0 < 1 + (L / L₀ - 1) * φ := by
  have : 0 < L / L₀ := div_pos hL hL₀
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; norm_num
  · nlinarith

/-- **The first component of `ψ_{n,p}` is strictly increasing in `s`.** -/
lemma gwIsoQ_strictMono_fst (hL₀ : 0 < L₀) {L : ℝ} (hL : 0 < L) :
    StrictMono fun s => s + (L / L₀ - 1) * gwIsoQ_sat S s := by
  refine strictMono_of_deriv_pos fun s => ?_
  have hd : HasDerivAt (fun s => s + (L / L₀ - 1) * gwIsoQ_sat S s)
      (1 + (L / L₀ - 1) * gwIsoQ_satD S s) s :=
    (hasDerivAt_id s).add ((gwIsoQ_hasDerivAt_sat S s).const_mul _)
  rw [hd.deriv]
  exact gwIsoQ_slope_pos hL₀ hL _ (gwIsoQ_satD_nonneg S s) (gwIsoQ_satD_le_one S s)

/-- **The normal form**: `ψ_{n,p} = x + n p + r(p, x)` satisfies `c51_NormalForm` on `B`. -/
theorem gwIsoQ_normalForm (hL₀ : 0 < L₀) (n : ℤ) :
    c51_NormalForm gwIsoQ_B (gwIsoQ_d n) (gwIsoQ_r L₀ ϑ₀ S) where
  isOpen := gwIsoQ_isOpen_B
  smooth_d := by unfold gwIsoQ_d; fun_prop
  smooth_r := gwIsoQ_contDiff_r ϑ₀ S
  per_r _ _ _ := rfl
  bdd_r := gwIsoQ_bdd_r ϑ₀ S
  decay := by
    intro p₀ _ ε hε
    refine ⟨|S| + 2, Eventually.of_forall fun p x hx => ?_⟩
    rw [(gwIsoQ_hasFDerivAt_r ϑ₀ S p x).fderiv, gwIsoQ_satD_zero hx.le]
    simp only [zero_smul, smul_zero]
    rw [show (ContinuousLinearMap.prod (0 : ℝ × ℝ →L[ℝ] ℝ) 0) = 0 from rfl, norm_zero]
    exact hε.le
  inj := by
    intro p hp x y k hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [c51_nf, gwIsoQ_d, gwIsoQ_r, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    have hs : x.1 = y.1 := (gwIsoQ_strictMono_fst S hL₀ hp).injective (by
      show x.1 + _ = y.1 + _
      linarith)
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simp [hs]
    · simp only [Prod.snd_add]
      rw [hs] at h2
      linarith
  det_ne := by
    intro p hp x
    rw [c51_fderiv_nf_slice (gwIsoQ_contDiff_r ϑ₀ S), (gwIsoQ_hasFDerivAt_r ϑ₀ S p x).fderiv]
    set A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      ((p.1 / L₀ - 1) • gwIsoQ_satD S x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((p.2 - ϑ₀) / L₀) • gwIsoQ_satD S x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) with hA
    have hpos := gwIsoQ_slope_pos hL₀ hp _ (gwIsoQ_satD_nonneg S x.1)
      (gwIsoQ_satD_le_one S x.1)
    have hker : LinearMap.ker (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have h1 : w.1 + (p.1 / L₀ - 1) * (gwIsoQ_satD S x.1 * w.1) = 0 := by
        simpa [hA, smul_eq_mul] using congrArg Prod.fst hw
      have h2 : w.2 + (p.2 - ϑ₀) / L₀ * (gwIsoQ_satD S x.1 * w.1) = 0 := by
        simpa [hA, smul_eq_mul] using congrArg Prod.snd hw
      have hw1 : w.1 = 0 := by
        have : (1 + (p.1 / L₀ - 1) * gwIsoQ_satD S x.1) * w.1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hpos.ne'
        · exact h
      have hw2 : w.2 = 0 := by rw [hw1] at h2; simpa using h2
      exact Prod.ext hw1 hw2
    have hu : IsUnit (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

variable {β ρ : ℝ → ℝ}

lemma gwIsoQ_contDiff_coefN (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => gwIsoQ_coefN L₀ β ρ n q.1 q.2 := by
  unfold gwIsoQ_coefN gwIsoQ_gam
  fun_prop

/-- **Theorem 5.1 applies to each translate**: `(b_n, ψ_n)` satisfies `c51_Hyp` on
`B = {p | 0 < p.1}`. -/
theorem gwIsoQ_c51Hyp (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (n : ℤ) :
    c51_Hyp gwIsoQ_B (fun q => gwIsoQ_coefN L₀ β ρ n q.1 q.2)
      (fun q => gwIsoQ_Psi L₀ ϑ₀ S n q.1 q.2) := by
  have hM := (gwIsoQ_normalForm ϑ₀ S hL₀ n).mapHyp
  rw [← gwIsoQ_Psi_eq_nf] at hM
  obtain ⟨R, -, hR⟩ := hρc.exists_pos_le_norm
  set g : (ℝ × ℝ) × ℝ → ℝ := fun w => ρ w.2 * gwIsoQ_gam β w.1.1 (w.2 * w.1.1 / L₀ + n * w.1.1)
    with hg_def
  have hg : ContDiff ℝ ∞ g := by
    simp only [hg_def, gwIsoQ_gam]
    fun_prop
  have hgR : ∀ q s, R < |s| → g (q, s) = 0 := fun q s hs => by
    simp only [hg_def]
    rw [hR s (by rw [Real.norm_eq_abs]; exact hs.le), zero_mul]
  have hbdd : c51_Bdd gwIsoQ_B (fun q : (ℝ × ℝ) × (ℝ × ℝ) => gwIsoQ_coefN L₀ β ρ n q.1 q.2) := by
    have h0 := gwIsoQ_c51Bdd_of_vanish (B := gwIsoQ_B) hg hgR
    have e : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g (z.1, z.2.1)) =
        fun q => gwIsoQ_coefN L₀ β ρ n q.1 q.2 := by
      funext z; simp only [hg_def, gwIsoQ_coefN]
    rwa [e] at h0
  exact ⟨gwIsoQ_isOpen_B, gwIsoQ_contDiff_coefN hβ hρ n, hM.smooth, fun _ _ _ => rfl, hM.per,
    hM.inj, hbdd, hM.bdd, hM.det, hM.disp⟩

end Hyp

/-! ## 5. Coordinatewise operators -/

section Diag

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ι : Type*)

/-- `T` acting on each coordinate of `ι → X`. -/
def gwIsoQ_diag (T : X →L[ℝ] X) : (ι → X) →L[ℝ] (ι → X) :=
  ContinuousLinearMap.pi fun i => T.comp (ContinuousLinearMap.proj i)

lemma gwIsoQ_diag_apply (T : X →L[ℝ] X) (u : ι → X) (i : ι) :
    gwIsoQ_diag ι T u i = T (u i) := rfl

lemma gwIsoQ_norm_diag_le [Fintype ι] (T : X →L[ℝ] X) : ‖gwIsoQ_diag ι T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _))

/-- `GwIsoQ_Loc` passes to the coordinatewise operators. -/
theorem gwIsoQ_loc_diag [Fintype ι] {Λ : Type*} [TopologicalSpace Λ] {T : Λ → X →L[ℝ] X} {a : Λ}
    (h : GwIsoQ_Loc T a) : GwIsoQ_Loc (fun b => gwIsoQ_diag ι (T b)) a := by
  obtain ⟨⟨C, hC⟩, hc⟩ := h
  exact ⟨⟨C, hC.mono fun b hb => (gwIsoQ_norm_diag_le ι _).trans hb⟩,
    fun u => continuousAt_pi.2 fun i => hc (u i)⟩

end Diag

/-! ## 6. The shear family -/

section Sh

variable (L₀ ϑ₀ S : ℝ) (β ρ : ℝ → ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)

/-- The translate `n`: `u ↦ b_{n,p} · (u ∘ ψ̄_{n,p})` on `H^{k,δ}`. -/
def gwIsoQ_ShN (n : ℤ) (p : ℝ × ℝ) : H k hδ →L[ℝ] H k hδ :=
  c51_opH (fun x => gwIsoQ_Psi L₀ ϑ₀ S n p x) k hδ (fun x => gwIsoQ_coefN L₀ β ρ n p x)

/-- **The shear family on `H^{k,δ}`**: the sum of the three translates. -/
def gwIsoQ_Sh1 (p : ℝ × ℝ) : H k hδ →L[ℝ] H k hδ :=
  gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ (-1) p + gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 0 p +
    gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 1 p

/-- **The shear family on `ι → H^{k,δ}`**, coordinatewise. -/
def gwIsoQ_Sh (ι : Type*) [Fintype ι] (p : ℝ × ℝ) : (ι → H k hδ) →L[ℝ] (ι → H k hδ) :=
  gwIsoQ_diag ι (gwIsoQ_Sh1 L₀ ϑ₀ S β ρ k hδ p)

lemma gwIsoQ_Sh_apply (ι : Type*) [Fintype ι] (p : ℝ × ℝ) (u : ι → H k hδ) (i : ι) :
    gwIsoQ_Sh L₀ ϑ₀ S β ρ k hδ ι p u i = gwIsoQ_Sh1 L₀ ϑ₀ S β ρ k hδ p (u i) := rfl

variable {L₀ β ρ}

lemma gwIsoQ_ShN_loc (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (n : ℤ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ gwIsoQ_B) :
    GwIsoQ_Loc (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ n) p₀ :=
  gwIsoQ_c51_loc (gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc n) hp₀ k hδ

lemma gwIsoQ_Sh1_loc (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ gwIsoQ_B) :
    GwIsoQ_Loc (gwIsoQ_Sh1 L₀ ϑ₀ S β ρ k hδ) p₀ :=
  gwIsoQ_loc_add (gwIsoQ_loc_add (gwIsoQ_ShN_loc ϑ₀ S k hδ hL₀ hβ hρ hρc (-1) hp₀)
    (gwIsoQ_ShN_loc ϑ₀ S k hδ hL₀ hβ hρ hρc 0 hp₀))
    (gwIsoQ_ShN_loc ϑ₀ S k hδ hL₀ hβ hρ hρc 1 hp₀)

/-- **The shear family is bounded uniformly near every `p₀ ∈ B` and strongly continuous at
`p₀`.** -/
theorem gwIsoQ_Sh_loc (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (ι : Type*) [Fintype ι] {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ gwIsoQ_B) :
    GwIsoQ_Loc (gwIsoQ_Sh L₀ ϑ₀ S β ρ k hδ ι) p₀ :=
  gwIsoQ_loc_diag ι (gwIsoQ_Sh1_loc ϑ₀ S k hδ hL₀ hβ hρ hρc hp₀)

/-- **Almost everywhere**, `Sh_p u = Σ_n b_{n,p} · (u ∘ ψ̄_{n,p})` for `p ∈ B`. -/
theorem gwIsoQ_Sh1_ae (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {p : ℝ × ℝ} (hp : p ∈ gwIsoQ_B) (u : H k hδ) :
    (valCLM k hδ (gwIsoQ_Sh1 L₀ ϑ₀ S β ρ k hδ p u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
        gwIsoQ_coefN L₀ β ρ n p x * valCLM k hδ u (c51_bar (gwIsoQ_Psi L₀ ϑ₀ S n p) x) := by
  have hN : ∀ n : ℤ, (valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ n p u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => gwIsoQ_coefN L₀ β ρ n p x *
        valCLM k hδ u (c51_bar (gwIsoQ_Psi L₀ ϑ₀ S n p) x) := fun n =>
    c51_coeFn_opH ((gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc n).ok hp) u
  have e : valCLM k hδ (gwIsoQ_Sh1 L₀ ϑ₀ S β ρ k hδ p u) =
      valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ (-1) p u) +
        valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 0 p u) +
        valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 1 p u) := by
    simp only [gwIsoQ_Sh1, add_apply, map_add]
  rw [e]
  filter_upwards [Lp.coeFn_add (valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ (-1) p u) +
      valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 0 p u))
      (valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 1 p u)),
    Lp.coeFn_add (valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ (-1) p u))
      (valCLM k hδ (gwIsoQ_ShN L₀ ϑ₀ S β ρ k hδ 0 p u)),
    hN (-1), hN 0, hN 1] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

end Sh

/-! ## 7. The family along the gluing parameters -/

section Param

/-- `p(b) = (R(b) + 2, θ(b))`, the period `λ_b` of the neck at `b`. -/
def gwIsoQ_pb (a₀ b : ℂ) : ℝ × ℝ := (glLength b + 2, gwIsoPa_theta a₀ b)

lemma gwIsoQ_pb_mem_B {a₀ a : ℂ} (ha : a ∈ gwIsoPa_W a₀) : gwIsoQ_pb a₀ a ∈ gwIsoQ_B := by
  have := four_lt_glLength (gwIsoPa_W_ne ha) ha.2.1
  change 0 < glLength a + 2
  linarith

lemma gwIsoQ_continuousAt_pb {a₀ a : ℂ} (ha : a ∈ gwIsoPa_W a₀) :
    ContinuousAt (gwIsoQ_pb a₀) a :=
  ((gwIsoPa_contDiffAt_len (gwIsoPa_W_ne ha)).continuousAt.add continuousAt_const).prodMk
    ((gwIsoPa_theta_contDiffOn a₀).continuousOn.continuousAt
      ((gwIsoPa_isOpen_V a₀).mem_nhds ha.1))

variable {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)

/-- **Along the gluing parameters**: `b ↦ Sh_{p(b)}` is bounded uniformly near every `a ∈ W` and
strongly continuous at `a`. -/
theorem gwIsoQ_Sh_b_loc (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (ι : Type*) [Fintype ι] {a₀ a : ℂ} (ha : a ∈ gwIsoPa_W a₀) :
    GwIsoQ_Loc (fun b => gwIsoQ_Sh L₀ ϑ₀ S β ρ k hδ ι (gwIsoQ_pb a₀ b)) a :=
  gwIsoQ_loc_param (gwIsoQ_Sh_loc ϑ₀ S k hδ hL₀ hβ hρ hρc ι (gwIsoQ_pb_mem_B ha))
    (gwIsoQ_continuousAt_pb ha)

/-- The reference values `L₀ = R(a₀) + 2 > 0`, `ϑ₀ = θ(a₀)` are admissible. -/
lemma gwIsoQ_pb_self_pos {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < 1 / 2) :
    0 < (gwIsoQ_pb a₀ a₀).1 :=
  gwIsoQ_pb_mem_B (gwIsoPa_mem_W ha0 ha1)

end Param

/-- **On the band, the translate `n = 0` at `p(a)` is the lift `ξ_a = C_a ζ` of the transition
map** (`gwIsoMixA_xi`), for the reference values `L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`. -/
lemma gwIsoQ_Psi_xi {a₀ a : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < 1 / 2) (ha : a ∈ gwIsoPa_W a₀)
    (S : ℝ) {ζ : ℂ} (hζ : |ζ.re| ≤ S) :
    gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 S 0 (gwIsoQ_pb a₀ a) (ζ.re, ζ.im) =
      ((gwIsoMixA_xi a₀ a ζ).re, (gwIsoMixA_xi a₀ a ζ).im) := by
  have hL₀ := gwIsoQ_pb_self_pos ha0 ha1
  have hP : (gwIsoT_P a₀).L = glLength a₀ + 2 := gwIsoT_P_L ha0 ha1
  have h4 := four_lt_glLength (gwIsoPa_W_ne ha) ha.2.1
  have hP' : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).L = glLength a + 2 := by
    change max ((gwIsoT_P a₀).L + (gwIsoPa_shape a₀ a).re) 1 = _
    rw [hP, gwIsoPa_shape_re, max_eq_left (by linarith)]
    ring
  have hϑ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).ϑ - (gwIsoT_P a₀).ϑ =
      gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀ := by
    change (gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ a).im - (gwIsoT_P a₀).ϑ = _
    rw [gwIsoPa_shape_im]; ring
  rw [gwIsoQ_Psi_band _ S hL₀.ne' 0 _ hζ]
  simp only [gwIsoMixA_xi, gwIsoO_C_re, gwIsoO_C_im, hP, hP', hϑ, gwIsoQ_pb, Int.cast_zero,
    zero_mul, add_zero]
  ext
  · simp only
  · simp only; ring

/-! ## 8. Witness -/

/-- **The hypotheses are satisfiable**: with `L₀ = 1`, `ϑ₀ = 0`, `S = 0`, the cut-off
`β = stdCutoff` of (2.1) and `ρ = φ_0` (a smooth bump), every translate satisfies `c51_Hyp`, and
the shear family on `Fin 2 → H^{3,0}` has the two properties at `p₀ = (1, 0) ∈ B`. -/
theorem gwIsoQ_Sh_witness :
    (∀ n : ℤ, c51_Hyp gwIsoQ_B (fun q => gwIsoQ_coefN 1 stdCutoff (gwIsoQ_satD 0) n q.1 q.2)
      (fun q => gwIsoQ_Psi 1 0 0 n q.1 q.2)) ∧ ((1 : ℝ), (0 : ℝ)) ∈ gwIsoQ_B ∧
    GwIsoQ_Loc (gwIsoQ_Sh 1 0 0 stdCutoff (gwIsoQ_satD 0) 3 (le_refl (0 : ℝ)) (Fin 2))
      ((1 : ℝ), (0 : ℝ)) :=
  ⟨fun n => gwIsoQ_c51Hyp 0 0 one_pos isCutoff_stdCutoff.smooth (gwIsoQ_contDiff_satD 0)
      (gwIsoQ_hasCompactSupport_satD 0) n,
    show (0 : ℝ) < 1 from one_pos,
    gwIsoQ_Sh_loc 0 0 3 (le_refl (0 : ℝ)) one_pos isCutoff_stdCutoff.smooth
      (gwIsoQ_contDiff_satD 0) (gwIsoQ_hasCompactSupport_satD 0) (Fin 2)
      (show (0 : ℝ) < 1 from one_pos)⟩

/-- The point `a₀` itself lies in `W` (for `0 < |a₀| < 1/2`), so `gwIsoQ_Sh_b_loc` applies. -/
lemma gwIsoQ_Sh_b_witness {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < 1 / 2) :
    a₀ ∈ gwIsoPa_W a₀ ∧ 0 < (gwIsoQ_pb a₀ a₀).1 :=
  ⟨gwIsoPa_mem_W ha0 ha1, gwIsoQ_pb_self_pos ha0 ha1⟩

end GWMemoir
