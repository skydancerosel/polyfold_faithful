import GWMemoir.SaQFredJVBJoint

/-!
# Prop 4.12 (2) across `a = 0`: the cut-off gluing on the disk `{|a| < 1/2}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 165–169, Appendix 5.7).

**What (2) asserts at `a = 0`.**  The parameter set of Prop 4.12 is the disk `B_{1/2}`, which
contains `a = 0`: the map `A(a, u, η)` is defined for `a = 0` by the unglued pair
`(A(u⁺) η⁺, A(u⁻) η⁻)` (p. 106), and in the proof (p. 166) `g(0, u) = u⁺`, `f(0, η) = η⁺`.  So
(2) asserts that `(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on `B_{1/2} ⊕ E ⊕ E ⊕ F`, with the
unglued map at `a = 0`.

**Why the twist does not obstruct this.**  `R(a) = e^{1/|a|} - e → ∞` and `ϑ(a) = -arg(a)/2π`
has no limit as `a → 0`.  The cut-off gluing on the `x` half is
`β_{R+4}(β_R w_x + (1 - β_R) w_y(R - s, ϑ - t)) = β_R w_x + χ(s - R/2) w_y(R - s, ϑ - t)` with
`χ(x) = β(x - 2)(1 - β x)` carried by `|x| < 3` (`saQJVCZ_cutX_decomp`).  The twisted term is an
order-zero term of `GWMemoir.Neck.Term0K`: in the weights it loses `e^{-(δ_{m+1} - δ_m) R/2}`,
which beats every power of `e^{1/|a|}`, so it extends by `0` to an sc-smooth family across
`a = 0` whatever the twist does.  The remaining term is `w_x - (1 - β_R) w_x`; the family
`a ↦ [(1 - β_R) ·]`, extended by `0` at `a = 0`, is in the class `IsScFam n` for every `n`
(`saQJVCZ_isScFam_N`): it is bounded uniformly in `R`, loses `e^{-(δ_{m+1} - δ_m)(R/2 - 1)}`
from the weight `δ_{m+1}` to `δ_m` (`saQJVCZ_N_decay`), and its derivative in `a` is a localized
term (`saQJVCZ_Nder`).  The same holds on the `y` half (`saQJVCZ_cutY_decomp`).

## Main results

* `saQJVCZ_N`, `saQJVCZ_isScFam_N`: the far family `[(1 - β_{R(a)}) ·]`, `0` at `a = 0`, is in
  the class `IsScFam n` on the disk for every `n`, with the loss estimate
  `‖N(a) x‖_m ≤ c |a|² ‖x‖_{m+1}` (`saQJVCZ_N_decay`) and derivative family `saQJVCZ_Nder`.
* `saQJVCZ_cutXE`, `saQJVCZ_cutYE`: the cut-off gluings, extended by the unglued blocks
  `w_{jx,l}`, `w_{jy,l}` at `a = 0` (`saQJVCZ_cutXE_zero`, `saQJVCZ_cutYE_zero`); they are
  `saQJVB_cutXSc`, `saQJVB_cutYSc` at `(R(a), ϑ(a))` for `0 < |a| < 1/2`
  (`saQJVCZ_cutXE_of_mem`, `saQJVCZ_cutYE_of_mem`), and they are in the class `IsScFam n` on the
  disk for every `n` (`saQJVCZ_isScFam_cutXE`, `saQJVCZ_isScFam_cutYE`), so `(a, v) ↦` gluing is
  sc-smooth on `{|a| < 1/2} ⊕ blocks` (`saQJVCZ_cutXE_isScSmooth`, `saQJVCZ_cutYE_isScSmooth`).
* **`saQJVCZ_prop412_two_disk`**: for every section atlas, `(a, u, û, η) ↦ DL_a(u) û · η` is
  sc-smooth on `{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, on both halves; for
  `0 < |a| < 1/2` it is the map of `saQJVA_prop412_two_joint`, at `a = 0` it is the unglued
  `DM(u⁺)(û⁺) η` (the cut-off is the neck block itself), and on level `m` it is `saQJV_dL … m`
  with the extended gluings.
* `saQJVCZ_prop412_LP_disk`: the same for `(a, u, η) ↦ L_a(u) η` and `(a, u) ↦ P_a(u)`.

No hypotheses are added to those of `saQJVA_prop412_two_joint`; the nonzero section of
`saQJV_C1_witness` applies.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cut-off functions -/

section CutFun

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

/-- `β_{R+4} β_R = β_R`. -/
lemma saQJVCZ_ββ (R s : ℝ) : β (s - (R + 4) / 2) * β (s - R / 2) = β (s - R / 2) := by
  by_cases h : 1 ≤ s - R / 2
  · rw [hβ.zero_of_ge h, mul_zero]
  · rw [hβ.one_of_le _ (by linarith), one_mul]

/-- `(1 - β_{R-4})(1 - β_R) = 1 - β_R`. -/
lemma saQJVCZ_1β1β (R s : ℝ) :
    (1 - β (s - (R - 4) / 2)) * (1 - β (s - R / 2)) = 1 - β (s - R / 2) := by
  by_cases h : s - R / 2 ≤ -1
  · rw [hβ.one_of_le _ h]; ring
  · rw [hβ.zero_of_ge (by linarith)]; ring

/-- `1 - β(R/2 - s) = β(s - R/2)`. -/
lemma saQJVCZ_refl_1β (R s : ℝ) : 1 - β (R - s - R / 2) = β (s - R / 2) := by
  have h := hβ.symm (s - R / 2)
  rw [show R - s - R / 2 = -(s - R / 2) by ring]
  linarith

omit hβ

/-- `χ(x) = β(x - 2)(1 - β x)`: `β_{R+4}(1 - β_R) = χ(s - R/2)`. -/
def saQJVCZ_κX (β : ℝ → ℝ) (x : ℝ) : ℝ := β (x - 2) * (1 - β x)

/-- `κ(x) = (1 - β(x + 2)) β x`: `(1 - β_{R-4}) β_R = κ(s - R/2)`. -/
def saQJVCZ_κY (β : ℝ → ℝ) (x : ℝ) : ℝ := (1 - β (x + 2)) * β x

/-- `κ(-x)`: the reflected multiplier of the `y` half. -/
def saQJVCZ_κYr (β : ℝ → ℝ) (x : ℝ) : ℝ := saQJVCZ_κY β (-x)

lemma saQJVCZ_κX_shift (R s : ℝ) :
    β (s - (R + 4) / 2) * (1 - β (s - R / 2)) = saQJVCZ_κX β (s - R / 2) := by
  unfold saQJVCZ_κX; rw [show s - (R + 4) / 2 = s - R / 2 - 2 by ring]

lemma saQJVCZ_κY_shift (R s : ℝ) :
    (1 - β (s - (R - 4) / 2)) * β (s - R / 2) = saQJVCZ_κY β (s - R / 2) := by
  unfold saQJVCZ_κY; rw [show s - (R - 4) / 2 = s - R / 2 + 2 by ring]

lemma saQJVCZ_κY_refl (R s : ℝ) :
    saQJVCZ_κY β (R - s - R / 2) = saQJVCZ_κYr β (s - R / 2) := by
  unfold saQJVCZ_κYr; congr 1; ring

include hβ

lemma saQJVCZ_κX_zero {x : ℝ} (hx : 3 ≤ |x|) : saQJVCZ_κX β x = 0 := by
  unfold saQJVCZ_κX
  rcases le_abs'.1 hx with h | h
  · rw [hβ.one_of_le x (by linarith)]; ring
  · rw [hβ.zero_of_ge (by linarith)]; ring

lemma saQJVCZ_κY_zero {x : ℝ} (hx : 3 ≤ |x|) : saQJVCZ_κY β x = 0 := by
  unfold saQJVCZ_κY
  rcases le_abs'.1 hx with h | h
  · rw [hβ.one_of_le (x + 2) (by linarith)]; ring
  · rw [hβ.zero_of_ge (show 1 ≤ x by linarith)]; ring

lemma saQJVCZ_κYr_zero {x : ℝ} (hx : 3 ≤ |x|) : saQJVCZ_κYr β x = 0 :=
  saQJVCZ_κY_zero hβ (by rwa [abs_neg])

lemma saQJVCZ_contDiff_κX : ContDiff ℝ ∞ (saQJVCZ_κX β) :=
  (hβ.smooth.comp (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub hβ.smooth)

lemma saQJVCZ_contDiff_κYr : ContDiff ℝ ∞ (saQJVCZ_κYr β) :=
  ((contDiff_const.sub (hβ.smooth.comp (contDiff_id.add contDiff_const))).mul hβ.smooth).comp
    contDiff_neg

lemma saQJVCZ_hcs {f : ℝ → ℝ} (hf : ∀ x, 3 ≤ |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -3) (b := 3)) fun x hx => hf x (by
    by_contra h
    have h := not_le.1 h
    exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)

lemma saQJVCZ_mult_κX (n : ℕ) : Mult n (saQJVCZ_κX β) :=
  mult_of_hasCompactSupport (saQJVCZ_contDiff_κX hβ)
    (saQJVCZ_hcs hβ fun _ hx => saQJVCZ_κX_zero hβ hx) n

lemma saQJVCZ_mult_κYr (n : ℕ) : Mult n (saQJVCZ_κYr β) :=
  mult_of_hasCompactSupport (saQJVCZ_contDiff_κYr hβ)
    (saQJVCZ_hcs hβ fun _ hx => saQJVCZ_κYr_zero hβ hx) n

/-- `(1 - β)'` vanishes for `|s| ≥ 3`. -/
lemma saQJVCZ_deriv_1β_zero {s : ℝ} (hs : 3 ≤ |s|) : deriv (fun s => 1 - β s) s = 0 := by
  rcases le_abs'.1 hs with h | h
  · have hev : (fun s => 1 - β s) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show s < -1 by linarith)] with y hy
      rw [hβ.one_of_le y (le_of_lt hy)]; ring
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun s => 1 - β s) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with y hy
      rw [hβ.zero_of_ge (le_of_lt hy)]; ring
    rw [hev.deriv_eq, deriv_const]

omit hβ in
/-- Smooth functions with compact support are in the class `saQJVA_CBdd`. -/
lemma saQJVCZ_cbdd_of_hcs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    saQJVA_CBdd f where
  smooth := hf
  bdd i := by
    have hci : ∀ j, HasCompactSupport (iteratedDeriv j f) := fun j => by
      induction j with
      | zero => simpa using hc
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
    obtain ⟨C, hC⟩ := (hf.continuous_iteratedDeriv i
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (hci i)
    exact ⟨C, fun s => by simpa [Real.norm_eq_abs] using hC s⟩

lemma saQJVCZ_cbdd_κX : saQJVA_CBdd (saQJVCZ_κX β) :=
  saQJVCZ_cbdd_of_hcs (saQJVCZ_contDiff_κX hβ) (saQJVCZ_hcs hβ fun _ hx => saQJVCZ_κX_zero hβ hx)

lemma saQJVCZ_cbdd_κY : saQJVA_CBdd (saQJVCZ_κY β) :=
  saQJVCZ_cbdd_of_hcs ((contDiff_const.sub (hβ.smooth.comp (contDiff_id.add contDiff_const))).mul
    hβ.smooth) (saQJVCZ_hcs hβ fun _ hx => saQJVCZ_κY_zero hβ hx)

lemma saQJVCZ_cbdd_κYr : saQJVA_CBdd (saQJVCZ_κYr β) :=
  saQJVCZ_cbdd_of_hcs (saQJVCZ_contDiff_κYr hβ)
    (saQJVCZ_hcs hβ fun _ hx => saQJVCZ_κYr_zero hβ hx)

end CutFun

/-! ## 2. Identities of multipliers, shifts and reflections -/

section Ops

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma saQJVCZ_mulHL_mulHL {χ ψ ρ : ℝ → ℝ} (hχ : Mult n χ) (hψ : Mult n ψ) (hρ : Mult n ρ)
    (h : ∀ s, χ s * ψ s = ρ s) (u : H n hd) :
    mulHL χ hχ (mulHL ψ hψ u) = mulHL ρ hρ u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_mulHL χ hχ (mulHL ψ hψ u), val_mulHL ψ hψ u, val_mulHL _ hρ u]
    with x h1 h2 h3
  rw [h1, h2, h3, ← h]; ring

lemma saQJVCZ_mulHL_congr {χ ψ : ℝ → ℝ} (h : ∀ s, χ s = ψ s) (hχ : Mult n χ) (hψ : Mult n ψ)
    (u : H n hd) : mulHL χ hχ u = mulHL ψ hψ u := by
  obtain rfl : χ = ψ := funext h
  rfl

lemma saQJVCZ_mulHL_one_sub (χ : ℝ → ℝ) (hχ : Mult n χ) (h1 : Mult n fun s => 1 - χ s)
    (u : H n hd) : mulHL χ hχ u = u - mulHL (fun s => 1 - χ s) h1 u := by
  apply valCLM_injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [val_mulHL χ hχ u, val_mulHL _ h1 u,
    Lp.coeFn_sub (valCLM n hd u) (valCLM n hd (mulHL _ h1 u))] with x e1 e2 e3
  rw [e1, e3, Pi.sub_apply, e2]; ring

/-- **A translated multiplier is a conjugate by the translation.** -/
lemma saQJVCZ_mulHL_conj (χ : ℝ → ℝ) (hχ : Mult n χ) (c : ℝ) (hc : Mult n fun s => χ (s - c))
    (u : H n hd) : mulHL (fun s => χ (s - c)) hc u = shH c 0 (mulHL χ hχ (shH (-c) 0 u)) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT c 0).quasiMeasurePreserving
  filter_upwards [val_mulHL _ hc u, val_shH c 0 (mulHL χ hχ (shH (-c) 0 u)),
    hq.ae_eq_comp (val_mulHL χ hχ (shH (-c) 0 u)), hq.ae_eq_comp (val_shH (-c) 0 u),
    ae_snd_mem] with x h1 h2 h3 h4 h5
  simp only [Function.comp] at h3 h4
  have e := shT_shT (R := c) (ϑ := 0) h5
  rw [neg_zero] at e
  rw [h1, h2, h3, h4, e]
  rfl

/-- **The twisted term**: `χ(s - R/2) u(R - s, ϑ - t) = τ_{(R/2, 0)} χ τ_{(R/2, ϑ)} u(-s, -t)`. -/
lemma saQJVCZ_twist (κ : ℝ → ℝ) (hκ : ∀ n, Mult n κ) (R ϑ : ℝ)
    (hc : Mult n fun s => κ (s - R / 2)) (w : H n hd) :
    mulHL (fun s => κ (s - R / 2)) hc (reflH R ϑ w) =
      stK (mulMidK κ hκ) lA lC n hd (R, ϑ) (reflH 0 0 w) := by
  rw [saQJVCZ_mulHL_conj κ (hκ n) (R / 2) hc, reflH_eq_shH R ϑ w, shH_comp_shH]
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lC_apply, mulMidK_P]
  rw [show -(R / 2) + R = R / 2 by ring, zero_add]

/-- The reflection of a multiplier. -/
lemma saQJVCZ_refl_mulHL {χ ρ : ℝ → ℝ} (hχ : Mult n χ) (R ϑ : ℝ) (hρ : Mult n ρ)
    (h : ∀ s, χ (R - s) = ρ s) (u : H n hd) :
    reflH R ϑ (mulHL χ hχ u) = mulHL ρ hρ (reflH R ϑ u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  filter_upwards [val_reflH R ϑ (mulHL χ hχ u), hq.ae_eq_comp (val_mulHL χ hχ u),
    val_mulHL _ hρ (reflH R ϑ u), val_reflH R ϑ u] with x h1 h2 h3 h4
  simp only [Function.comp] at h2
  rw [h1, h2, h3, h4, ← h]
  rfl

end Ops

/-! ## 3. The far cut-off `a ↦ [(1 - β_R) ·]` across `a = 0` -/

section Far

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (ℓ : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

open scoped Classical in
/-- **The far cut-off family**: `[(1 - β_{R(a)}) ·]` for `0 < |a| < 1/2`, and `0` otherwise. -/
def saQJVCZ_N (a : ℂ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  if a ∈ omgA then saQJVA_mulSc (saQJVA_cbdd_1β hβ) ℓ δ h0 hmono (glLength a / 2)
  else ScOperator.zeroOp _ _

variable {δ h0 hmono hβ ℓ}

lemma saQJVCZ_N_of_mem {a : ℂ} (ha : a ∈ omgA) (m : ℕ) (x : (Zs δ h0 hmono ℓ) m) :
    saQJVCZ_N δ h0 hmono hβ ℓ a m x =
      saQJVA_mulT (saQJVA_cbdd_1β hβ) (ℓ + m) (hdm m) (glLength a / 2) x := by
  simp only [saQJVCZ_N, if_pos ha]; rfl

lemma saQJVCZ_N_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : (Zs δ h0 hmono ℓ) m) :
    saQJVCZ_N δ h0 hmono hβ ℓ a m x = 0 := by
  simp only [saQJVCZ_N, if_neg ha]; rfl

variable (hβ)

/-- The translated multipliers are bounded uniformly in the translation. -/
lemma saQJVCZ_norm_mulT_le {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {d : ℝ} (hd : 0 ≤ d) (c : ℝ) (u : H k hd),
      ‖saQJVA_mulT hχ k hd c u‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM0, hM⟩ := hχ.bound_le k
  refine ⟨multK k M * Fintype.card (CylinderSobolev.idx k),
    mul_nonneg (multK_nonneg k hM0) (Nat.cast_nonneg _), fun {d} hd c u => ?_⟩
  have h := norm_mulHL_le ((hχ.shift c).mult k) hM0 (fun i hi s => by
    rw [iteratedDeriv_comp_sub_const]; exact hM i hi _) u
  calc ‖saQJVA_mulT hχ k hd c u‖ ≤ multK k M * (Fintype.card (CylinderSobolev.idx k) * ‖u‖) := h
    _ = _ := by ring

/-- **The loss of the far cut-off**: from the weight `δ_{m+1}` to `δ_m`, `[(1 - β_R) ·]` has
norm at most `K e^{2δ_m} e^{-(δ_{m+1} - δ_m)(R/2 - 1)}`, since `1 - β_R` is carried by
`s ≥ R/2 - 1`. -/
lemma saQJVCZ_decay_mul1β (k m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (R : ℝ) (x : H k (hdm m)) (x' : H k (hdm (m + 1))),
      valCLM k _ x = valCLM k _ x' →
        ‖saQJVA_mulT (saQJVA_cbdd_1β hβ) k (hdm m) (R / 2) x‖ ≤
          K * decayB δ m R * ‖x'‖ := by
  obtain ⟨M, hM0, hM⟩ := (saQJVA_cbdd_1β hβ).bound_le k
  refine ⟨multK k M * Fintype.card (CylinderSobolev.idx k),
    mul_nonneg (multK_nonneg k hM0) (Nat.cast_nonneg _), fun R x x' hxx' => ?_⟩
  set D := decayB δ m R
  have hD := decayB_pos δ m R
  have hb : ∀ i ≤ k, ∀ s, |guE (δ m) s * iteratedDeriv i (fun s => 1 - β (s - R / 2)) s| ≤
      M * D * |guE (δ (m + 1)) s| := by
    intro i hi s
    have e : iteratedDeriv i (fun s => 1 - β (s - R / 2)) s =
        iteratedDeriv i (fun s => 1 - β s) (s - R / 2) :=
      congrFun (iteratedDeriv_comp_sub_const i (fun s => 1 - β s) (R / 2)) s
    rw [e]
    by_cases hs : s - R / 2 < -1
    · have hev : (fun s => 1 - β s) =ᶠ[𝓝 (s - R / 2)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs] with y hy
        rw [hβ.one_of_le y (le_of_lt hy)]; ring
      rw [hev.iteratedDeriv_eq]
      have h00 : iteratedDeriv i (fun _ : ℝ => (0 : ℝ)) (s - R / 2) = 0 := by
        simp
      rw [h00, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hM0 hD.le) (abs_nonneg _)
    · have hs := not_lt.1 hs
      have habs : R / 2 - 1 ≤ |s| := le_trans (by linarith) (le_abs_self s)
      have hw := wd1 δ h0 hmono m habs
      rw [abs_mul, abs_of_pos (guE_pos _ _), abs_of_pos (guE_pos _ _)]
      calc guE (δ m) s * |iteratedDeriv i (fun s => 1 - β s) (s - R / 2)|
          ≤ (D * guE (δ (m + 1)) s) * M :=
            mul_le_mul hw (hM i hi _) (abs_nonneg _) (mul_pos hD (guE_pos _ _)).le
        _ = M * D * guE (δ (m + 1)) s := by ring
  have h : guSum (guE (δ m)) (mulHL (fun s => 1 - β (s - R / 2))
      (((saQJVA_cbdd_1β hβ).shift (R / 2)).mult k) x) ≤
      ENNReal.ofReal (multK k (M * D)) * guSum (guE (δ (m + 1))) x :=
    guSum_mulHL (measurable_guE _) _ (by positivity) hb x
  have h2 := norm_le_of_guSum hxx' (multK_nonneg k (by positivity)) h
  calc ‖saQJVA_mulT (saQJVA_cbdd_1β hβ) k (hdm m) (R / 2) x‖
      ≤ multK k (M * D) * Fintype.card (CylinderSobolev.idx k) * ‖x'‖ := h2
    _ = _ := by unfold multK; ring

variable {hβ}

/-- The uniform bound of the far family on every level. -/
lemma saQJVCZ_N_unif (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (x : (Zs δ h0 hmono ℓ) m),
    ‖saQJVCZ_N δ h0 hmono hβ ℓ a m x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hb⟩ := saQJVCZ_norm_mulT_le (saQJVA_cbdd_1β hβ) (ℓ + m)
  refine ⟨C, hC, fun a x => ?_⟩
  by_cases ha : a ∈ omgA
  · rw [saQJVCZ_N_of_mem ha]; exact hb _ _ _
  · rw [saQJVCZ_N_of_not ha, norm_zero]; positivity

/-- **The loss estimate** `‖N(a) x‖_m ≤ c |a|² ‖x‖_{m+1}`. -/
lemma saQJVCZ_N_decay (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a (ξ : (Zs δ h0 hmono ℓ) (m + 1)),
    ‖saQJVCZ_N δ h0 hmono hβ ℓ a m ((Zs δ h0 hmono ℓ).incl m ξ)‖ ≤ C * ‖a‖ ^ 2 * ‖ξ‖ := by
  obtain ⟨K, hK, hd⟩ := saQJVCZ_decay_mul1β (δ := δ) (h0 := h0) (hmono := hmono) hβ (ℓ + m) m
  obtain ⟨c, hc, hsq⟩ := decayB_le_sq δ hmono m
  refine ⟨K * c, by positivity, fun a ξ => ?_⟩
  by_cases ha : a ∈ omgA
  · rw [saQJVCZ_N_of_mem ha]
    have h1 := hd (glLength a) ((Zs δ h0 hmono ℓ).incl m ξ)
      (upW (h0 := h0) (hmono := hmono) ℓ m ξ) rfl
    have h2 : ‖upW (h0 := h0) (hmono := hmono) ℓ m ξ‖ ≤ ‖ξ‖ := norm_inclH_apply_le _ _ _ _ _
    have h3 := hsq a ha.1
    calc _ ≤ K * decayB δ m (glLength a) * ‖upW (h0 := h0) (hmono := hmono) ℓ m ξ‖ := h1
      _ ≤ K * (c * ‖a‖ ^ 2) * ‖ξ‖ := by
          gcongr
      _ = _ := by ring
  · rw [saQJVCZ_N_of_not ha, norm_zero]; positivity

end Far

/-! ## 4. The far family is in the class `IsScFam n` -/

section FarFam

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ℓ : ℕ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "ZZ" => Zs δ h0 hmono ℓ

/-- **Continuity of the far family** on every level, also at `a = 0`. -/
theorem saQJVCZ_N_famC :
    FamC (ballπ (ContinuousLinearMap.id ℝ ℂ)) (saQJVCZ_N δ h0 hmono hβ ℓ) := by
  intro m
  rintro ⟨a, x₀⟩ ⟨hp, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hΩ : a ∈ omgA
  · have hev : (fun q : ℂ × ZZ m => saQJVCZ_N δ h0 hmono hβ ℓ q.1 m q.2) =ᶠ[𝓝 (a, x₀)]
        fun q => saQJVA_mulT (saQJVA_cbdd_1β hβ) (ℓ + m) (hdm m) (glLength q.1 / 2) q.2 := by
      filter_upwards [continuousAt_fst.eventually ((isOpen_omg _).mem_nhds hΩ)] with q hq
      exact saQJVCZ_N_of_mem hq m q.2
    refine ContinuousAt.congr ?_ hev.symm
    have hT : ContinuousAt (fun a' : ℂ =>
        saQJVA_mulT (saQJVA_cbdd_1β hβ) (ℓ + m) (hdm m) (glLength a' / 2)) a :=
      (saQJVA_contDiff_mulT (ℓ + m) (hdm m) (saQJVA_cbdd_1β hβ)).continuous.continuousAt.comp
        ((continuousAt_glLength hΩ.1).div_const 2)
    exact (hT.comp_of_eq continuousAt_fst rfl).clm_apply continuousAt_snd
  · have ha0 : a = 0 := eq_zero_of_not_omg hp hΩ
    subst ha0
    obtain ⟨C, hC, hb⟩ := saQJVCZ_N_unif (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
      (ℓ := ℓ) m
    obtain ⟨C', hC', hdec⟩ := saQJVCZ_N_decay (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
      (ℓ := ℓ) m
    have hz : saQJVCZ_N δ h0 hmono hβ ℓ 0 m x₀ = 0 := saQJVCZ_N_of_not hΩ m x₀
    rw [ContinuousAt, hz]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hC0 : 0 < C + 1 := by linarith
    have hε3 : 0 < ε / (3 * (C + 1)) := div_pos hε (by linarith)
    obtain ⟨ξ, hξ⟩ := Metric.denseRange_iff.1 ((ZZ).denseRange_incl m) x₀ _ hε3
    have hev1 : ∀ᶠ q : ℂ × ZZ m in 𝓝 ((0 : ℂ), x₀),
        q.2 ∈ Metric.ball x₀ (ε / (3 * (C + 1))) :=
      continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hε3)
    have hlim : Tendsto (fun q : ℂ × ZZ m => C' * ‖q.1‖ ^ 2 * ‖ξ‖) (𝓝 ((0 : ℂ), x₀))
        (𝓝 0) := by
      have : Continuous fun q : ℂ × ZZ m => C' * ‖q.1‖ ^ 2 * ‖ξ‖ := by fun_prop
      simpa using this.tendsto ((0 : ℂ), x₀)
    have hev2 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
    filter_upwards [hev1, hev2] with q h1 h2
    rw [dist_zero_right]
    have e : saQJVCZ_N δ h0 hmono hβ ℓ q.1 m q.2 =
        saQJVCZ_N δ h0 hmono hβ ℓ q.1 m (q.2 - (ZZ).incl m ξ) +
          saQJVCZ_N δ h0 hmono hβ ℓ q.1 m ((ZZ).incl m ξ) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    have hd1 : ‖q.2 - (ZZ).incl m ξ‖ < 2 * (ε / (3 * (C + 1))) := by
      have := dist_triangle q.2 x₀ ((ZZ).incl m ξ)
      have h1' := Metric.mem_ball.1 h1
      rw [← dist_eq_norm]; linarith
    have hC1 : C * (2 * (ε / (3 * (C + 1)))) ≤ 2 * ε / 3 := by
      rw [show C * (2 * (ε / (3 * (C + 1)))) = 2 * ε / 3 * (C / (C + 1)) by
        field_simp]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one hC0).2 (by linarith))
    calc ‖saQJVCZ_N δ h0 hmono hβ ℓ q.1 m (q.2 - (ZZ).incl m ξ) +
          saQJVCZ_N δ h0 hmono hβ ℓ q.1 m ((ZZ).incl m ξ)‖
        ≤ C * ‖q.2 - (ZZ).incl m ξ‖ + C' * ‖q.1‖ ^ 2 * ‖ξ‖ :=
          (norm_add_le _ _).trans (add_le_add (hb _ _) (hdec _ _))
      _ < C * (2 * (ε / (3 * (C + 1)))) + ε / 3 := by
          rcases hC.eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul, zero_add, zero_add]; exact h2
          · exact add_lt_add (mul_lt_mul_of_pos_left hd1 h) h2
      _ ≤ 2 * ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- At `a = 0` the derivative of the far family is `0`. -/
lemma saQJVCZ_N_hasFDerivAt_zero (m : ℕ) (ξ : (Zs δ h0 hmono ℓ) (m + 1)) :
    HasFDerivAt (fun a => saQJVCZ_N δ h0 hmono hβ ℓ a m ((Zs δ h0 hmono ℓ).incl m ξ))
      (0 : ℂ →L[ℝ] (Zs δ h0 hmono ℓ) m) 0 := by
  obtain ⟨C, hC, hb⟩ := saQJVCZ_N_decay (δ := δ) (h0 := h0) (hmono := hmono) (hβ := hβ)
    (ℓ := ℓ) m
  have h0' : (0 : ℂ) ∉ omgA := fun h => h.1 rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, saQJVCZ_N_of_not h0', sub_zero, zero_apply]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (C * ‖ξ‖) (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (hb h ξ).trans_eq (by ring)

variable (δ h0 hmono hβ ℓ)

/-- `H^{ℓ+m+1, δ_{m+1}} → H^{ℓ+m, δ_{m+1}}`. -/
def saQJVCZ_upSc : ScOperator (Zs δ h0 hmono ℓ).shift (Ws δ h0 hmono ℓ) :=
  ofValShSc (fun m => inclH (δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m)
      (hdm (m + 1)) (by omega) le_rfl)
    fun _ _ _ h => h

/-- The multiplier `(1 - β)' = -β'`, carried by `|s| < 1`, as a localized middle operator. -/
def saQJVCZ_dM : MidK :=
  mulMidK (deriv fun s => 1 - β s) fun n => (saQJVA_cbdd_1β hβ).deriv.mult n

lemma saQJVCZ_loc_dM : (saQJVCZ_dM hβ).Loc :=
  loc_mulMidK _ fun _ hs => saQJVCZ_deriv_1β_zero hβ hs

/-- The derivative term `L ∘ S ∘ J ∘ R` with `S(c) = τ_{(R/2,0)} (1 - β)' τ_{(-R/2,0)}`. -/
def saQJVCZ_tN : TermK δ h0 hmono (Zs δ h0 hmono ℓ).shift (Zs δ h0 hmono ℓ) :=
  ⟨⟨saQJVCZ_dM hβ, lA, lB⟩, dec_of_loc δ h0 hmono (saQJVCZ_loc_dM hβ) halfShift_AB,
    per_AB _, ℓ, ScOperator.id _, saQJVCZ_upSc δ h0 hmono ℓ⟩

/-- The coefficient `-(dR(a) b)/2`. -/
abbrev saQJVCZ_φ : ℝ × ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- **The derivative family of the far family**: `(a, b) ↦ -(dR(a) b / 2) [(1 - β)'(s - R/2) ·]`. -/
def saQJVCZ_Nder (q : ℂ × ℂ) : ScOperator (Zs δ h0 hmono ℓ).shift (Zs δ h0 hmono ℓ) :=
  termFamK πa (cfB saQJVCZ_φ) (saQJVCZ_tN δ h0 hmono hβ ℓ) q

theorem saQJVCZ_isScFam_Nder (n : ℕ) :
    IsScFam n (ℂ × ℂ) (Zs δ h0 hmono ℓ).shift (Zs δ h0 hmono ℓ)
      (ballπ (ContinuousLinearMap.id ℝ ℂ) ×ˢ univ) (saQJVCZ_Nder δ h0 hmono hβ ℓ) := by
  rw [← ballπ_πa]
  exact isScFam_termFamK n πa _ (coef_cfB n _)

variable {δ h0 hmono hβ ℓ}

lemma saQJVCZ_Nder_apply {a : ℂ} (ha : a ∈ omgA) (b : ℂ) (m : ℕ)
    (ξ : (Zs δ h0 hmono ℓ) (m + 1)) :
    saQJVCZ_Nder δ h0 hmono hβ ℓ (a, b) m ξ =
      (glLengthD a b / 2) • -(saQJVA_mulT (saQJVA_cbdd_1β hβ).deriv (ℓ + m) (hdm m)
        (glLength a / 2) ((Zs δ h0 hmono ℓ).incl m ξ)) := by
  have hq : ((a, b) : ℂ × ℂ) ∈ omg πa := ha
  rw [saQJVCZ_Nder, termFamK_of_mem _ hq]
  have hj : jSc δ h0 hmono ℓ m (saQJVCZ_upSc δ h0 hmono ℓ m ξ) = (Zs δ h0 hmono ℓ).incl m ξ :=
    valCLM_injective rfl
  change cfB saQJVCZ_φ (a, b) • stK (saQJVCZ_dM hβ) lA lB (ℓ + m) (hdm m) (cc a)
      (jSc δ h0 hmono ℓ m (saQJVCZ_upSc δ h0 hmono ℓ m ξ)) = _
  rw [hj]
  have e := saQJVCZ_mulHL_conj (deriv fun s => 1 - β s)
    ((saQJVA_cbdd_1β hβ).deriv.mult (ℓ + m)) (glLength a / 2)
    (((saQJVA_cbdd_1β hβ).deriv.shift (glLength a / 2)).mult (ℓ + m))
    ((Zs δ h0 hmono ℓ).incl m ξ)
  simp only [stK, lA_apply, lB_apply, cc]
  change _ • shH (glLength a / 2) 0 (mulHL (deriv fun s => 1 - β s) _
    (shH (-(glLength a / 2)) 0 _)) = _
  rw [← e]
  simp only [cfB, cfD, saQJVCZ_φ, ContinuousLinearMap.id_apply, glD,
    ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, one_mul]
  rw [smul_neg, ← neg_smul]
  congr 1
  ring

/-- **The derivative of the far family** is `saQJVCZ_Nder`, and `0` at `a = 0`. -/
theorem saQJVCZ_N_famD : FamD (ballπ (ContinuousLinearMap.id ℝ ℂ))
    (saQJVCZ_N δ h0 hmono hβ ℓ) (saQJVCZ_Nder δ h0 hmono hβ ℓ) := by
  intro m ξ a hp
  by_cases hΩ : a ∈ omgA
  swap
  · have ha0 : a = 0 := eq_zero_of_not_omg hp hΩ
    subst ha0
    refine ⟨0, saQJVCZ_N_hasFDerivAt_zero m ξ, fun b => ?_⟩
    have hq : ((0, b) : ℂ × ℂ) ∉ omg πa := hΩ
    rw [saQJVCZ_Nder, termFamK_of_not _ hq]; rfl
  set x := (Zs δ h0 hmono ℓ).incl m ξ
  set hχ := saQJVA_cbdd_1β hβ
  have hev : (fun a' => saQJVCZ_N δ h0 hmono hβ ℓ a' m x) =ᶠ[𝓝 a]
      fun a' => saQJVA_mulT hχ (ℓ + m) (hdm m) (glLength a' / 2) x := by
    filter_upwards [(isOpen_omg _).mem_nhds hΩ] with a' ha'
    exact saQJVCZ_N_of_mem ha' m x
  have hR : HasFDerivAt (fun a' => glLength a' / 2) ((1 / 2 : ℝ) • glLengthD a) a := by
    have := (hasFDerivAt_glLength hΩ.1).const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hT := HasFDerivAt.comp a
    (saQJVA_hasDerivAt_mulT hχ (ℓ + m) (hdm m) (glLength a / 2)).hasFDerivAt hR
  have happ := (ContinuousLinearMap.apply ℝ ((Zs δ h0 hmono ℓ) m) x).hasFDerivAt.comp a hT
  refine ⟨_, happ.congr_of_eventuallyEq hev, fun b => ?_⟩
  rw [saQJVCZ_Nder_apply hΩ b m ξ]
  change (((1 / 2 : ℝ) • glLengthD a) b) •
      (-(saQJVA_mulT (saQJVA_cbdd_1β hβ).deriv (ℓ + m) (hdm m) (glLength a / 2))) x = _
  rw [smul_apply, smul_eq_mul]
  congr 1
  ring

/-- **The far family is in the class `IsScFam n`**, for every `n`. -/
theorem saQJVCZ_isScFam_N (n : ℕ) :
    IsScFam n ℂ (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVCZ_N δ h0 hmono hβ ℓ) := by
  cases n with
  | zero => exact saQJVCZ_N_famC
  | succ n => exact ⟨saQJVCZ_N_famC, _, saQJVCZ_N_famD, saQJVCZ_isScFam_Nder δ h0 hmono hβ ℓ n⟩

end FarFam

/-! ## 5. The cut-off gluings across `a = 0` -/

section Core

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The `x` cut-off gluing, decomposed**: `β_{R+4}(β_R w_x + (1 - β_R) w_y(R - s, ϑ - t))`
is `w_x - (1 - β_R) w_x + χ(s - R/2) w_y(R - s, ϑ - t)`, and the last term is the order-zero
term `τ_{(R/2,0)} χ τ_{(R/2,ϑ)}` applied to `w_y(-s, -t)`. -/
lemma saQJVCZ_cutX_decomp (R ϑ : ℝ) {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (wx wy : H n hd) :
    saQJVA_mulT (saQJVA_cbdd_β hβ) n hd ((R + 4) / 2)
        (saQJVA_mulT (saQJVA_cbdd_β hβ) n hd (R / 2) wx +
          saQJVA_mulT (saQJVA_cbdd_1β hβ) n hd (R / 2) (reflH R ϑ wy)) =
      wx + (-1 : ℝ) • saQJVA_mulT (saQJVA_cbdd_1β hβ) n hd (R / 2) wx +
        stK (mulMidK (saQJVCZ_κX β) fun n => (saQJVCZ_cbdd_κX hβ).mult n) lA lC n hd (R, ϑ)
          (reflH 0 0 wy) := by
  simp only [saQJVA_mulT]
  rw [map_add, saQJVCZ_mulHL_mulHL _ _ (((saQJVA_cbdd_β hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_ββ hβ R s,
    saQJVCZ_mulHL_mulHL _ _ (((saQJVCZ_cbdd_κX hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_κX_shift R s,
    saQJVCZ_twist _ _ R ϑ,
    saQJVCZ_mulHL_one_sub _ _ (((saQJVA_cbdd_1β hβ).shift (R / 2)).mult n) wx,
    neg_one_smul, ← sub_eq_add_neg]

/-- **The `y` cut-off gluing, decomposed**: read at `(R - s, ϑ - t)`,
`(1 - β_{R-4})(β_R w_x + (1 - β_R) w_y(R - s, ϑ - t))` is
`w_y - (1 - β_R) w_y + κ(R/2 - s) w_x(R - s, ϑ - t)`. -/
lemma saQJVCZ_cutY_decomp (R ϑ : ℝ) {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (wx wy : H n hd) :
    reflH R ϑ (saQJVA_mulT (saQJVA_cbdd_1β hβ) n hd ((R - 4) / 2)
        (saQJVA_mulT (saQJVA_cbdd_β hβ) n hd (R / 2) wx +
          saQJVA_mulT (saQJVA_cbdd_1β hβ) n hd (R / 2) (reflH R ϑ wy))) =
      wy + (-1 : ℝ) • saQJVA_mulT (saQJVA_cbdd_1β hβ) n hd (R / 2) wy +
        stK (mulMidK (saQJVCZ_κYr β) fun n => (saQJVCZ_cbdd_κYr hβ).mult n) lA lC n hd (R, ϑ)
          (reflH 0 0 wx) := by
  simp only [saQJVA_mulT]
  rw [map_add, saQJVCZ_mulHL_mulHL _ _ (((saQJVCZ_cbdd_κY hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_κY_shift R s,
    saQJVCZ_mulHL_mulHL _ _ (((saQJVA_cbdd_1β hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_1β1β hβ R s, map_add,
    saQJVCZ_refl_mulHL _ R ϑ (((saQJVCZ_cbdd_κYr hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_κY_refl R s,
    saQJVCZ_refl_mulHL _ R ϑ (((saQJVA_cbdd_β hβ).shift (R / 2)).mult n)
      fun s => saQJVCZ_refl_1β hβ R s,
    reflH_reflH, saQJVCZ_twist _ _ R ϑ,
    saQJVCZ_mulHL_one_sub _ _ (((saQJVA_cbdd_1β hβ).shift (R / 2)).mult n) wy,
    neg_one_smul, ← sub_eq_add_neg, add_comm]

end Core

section Ext

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (l : Fin (Module.finrank ℝ E))

local notation "Bk" => blocks A δ h0 hmono
local notation "Z3" => Zs δ h0 hmono 3

/-- The order-zero term `χ(s - R/2) w_{jy,l}(R - s, ϑ - t)` of the `x` half. -/
def saQJVCZ_tX : Term0K δ h0 hmono Bk Z3 :=
  ⟨⟨mulMidK (saQJVCZ_κX β) fun n => (saQJVCZ_cbdd_κX hβ).mult n, lA, lC⟩,
    dec_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVCZ_κX_zero hβ hs) halfShift_AC,
    unif_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVCZ_κX_zero hβ hs) halfShift_AC,
    per_AC _, 3, ScOperator.id _,
    (saQJVA_reflSc 3 δ h0 hmono (0, 0)).comp (saQJVB_neckWSc δ h0 hmono (jy, l))⟩

/-- The order-zero term `κ(R/2 - s) w_{jx,l}(R - s, ϑ - t)` of the `y` half. -/
def saQJVCZ_tY : Term0K δ h0 hmono Bk Z3 :=
  ⟨⟨mulMidK (saQJVCZ_κYr β) fun n => (saQJVCZ_cbdd_κYr hβ).mult n, lA, lC⟩,
    dec_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVCZ_κYr_zero hβ hs) halfShift_AC,
    unif_of_loc δ h0 hmono (loc_mulMidK _ fun _ hs => saQJVCZ_κYr_zero hβ hs) halfShift_AC,
    per_AC _, 3, ScOperator.id _,
    (saQJVA_reflSc 3 δ h0 hmono (0, 0)).comp (saQJVB_neckWSc δ h0 hmono (jx, l))⟩

/-- `-1` as an sc-operator. -/
abbrev saQJVCZ_neg : ScOperator Z3 Z3 := smulSc (-1) (ScOperator.id _)

/-- **The `x` cut-off gluing across `a = 0`**: `w_{jx,l} - N(a) w_{jx,l} + t_X(a)`, which is
`saQJVB_cutXSc` at `(R(a), ϑ(a))` for `0 < |a| < 1/2` and the neck block `w_{jx,l}` at
`a = 0`. -/
def saQJVCZ_cutXE (a : ℂ) : ScOperator Bk Z3 :=
  saQJVB_neckWSc δ h0 hmono (jx, l) +
      (saQJVCZ_neg δ h0 hmono).comp
        ((saQJVCZ_N δ h0 hmono hβ 3 a).comp (saQJVB_neckWSc δ h0 hmono (jx, l))) +
    fam0K (saQJVCZ_tX δ h0 hmono hβ jy l) a

/-- **The `y` cut-off gluing across `a = 0`**: `w_{jy,l} - N(a) w_{jy,l} + t_Y(a)`. -/
def saQJVCZ_cutYE (a : ℂ) : ScOperator Bk Z3 :=
  saQJVB_neckWSc δ h0 hmono (jy, l) +
      (saQJVCZ_neg δ h0 hmono).comp
        ((saQJVCZ_N δ h0 hmono hβ 3 a).comp (saQJVB_neckWSc δ h0 hmono (jy, l))) +
    fam0K (saQJVCZ_tY δ h0 hmono hβ jx l) a

variable {δ h0 hmono hβ jx jy l}

/-- For `0 < |a| < 1/2` the extended `x` gluing is `saQJVB_cutXSc` at `(R(a), ϑ(a))`. -/
theorem saQJVCZ_cutXE_of_mem {a : ℂ} (ha : a ∈ omgA) :
    saQJVCZ_cutXE δ h0 hmono hβ jx jy l a = saQJVB_cutXSc δ h0 hmono hβ jx jy l (cc a) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutXE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_mem _ ha]
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_mem ha]
  exact (saQJVCZ_cutX_decomp hβ (glLength a) (glTwist a) _ _ _).symm

/-- For `0 < |a| < 1/2` the extended `y` gluing is `saQJVB_cutYSc` at `(R(a), ϑ(a))`. -/
theorem saQJVCZ_cutYE_of_mem {a : ℂ} (ha : a ∈ omgA) :
    saQJVCZ_cutYE δ h0 hmono hβ jx jy l a = saQJVB_cutYSc δ h0 hmono hβ jx jy l (cc a) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutYE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_mem _ ha]
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_mem ha]
  exact (saQJVCZ_cutY_decomp hβ (glLength a) (glTwist a) _ _ _).symm

/-- At `a = 0` the extended `x` gluing is the neck block `w_{jx,l}`. -/
theorem saQJVCZ_cutXE_zero :
    saQJVCZ_cutXE δ h0 hmono hβ jx jy l 0 = saQJVB_neckWSc δ h0 hmono (jx, l) := by
  have h0' : (0 : ℂ) ∉ omgA := fun h => h.1 rfl
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutXE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ h0']
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_not h0', map_zero, add_zero, add_zero]

/-- At `a = 0` the extended `y` gluing is the neck block `w_{jy,l}`. -/
theorem saQJVCZ_cutYE_zero :
    saQJVCZ_cutYE δ h0 hmono hβ jx jy l 0 = saQJVB_neckWSc δ h0 hmono (jy, l) := by
  have h0' : (0 : ℂ) ∉ omgA := fun h => h.1 rfl
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [saQJVCZ_cutYE, ScOperator.add_apply, ScOperator.add_apply, fam0K_of_not _ h0']
  simp only [ScOperator.comp_apply]
  rw [saQJVCZ_N_of_not h0', map_zero, add_zero, add_zero]

variable (δ h0 hmono hβ jx jy l)

/-- **The extended `x` gluing is in the class `IsScFam n`** on the disk, for every `n`. -/
theorem saQJVCZ_isScFam_cutXE (n : ℕ) :
    IsScFam n ℂ Bk Z3 (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVCZ_cutXE δ h0 hmono hβ jx jy l) :=
  ((isScFam_const n _ _).add ((saQJVCZ_isScFam_N n).sandwich _ _)).add
    (isScFam_fam0K (saQJVCZ_tX δ h0 hmono hβ jy l) n)

/-- **The extended `y` gluing is in the class `IsScFam n`** on the disk, for every `n`. -/
theorem saQJVCZ_isScFam_cutYE (n : ℕ) :
    IsScFam n ℂ Bk Z3 (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (saQJVCZ_cutYE δ h0 hmono hβ jx jy l) :=
  ((isScFam_const n _ _).add ((saQJVCZ_isScFam_N n).sandwich _ _)).add
    (isScFam_fam0K (saQJVCZ_tY δ h0 hmono hβ jx l) n)

/-- **`(a, v) ↦ (cut-off gluing)_a v` is sc-smooth on `{|a| < 1/2} ⊕ blocks`**, `x` half. -/
theorem saQJVCZ_cutXE_isScSmooth :
    IsScSmooth (famDom Bk (ballπ (ContinuousLinearMap.id ℝ ℂ)))
      (famMap (saQJVCZ_cutXE δ h0 hmono hβ jx jy l)) := fun n =>
  (saQJVCZ_isScFam_cutXE δ h0 hmono hβ jx jy l n).isSck (isOpen_ballπ _)

/-- The same on the `y` half. -/
theorem saQJVCZ_cutYE_isScSmooth :
    IsScSmooth (famDom Bk (ballπ (ContinuousLinearMap.id ℝ ℂ)))
      (famMap (saQJVCZ_cutYE δ h0 hmono hβ jx jy l)) := fun n =>
  (saQJVCZ_isScFam_cutYE δ h0 hmono hβ jx jy l n).isSck (isOpen_ballπ _)

end Ext

/-! ## 6. The chain rule over an open set of gluing parameters -/

section Chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (cutF : ℂ → Fin (Module.finrank ℝ E) → ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3))

/-- **`(a, v, v̂, g) ↦ DL_a(v) v̂ · g`** on level `0`, for a family of cut-offs in `a ∈ ℂ`. -/
def saQJVCZ_dLmap (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_dL J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2.1.1 x.2.1.2 x.2.2

/-- `(a, v, g) ↦ L_a(v) g` on level `0`. -/
def saQJVCZ_Lmap (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_L J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2.1 x.2.2

/-- `(a, v) ↦ P_a(v)` on level `0`. -/
def saQJVCZ_Pmap (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) : (Zs δ h0 hmono 2) 0 :=
  saQJV_P J q δ h0 hmono 0 k (fun l => cutF x.1 l 0) x.2

variable {B : Set ℂ} {cutF}

/-- `(a, v) ↦ T_a v` is sc-smooth on `B ⊕ blocks` when each coordinate of the cut-offs is. -/
theorem saQJVCZ_T_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth (famDom (blocks A δ h0 hmono) B)
      (famMap fun p => saQJVB_TSc δ h0 hmono (cutF p)) := by
  have hU := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hc : IsScSmooth (famDom (blocks A δ h0 hmono) B)
      (fun x => saQJVB_constSc δ h0 hmono (A := A) 0 x.2) :=
    IsScSmooth.comp hU (isScDomain_univ _)
      ((saQJVB_constSc δ h0 hmono).isScSmooth (isScDomain_univ _))
      ((ScBanach.prodSndOp _ _).isScSmooth hU) (mapsTo_univ _ _)
  have hr := saQJVB_isScSmooth_pi (F := fun _ : Fin (Module.finrank ℝ E) => Zs δ h0 hmono 3)
    hU h
  exact IsScSmooth.congr hU (fun _ _ => rfl) (hc.scPair hU hr)

/-- `(a, v) ↦ D_a v` is sc-smooth on `B ⊕ blocks` when each coordinate of the cut-offs is. -/
theorem saQJVCZ_D_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth (famDom (blocks A δ h0 hmono) B)
      (famMap fun p => saQJVB_DSc δ h0 hmono (cutF p)) := by
  have hU := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  let f : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) →
      ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 → (Zs δ h0 hmono 2) 0 :=
    Sum.elim (fun l x => dtZ δ h0 hmono 2 0 (famMap (fun p => cutF p l) x))
      (fun l x => dsZ δ h0 hmono 2 0 (famMap (fun p => cutF p l) x))
  have hf : ∀ i, IsScSmooth (famDom (blocks A δ h0 hmono) B) (f i) := by
    rintro (l | l)
    · exact IsScSmooth.comp hU (isScDomain_univ _)
        ((dtZ δ h0 hmono 2).isScSmooth (isScDomain_univ _)) (h l) (mapsTo_univ _ _)
    · exact IsScSmooth.comp hU (isScDomain_univ _)
        ((dsZ δ h0 hmono 2).isScSmooth (isScDomain_univ _)) (h l) (mapsTo_univ _ _)
  have hr := saQJVB_isScSmooth_pi
    (F := fun _ : Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2) hU hf
  refine IsScSmooth.congr hU (fun x _ => ?_) hr
  funext i
  rcases i with l | l <;> rfl

/-- `(a, v, g) ↦ L_a(v) g` is sc-smooth on `B ⊕ (blocks ⊕ (H^{2+m,δ_m})^{n ⊕ n})`. -/
theorem saQJVCZ_L_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVCZ_Lmap J q δ h0 hmono k cutF) := by
  have hT := saQJVCZ_T_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVB_DL δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVB_prL1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := (saQJVB_prL2 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (h1.scPair hU h2) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

/-- `(a, v) ↦ P_a(v) = L_a(v)(D_a v)` is sc-smooth on `B ⊕ blocks`. -/
theorem saQJVCZ_P_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth (famDom (blocks A δ h0 hmono) B) (saQJVCZ_Pmap J q δ h0 hmono k cutF) := by
  have hT := saQJVCZ_T_isScSmooth δ h0 hmono hB h
  have hD := saQJVCZ_D_isScSmooth δ h0 hmono hB h
  have hU := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono k)
    (hT.scPair hU hD) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

variable (cutF) in
lemma saQJVCZ_dLmap_eq (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0) :
    saQJVCZ_dLmap J q δ h0 hmono k cutF x =
      saQJV_dM J q δ h0 hmono 0 k (saQJVB_TSc δ h0 hmono (cutF x.1) 0 x.2.1.1)
        (saQJVB_TSc δ h0 hmono (cutF x.1) 0 x.2.1.2) x.2.2 := rfl

/-- **The chain rule**: `(a, v, v̂, g) ↦ DL_a(v) v̂ · g` is sc-smooth on
`B ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`. -/
theorem saQJVCZ_dL_isScSmooth (hB : IsOpen B)
    (h : ∀ l, IsScSmooth (famDom (blocks A δ h0 hmono) B) (famMap fun p => cutF p l)) :
    IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | x.1 ∈ B}
      (saQJVCZ_dLmap J q δ h0 hmono k cutF) := by
  have hT := saQJVCZ_T_isScSmooth δ h0 hmono hB h
  have hT' := isScDomain_famDom (X := blocks A δ h0 hmono) hB
  have hU : IsScDomain (saQJVB_DD δ h0 hmono (A := A) ℂ) {x | x.1 ∈ B} :=
    isScDomain_famDom hB
  have h1 := IsScSmooth.comp hU hT' hT ((saQJVB_pr1 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h2 := IsScSmooth.comp hU hT' hT ((saQJVB_pr2 δ h0 hmono).isScSmooth hU)
    fun x hx => hx
  have h3 := (saQJVB_pr3 δ h0 hmono (A := A) (W := ℂ)).isScSmooth hU
  have h := IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_dM_isScSmooth J q δ h0 hmono k)
    ((h1.scPair hU h2).scPair hU h3) (mapsTo_univ _ _)
  exact IsScSmooth.congr hU (fun _ _ => rfl) h

variable (cutF)

/-- On level `m`, the map `(a, v, v̂, g) ↦ DL_a(v) v̂ · g` is `saQJV_dL … m`. -/
theorem saQJVCZ_levelMap_dL (m : ℕ) (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVCZ_dLmap J q δ h0 hmono k cutF) m x =
      saQJV_dL J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2.1.1 x.2.1.2 x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DD_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_dM J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1.1) (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1.2)
      x.2.2) = saQJV_dM J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.1))
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1.2))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_dM_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

/-- On level `m`, the map `(a, v, g) ↦ L_a(v) g` is `saQJV_L … m`. -/
theorem saQJVCZ_levelMap_L (m : ℕ) (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m) :
    levelMap (saQJVCZ_Lmap J q δ h0 hmono k cutF) m x =
      saQJV_L J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2.1 x.2.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  rw [saQJVB_DL_toBase]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2.1) x.2.2) = saQJV_M J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2.1))
      ((saQJVB_GS δ h0 hmono E).toBase m x.2.2)
  rw [saQJVB_M_toBase, ScOperator.toBase_comm]

/-- On level `m`, the map `(a, v) ↦ P_a(v)` is `saQJV_P … m`. -/
theorem saQJVCZ_levelMap_P (m : ℕ) (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) :
    levelMap (saQJVCZ_Pmap J q δ h0 hmono k cutF) m x =
      saQJV_P J q δ h0 hmono m k (fun l => cutF x.1 l m) x.2 := by
  refine levelMap_eq_of_toBase_eq ?_
  have e : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)).toBase m x =
      ((x.1, (blocks A δ h0 hmono).toBase m x.2) :
        ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0) := by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  rw [e]
  change (Zs δ h0 hmono 2).toBase m (saQJV_M J q δ h0 hmono m k
      (saQJVB_TSc δ h0 hmono (cutF x.1) m x.2) (saQJVB_DSc δ h0 hmono (cutF x.1) m x.2)) =
    saQJV_M J q δ h0 hmono 0 k
      (saQJVB_TSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
      (saQJVB_DSc δ h0 hmono (cutF x.1) 0 ((blocks A δ h0 hmono).toBase m x.2))
  rw [saQJVB_M_toBase, ScOperator.toBase_comm, ScOperator.toBase_comm]

end Chain

/-! ## 7. Prop 4.12 (2) on the disk `{|a| < 1/2}` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- The extended `x` cut-off gluings of the neck blocks, with the standard cut-off. -/
abbrev saQJVCZ_cutXF (a : ℂ) (l : Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3) :=
  saQJVCZ_cutXE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a

/-- The extended `y` cut-off gluings of the neck blocks, with the standard cut-off. -/
abbrev saQJVCZ_cutYF (a : ℂ) (l : Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Zs δ h0 hmono 3) :=
  saQJVCZ_cutYE δ h0 hmono isCutoff_stdCutoff (glNodeX A) (glNodeY A) l a

/-- **Prop 4.12 (2) for `P` on the disk, both halves**: for every section atlas, the map
`(a, u, û, η) ↦ DL_a(u) û · η` is sc-smooth on
`{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ (H^{2+m,δ_m})^{n ⊕ n})`, `a ∈ ℂ`; for `0 < |a| < 1/2` it
is the map of `saQJVA_prop412_two_joint`, at `a = 0` it is `saQJV_dL` with the neck blocks
`w_{jx,l}` (`x` half) or `w_{jy,l}` (`y` half) in place of the cut-off gluings, and on level `m`
it is `saQJV_dL … m` with the extended cut-off gluings. -/
theorem saQJVCZ_prop412_two_disk :
    (IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) ∧
      (∀ x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) x =
          (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      (∀ x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0, x.1 = 0 →
        saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) x =
          saQJV_dL J q δ h0 hmono 0 k (fun l => neckWL δ h0 hmono 0 (glNodeX A, l))
            x.2.1.1 x.2.1.2 x.2.2) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x =
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2) ∧
    (IsScSmooth {x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) ∧
      (∀ x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) x =
          (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      (∀ x : (saQJVB_DD δ h0 hmono (A := A) ℂ) 0, x.1 = 0 →
        saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) x =
          saQJV_dL J q δ h0 hmono 0 k (fun l => neckWL δ h0 hmono 0 (glNodeY A, l))
            x.2.1.1 x.2.1.2 x.2.2) ∧
      ∀ m (x : (saQJVB_DD δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x =
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  refine ⟨⟨saQJVCZ_dL_isScSmooth J q δ h0 hmono k hB fun l =>
      saQJVCZ_cutXE_isScSmooth δ h0 hmono _ _ _ l, fun x h1 h2 => ?_, fun x h1 => ?_,
      saQJVCZ_levelMap_dL J q δ h0 hmono k _⟩,
    ⟨saQJVCZ_dL_isScSmooth J q δ h0 hmono k hB fun l =>
      saQJVCZ_cutYE_isScSmooth δ h0 hmono _ _ _ l, fun x h1 h2 => ?_, fun x h1 => ?_,
      saQJVCZ_levelMap_dL J q δ h0 hmono k _⟩⟩
  · have ha : x.1 ∈ omgA := ⟨h1, h2⟩
    simp only [saQJVCZ_dLmap, saQJVB_dLmap, Function.comp, saQJVB_par, saQJVCZ_cutXF,
      saQJVCZ_cutXE_of_mem ha]
    rfl
  · simp only [saQJVCZ_dLmap, saQJVCZ_cutXF, h1, saQJVCZ_cutXE_zero]
    rfl
  · have ha : x.1 ∈ omgA := ⟨h1, h2⟩
    simp only [saQJVCZ_dLmap, saQJVB_dLmap, Function.comp, saQJVB_par, saQJVCZ_cutYF,
      saQJVCZ_cutYE_of_mem ha]
    rfl
  · simp only [saQJVCZ_dLmap, saQJVCZ_cutYF, h1, saQJVCZ_cutYE_zero]
    rfl

/-- **`L_a` and `P_a` on the disk, both halves**: `(a, u, η) ↦ L_a(u) η` and
`(a, u) ↦ P_a(u)` are sc-smooth on `{|a| < 1/2} ⊕ …`; for `0 < |a| < 1/2` they are the maps of
`saQJVB_prop412_LP_joint`, and on level `m` they are `saQJV_L … m`, `saQJV_P … m` with the
extended cut-off gluings (the neck blocks at `a = 0`, `saQJVCZ_cutXE_zero`,
`saQJVCZ_cutYE_zero`). -/
theorem saQJVCZ_prop412_LP_disk :
    (IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) ∧
      (∀ x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) x =
          (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x =
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2) ∧
    (IsScSmooth {x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) ∧
      (∀ x : (saQJVB_DL δ h0 hmono (A := A) ℂ) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) x =
          (saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      ∀ m (x : (saQJVB_DL δ h0 hmono (A := A) ℂ) m),
        levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x =
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) ∧
      (∀ x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) x =
          (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m),
        levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m x =
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) ∧
      (∀ x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) x =
          (saQJVB_Pmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) x) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m),
        levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m x =
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2) := by
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  have hcX := fun l => saQJVCZ_cutXE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A)
    (glNodeY A) l
  have hcY := fun l => saQJVCZ_cutYE_isScSmooth δ h0 hmono isCutoff_stdCutoff (glNodeX A)
    (glNodeY A) l
  refine ⟨⟨saQJVCZ_L_isScSmooth J q δ h0 hmono k hB hcX, fun x h1 h2 => ?_,
      saQJVCZ_levelMap_L J q δ h0 hmono k _⟩,
    ⟨saQJVCZ_L_isScSmooth J q δ h0 hmono k hB hcY, fun x h1 h2 => ?_,
      saQJVCZ_levelMap_L J q δ h0 hmono k _⟩,
    ⟨saQJVCZ_P_isScSmooth J q δ h0 hmono k hB hcX, fun x h1 h2 => ?_,
      saQJVCZ_levelMap_P J q δ h0 hmono k _⟩,
    ⟨saQJVCZ_P_isScSmooth J q δ h0 hmono k hB hcY, fun x h1 h2 => ?_,
      saQJVCZ_levelMap_P J q δ h0 hmono k _⟩⟩
  · simp only [saQJVCZ_Lmap, saQJVB_Lmap, Function.comp, saQJVB_par, saQJVCZ_cutXF,
      saQJVCZ_cutXE_of_mem (show x.1 ∈ omgA from ⟨h1, h2⟩)]
    rfl
  · simp only [saQJVCZ_Lmap, saQJVB_Lmap, Function.comp, saQJVB_par, saQJVCZ_cutYF,
      saQJVCZ_cutYE_of_mem (show x.1 ∈ omgA from ⟨h1, h2⟩)]
    rfl
  · simp only [saQJVCZ_Pmap, saQJVB_Pmap, Function.comp, saQJVB_par, saQJVCZ_cutXF,
      saQJVCZ_cutXE_of_mem (show x.1 ∈ omgA from ⟨h1, h2⟩)]
    rfl
  · simp only [saQJVCZ_Pmap, saQJVB_Pmap, Function.comp, saQJVB_par, saQJVCZ_cutYF,
      saQJVCZ_cutYE_of_mem (show x.1 ∈ omgA from ⟨h1, h2⟩)]
    rfl

end Main

end GWMemoir
