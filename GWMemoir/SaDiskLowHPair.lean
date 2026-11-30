import GWMemoir.SaDiskLowInv

/-!
# The equal shrinking by `H > 0` under the weighted reading

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the total glued map
`Φ_a = (⊕_a, ⊖_a)` and the splicing `π_a`, pp. 46–51), Lemmas 3.14 and 3.17 (pp. 69–74).

The disks `D'''` shrink the disks of `D` by `H > 0` at both nodal points, with the node pairs read
from the section through the weight `μ_H` (`GWMemoir.sdlSH` with `h_x = h_y = H`).  For `H ≥ 1`
this is the plain equal shrinking of `GWMemoir.SaSecLem317`; here `H` may be below 1.

* `sdlw_Sh_comp`: for `h_x, h_y > 0`, `sdgSh_{h_y, h_x} ∘ sdlSH_{h_x, h_y} = sdlSH_{H, H}`,
  `H = h_x + h_y`: the second shrinking of `D''` is `D'''`, for every `H > 0`.  The reason is
  `μ_{h_x} = μ_H = 1/β` on `s ≥ H` (`sdlw_mu_eq`).
* **`sdlw_anti`**: the de-weighting does not change the anti-gluing part over a long neck,
  `⊖_R(sdlM_{H,H} ξ) = ⊖_R ξ` for `R ≥ 2H + 4`, since `μ_H = 1` on `s ≥ H + 1` and `⊖_R`
  reads the pair only on `|s| ≥ R/2 - 1`.
* **`sdlw_K_iff`** (the cores correspond): for `0 < |a| < ρ_H` with `R(α_H(a)) ≥ 4`,
  `π_a` is the identity on the node pairs of `v` exactly when `π_{α_H(a)}` is the identity on
  their readings `sdlSH_{H,H}` in `D'''`.
* `sdlw_glue_shift`: `⊕_{α_H(a)}(sdlSH_{H,H} ξ) = θ_H(⊕_a(sdlM_{H,H} ξ))`.
* `sdlw_glue_MM`: far from the ends the two de-weightings have the same glued part,
  `θ_H(⊕_R(sdlM_{h_x,h_y} ξ)) = θ_H(⊕_R(sdlM_{H,H} ξ))` for `R' + 2H ≤ R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The weights at `H` -/

section Help

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

lemma sdlH_pos {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) : 0 < hx + hy := by linarith

/-- `μ_h = μ_H = 1/β` on `s ≥ H ≥ h`. -/
lemma sdlw_mu_eq {h H s : ℝ} (hhH : h ≤ H) (hs : H ≤ s) : sdlMu h s = sdlMu H s := by
  simp only [sdlMu, sdlG, Real.smoothTransition.zero_of_nonpos (by linarith : h - s ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : H - s ≤ 0)]

/-- `f u - g u` vanishes where `f = g`. -/
lemma sdlw_van_mul_mul {f g : ℝ → ℝ} (hf : Mult (3 + 0) f) (hg : Mult (3 + 0) g) {I : Set ℝ}
    (hI : ∀ s ∈ I, f s = g s) (u : H0) :
    Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (mulHL f hf u - mulHL g hg u)) := by
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (mulHL f hf u))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (mulHL g hg u)), val_mulHL f hf u,
    val_mulHL g hg u] with x x1 x2 x3 hx
  erw [map_sub, x1, Pi.sub_apply, x2, x3, hI _ hx, sub_self]

/-- `μ_{h_x} u` and `μ_H u` have the same shift by `H ≥ h_x` on `s > 0`. -/
lemma sdlw_van_shP {h H : ℝ} (hh : 0 < h) (hH : 0 < H) (hhH : h ≤ H) (u : H0) :
    Van (Ioi 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH (-H) 0 (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u) -
        shH (-H) 0 (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u))) := by
  erw [(map_sub (shH (-H) 0 : H0 →L[ℝ] H0) (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u)
    (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u)).symm]
  exact van_shH (sdlw_van_mul_mul (δ := δ) (h0 := h0) (hmono := hmono) _ _ (I := Ioi H)
    (fun s hs => sdlw_mu_eq hhH (le_of_lt hs)) u) (-H) 0 fun s hs => by
      simp only [mem_Ioi] at hs ⊢; linarith

/-- `μ_{h_y}(-·) u` and `μ_H(-·) u` have the same shift by `H ≥ h_y` on `s < 0`. -/
lemma sdlw_van_shN {h H : ℝ} (hh : 0 < h) (hH : 0 < H) (hhH : h ≤ H) (u : H0) :
    Van (Iio 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH H 0 (mulHL (fun s => sdlMu h (-s)) (mult_sdlMuN hh (3 + 0)) u) -
        shH H 0 (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) u))) := by
  erw [(map_sub (shH H 0 : H0 →L[ℝ] H0) (mulHL (fun s => sdlMu h (-s)) (mult_sdlMuN hh (3 + 0)) u)
    (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) u)).symm]
  exact van_shH (sdlw_van_mul_mul (δ := δ) (h0 := h0) (hmono := hmono) _ _ (I := Iio (-H))
    (fun s hs => sdlw_mu_eq (s := -s) hhH (by simp only [mem_Iio] at hs; linarith)) u) H 0
    fun s hs => by simp only [mem_Iio] at hs ⊢; linarith

/-- `sdlM` on a pair with representatives `u`, `v`. -/
lemma sdlw_M_rep {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (x : (scPair δ h0 hmono) 0) (u v : H0)
    (hu : qP δ h0 hmono 0 u = x.2.1) (hv : qN δ h0 hmono 0 v = x.2.2) :
    sdlM δ h0 hmono hx0 hy0 0 x =
      (x.1, qP δ h0 hmono 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u),
        qN δ h0 hmono 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) v)) := by
  obtain ⟨c, p, q⟩ := x
  change qP δ h0 hmono 0 u = p at hu
  change qN δ h0 hmono 0 v = q at hv
  subst hu hv
  rfl

/-- **The reading of the shrunk disks, shifted once more, is the weighted equal shift by `H`**:
`sdgSh_{h_y, h_x} ∘ sdlSH_{h_x, h_y} = sdlSH_{H, H}`, `H = h_x + h_y > 0`. -/
lemma sdlw_Sh_comp {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (x : (scPair δ h0 hmono) 0) :
    sdgSh δ h0 hmono hy0.le hx0.le 0 (sdlSH δ h0 hmono hx0 hy0 0 x) =
      sdlSH δ h0 hmono (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0) 0 x := by
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = x.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨v, hv⟩ : ∃ u, qN δ h0 hmono 0 u = x.2.2 := Submodule.mkQ_surjective _ _
  rw [sdlSH_apply, sdlSH_apply, sdgSh_comp hx0.le hy0.le (sdlH_pos hx0 hy0).le rfl,
    sdgSh_apply, sdgSh_apply, sdlw_M_rep hx0 hy0 x u v hu hv,
    sdlw_M_rep (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0) x u v hu hv]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (Submodule.Quotient.eq _).2 (memL.2 (sdlw_van_shP (δ := δ) (h0 := h0)
      (hmono := hmono) hx0 (sdlH_pos hx0 hy0) (by linarith) u))
  · exact (Submodule.Quotient.eq _).2 (memL.2 (sdlw_van_shN (δ := δ) (h0 := h0)
      (hmono := hmono) hy0 (sdlH_pos hx0 hy0) (by linarith) v))

/-- `μ_H = 1` on `s > H + 1`. -/
lemma sdlw_mu_one {H s : ℝ} (hH : 0 < H) (hs : H + 1 < s) : sdlMu H s = 1 :=
  sdlMu_one (by linarith) (by linarith)

/-- **The de-weighting does not change the anti-gluing part over a long neck**:
`⊖_R(sdlM_{H,H} ξ) = ⊖_R ξ` for `R ≥ 2H + 4`. -/
theorem sdlw_anti {β : ℝ → ℝ} (hβ : IsCutoff β) {H R : ℝ} (hH : 0 < H) (hR2 : 2 ≤ R)
    (hR : 2 * H + 4 ≤ R) (ϑ : ℝ) (x : (scPair δ h0 hmono) 0) :
    (Phi δ h0 hmono hβ hR2 ϑ 0 (sdlM δ h0 hmono hH hH 0 x)).2 =
      (Phi δ h0 hmono hβ hR2 ϑ 0 x).2 := by
  obtain ⟨c, p, q⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u, qP δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ u, qN δ h0 hmono 0 u = q := Submodule.mkQ_surjective _ q
  have hP : Van (Ioi (H + 1)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u - u)) :=
    sdl_van_mulf_sub (δ := δ) (h0 := h0) (hmono := hmono) (mult_sdlMu hH (3 + 0))
      (fun s hs => sdlw_mu_one hH hs) u
  have hN : Van (Iio (-(H + 1))) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) w - w)) :=
    sdl_van_mulf_sub (δ := δ) (h0 := h0) (hmono := hmono) (mult_sdlMuN hH (3 + 0))
      (fun s hs => sdlw_mu_one hH (by simp only [mem_Iio] at hs; linarith)) w
  rw [sdlM_apply, phi_apply, phi_apply]
  refine Prod.ext ?_ ?_
  · change TP δ h0 hmono hR2 0 (qP δ h0 hmono 0 (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u)) +
        TN δ h0 hmono hR2 0 (qN δ h0 hmono 0
          (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) w)) =
      TP δ h0 hmono hR2 0 (qP δ h0 hmono 0 u) + TN δ h0 hmono hR2 0 (qN δ h0 hmono 0 w)
    congr 1
    · change (1 / 2 : ℝ) • trH (hm3 0) (R / 2) (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u) =
        (1 / 2 : ℝ) • trH (hm3 0) (R / 2) u
      have h1 := trH_eq_zero_of_vanish (hm3 0) (R / 2) (mult_reinsCut (H + 1) (3 + 0))
        (I := Ioi (H + 1)) (fun s hs => reinsCut_zero (not_lt.1 hs))
        (reinsCut_one (by linarith)) hP
      rw [map_sub, sub_eq_zero] at h1
      rw [h1]
    · change (1 / 2 : ℝ) • trH (hm3 0) (-(R / 2))
          (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) w) =
        (1 / 2 : ℝ) • trH (hm3 0) (-(R / 2)) w
      have h1 := trH_eq_zero_of_vanish (hm3 0) (-(R / 2)) (mult_reinsCutNeg (H + 1) (3 + 0))
        (I := Iio (-(H + 1)))
        (fun s hs => reinsCut_zero (by simp only [mem_Iio, not_lt] at hs; linarith))
        (reinsCut_one (by linarith)) hN
      rw [map_sub, sub_eq_zero] at h1
      rw [h1]
  · change BP δ h0 hmono hβ hR2 0 (qP δ h0 hmono 0
          (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u)) +
        BN δ h0 hmono hβ hR2 ϑ 0 (qN δ h0 hmono 0
          (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) w)) =
      BP δ h0 hmono hβ hR2 0 (qP δ h0 hmono 0 u) + BN δ h0 hmono hβ hR2 ϑ 0 (qN δ h0 hmono 0 w)
    congr 1
    · change mulHL _ (m5 hβ R (3 + 0)) (mulHL (sdlMu H) (mult_sdlMu hH (3 + 0)) u) =
        mulHL _ (m5 hβ R (3 + 0)) u
      refine sub_eq_zero.1 ?_
      erw [(map_sub (mulHL _ (m5 hβ R (3 + 0)) : H0 →L[ℝ] H0) _ u).symm]
      exact eq_zero_of_van_univ (van_mulHL hP _ fun s _ hs => by
        simp only [mem_Ioi, not_lt] at hs
        rw [βa_one hβ (by linarith), sub_self])
    · change mulHL _ (m1 hβ R (3 + 0))
          (shH R ϑ (mulHL (fun s => sdlMu H (-s)) (mult_sdlMuN hH (3 + 0)) w)) =
        mulHL _ (m1 hβ R (3 + 0)) (shH R ϑ w)
      refine sub_eq_zero.1 ?_
      erw [(map_sub (mulHL _ (m1 hβ R (3 + 0)) : H0 →L[ℝ] H0) _ (shH R ϑ w)).symm,
        (map_sub (shH R ϑ : H0 →L[ℝ] H0) _ w).symm]
      exact eq_zero_of_van_univ (van_mulHL (I := Iio (R - (H + 1)))
        (van_shH hN R ϑ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith) _
        fun s _ hs => by
          simp only [mem_Iio, not_lt] at hs
          exact βa_zero hβ (by linarith))

/-- **Far from the ends the two de-weightings have the same glued part**: for `h_x, h_y ≤ H`
and `R' + 2H ≤ R`, `θ_H(⊕_R(sdlM_{h_x,h_y} ξ)) = θ_H(⊕_R(sdlM_{H,H} ξ))`. -/
lemma sdlw_glue_MM {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy R R' : ℝ} (hx0 : 0 < hx)
    (hy0 : 0 < hy) (hR2 : 2 ≤ R) (ϑ : ℝ) (hR : R' + (hx + hy) ≤ R)
    (hR' : R' + 2 * (hx + hy) ≤ R) (ξ : (scPair δ h0 hmono) 0) :
    saShZ δ h0 hmono (sdlH_pos hx0 hy0).le 0 hR
        (Phi δ h0 hmono hβ hR2 ϑ 0 (sdlM δ h0 hmono hx0 hy0 0 ξ)).1 =
      saShZ δ h0 hmono (sdlH_pos hx0 hy0).le 0 hR (Phi δ h0 hmono hβ hR2 ϑ 0
        (sdlM δ h0 hmono (sdlH_pos hx0 hy0) (sdlH_pos hx0 hy0) 0 ξ)).1 := by
  obtain ⟨c, p, q⟩ := ξ
  obtain ⟨u, rfl⟩ : ∃ u, qP δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ u, qN δ h0 hmono 0 u = q := Submodule.mkQ_surjective _ q
  have hH := sdlH_pos hx0 hy0
  rw [sdlM_apply, sdlM_apply, tr257_phi_fst, tr257_phi_fst]
  refine sdl_saShZ_eq hH.le hR _ _ ?_
  have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ c
      (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
      (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w),
    tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ c
      (mulHL (sdlMu (hx + hy)) (mult_sdlMu hH (3 + 0)) u)
      (mulHL (fun s => sdlMu (hx + hy) (-s)) (mult_sdlMuN hH (3 + 0)) w),
    val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u,
    val_mulHL (sdlMu (hx + hy)) (mult_sdlMu hH (3 + 0)) u,
    hq.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w),
    hq.ae_eq_comp (val_mulHL (fun s => sdlMu (hx + hy) (-s)) (mult_sdlMuN hH (3 + 0)) w)]
    with x x1 x2 x3 x4 x5 x6 hx'
  simp only [mem_Ioo] at hx'
  simp only [Function.comp] at x5 x6
  rw [x1, x2, x3, x4, x5, x6]
  have hf : (Neck.shT R ϑ x).1 = x.1 - R := rfl
  rw [hf, sdlw_mu_eq (h := hx) (H := hx + hy) (s := x.1) (by linarith) (by linarith),
    sdlw_mu_eq (h := hy) (H := hx + hy) (s := -(x.1 - R)) (by linarith) (by linarith)]

end Help

/-! ## 2. The cores of `D` and `D'''` -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {H : ℝ} (hH : 0 < H) {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ H)

include hβ hH ha0 hρ in
/-- **The cores of `D` and of `D'''` correspond** (the weighted equal shrinking by `H > 0`):
for `R(α_H(a)) ≥ 4`, `π_a` is the identity on the node pairs of `v` exactly when `π_{α_H(a)}`
is the identity on their readings `sdlSH_{H,H}` in `D'''`. -/
theorem sdlw_K_iff (hL : 4 ≤ glLength (h257_α H a)) (v : (blocks A δ h0 hmono) 0) :
    SaK A δ h0 hmono hβ a v ↔ ∀ k, piSc δ h0 hmono hβ (h257_α H a,
      sdlSH δ h0 hmono hH hH 0 (saPair δ h0 hmono k v)) =
        sdlSH δ h0 hmono hH hH 0 (saPair δ h0 hmono k v) := by
  have hm := sa_mem_a hH.le ha0 hρ
  have hm' := sa_mem_α hH.le ha0 hρ
  have hlen := lem314_len hH.le ha0 hρ
  refine forall_congr' fun k => ?_
  rw [piSc_of_mem hβ hm, piSc_of_mem hβ hm', sa_twist hH.le ha0 hρ, sdlSH_apply,
    sdgSh_eq_saSh hH.le, piLvl_saSh_iff hβ hlen _ _ (glTwist a) _, piLvl_eq_self_iff,
    piLvl_eq_self_iff, sdlw_anti hβ hH _ (by linarith) _]

include hβ hH ha0 hρ in
/-- **`glued''' = glued ∘ θ_H`** for the weighted reading: the glued part over `α_H(a)` of
`sdlSH_{H,H} ξ` is the glued part over `a` of `sdlM_{H,H} ξ`, read through `s ↦ s + H`. -/
theorem sdlw_glue_shift (x : (scPair δ h0 hmono) 0) :
    (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hH.le ha0 hρ).1 (sa_mem_α hH.le ha0 hρ).2)
        (glTwist (h257_α H a)) 0 (sdlSH δ h0 hmono hH hH 0 x)).1 =
      saShZ δ h0 hmono hH.le 0 (by rw [lem314_len hH.le ha0 hρ]; linarith)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sa_mem_a hH.le ha0 hρ).2) (glTwist a) 0
          (sdlM δ h0 hmono hH hH 0 x)).1 := by
  rw [sa_twist hH.le ha0 hρ, sdlSH_apply, sdgSh_eq_saSh hH.le]
  exact saSh_phi_fst hβ (lem314_len hH.le ha0 hρ) _ _ (glTwist a) _ _

end Core

end GWMemoir
