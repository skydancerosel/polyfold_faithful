import GWMemoir.SaDiskGenInv
import GWMemoir.SaDiskLowSec

/-!
# The inverse transition for disks shrunk by less than 1 at a nodal point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–74) and Theorem 2.57 (p. 58), at the constant map `u ≡ q` from two spheres joined at a
node, on `H^{3,δ₀}_c` (`secScN`).

The disks `D''` shrink the disks of `D` by `h_x > 0` at `x` and by `h_y > 0` at `y`, with the
node pairs read from the section (`GWMemoir.sdlSH`, `GWMemoir.SaDiskLowSec`).  Shrinking `D''`
once more, by `h_y` at `x` and by `h_x` at `y`, gives the disks `D'''` which shrink those of `D`
by `H = h_x + h_y` at both nodal points.  The node pairs of `D''` are already the section minus
its constant on `s'' > 0`, so the second shrinking reads them by the plain shift; for `H ≥ 1`
the composite is the plain equal shift by `H` (`sdlSh_comp`), and the change `D → D'''` is the
equal shrinking of `GWMemoir.SaSecLem317`, for which `η' = η`.  The inverse of the transition
`D → D''` is the transition `D'' → D'''` of Theorem 2.57, read as a point of the core of `D`:

  `ζ(a'', v') = v' + ∑_k L_k (U_H (Φ₂(a''', sdlSH (P_k v')) - sh_H (P_k v')))`   (`sdlTr2`),

with `a''' = α_h(a'')`, `Φ₂` the map of Theorem 2.57 for the shifts `(h_y, h_x)`, `sh_H` the
shift by `H` at both ends and `U_H` the reading back by `H`.

Throughout, `h_x, h_y > 0` and `H = h_x + h_y ≥ 1`.

* `sdl_tr2_pair`: `sh_H (P_k ζ) = Φ₂(a''', sdlSH (P_k v'))`;
* `sdl_tr2_core`: `ζ(a'', v')` lies in the core of `D` over `A_h(a'')`;
* `sdl_tr_zero`, `sdl_tr2_zero`: over `a = 0` both transitions are the identity;
* `sdl_isScSmooth_tr2`: `(a'', v') ↦ (A_h(a''), ζ(a'', v'))` is sc-smooth;
* **`sdl_tr2_tr`**: `ζ(α_h(a), η'(a, v)) = v` on the core of `D`;
* `sdl_tr2_glue`: the glued part of `sdlSH (P_k v')` over `a''` is the glued part of
  `P̃_k ζ(a'', v')` over `A_h(a'')` read through `s ↦ s + h_x`;
* **`sdl_tr_tr2`**: `η'(A_h(a''), ζ(a'', v')) = v'` on the core of `D''`.

The weights enter in three places: the composite of the readings (`sdlSh_comp`), the glued part
of the de-weighted pair far from the ends (`sdl_glue_MM`), and the agreement of the sections
near the ends, where `μ_h (u - u') = c' - c` holds on `h ≤ s ≤ σ` (`sdl_van_sec2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. The weights under the second shrinking -/

section Help

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

lemma sdlH_nonneg {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) : 0 ≤ hx + hy := by linarith

/-- `f u - u` vanishes where `f = 1`. -/
lemma sdl_van_mulf_sub {f : ℝ → ℝ} (hf : Mult (3 + 0) f) {I : Set ℝ} (hI : ∀ s ∈ I, f s = 1)
    (u : H0) : Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (mulHL f hf u - u)) := by
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (mulHL f hf u))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u), val_mulHL f hf u] with x x1 x2 hx
  erw [map_sub, x1, Pi.sub_apply, x2, hI _ hx, one_mul, sub_self]

/-- `μ_h u` and `u` have the same shift by `H ≥ max(1, h)` on `s > 0`. -/
lemma sdl_van_shP_mu {h H : ℝ} (hh : 0 < h) (hH : 1 ≤ H) (hhH : h ≤ H) (u : H0) :
    Van (Ioi 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH (-H) 0 (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u) - shH (-H) 0 u)) := by
  erw [(map_sub (shH (-H) 0 : H0 →L[ℝ] H0) (mulHL (sdlMu h) (mult_sdlMu hh (3 + 0)) u) u).symm]
  exact van_shH (sdl_van_mulf_sub (δ := δ) (h0 := h0) (hmono := hmono) (mult_sdlMu hh (3 + 0))
    (I := Ioi H) (fun s hs =>
    sdlMu_one (by simp only [mem_Ioi] at hs; linarith) (by simp only [mem_Ioi] at hs; linarith))
    u) (-H) 0 fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith

/-- `μ_h(-·) u` and `u` have the same shift by `H ≥ max(1, h)` on `s < 0`. -/
lemma sdl_van_shN_mu {h H : ℝ} (hh : 0 < h) (hH : 1 ≤ H) (hhH : h ≤ H) (u : H0) :
    Van (Iio 0) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (shH H 0 (mulHL (fun s => sdlMu h (-s)) (mult_sdlMuN hh (3 + 0)) u) - shH H 0 u)) := by
  erw [(map_sub (shH H 0 : H0 →L[ℝ] H0)
    (mulHL (fun s => sdlMu h (-s)) (mult_sdlMuN hh (3 + 0)) u) u).symm]
  exact van_shH (sdl_van_mulf_sub (δ := δ) (h0 := h0) (hmono := hmono) (mult_sdlMuN hh (3 + 0))
    (I := Iio (-H)) (fun s hs =>
    sdlMu_one (by simp only [mem_Iio] at hs; linarith) (by simp only [mem_Iio] at hs; linarith))
    u) H 0 fun s hs => by simp only [mem_Iio] at hs ⊢; linarith

/-- Changing the subtracted map where two maps agree keeps a condition. -/
lemma sdl_cond_congr {I : Set ℝ} {e : ℝ} {w a b : H0}
    (hP : ∀ᵐ x ∂cyl, x.1 ∈ I → valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (w - a) x = -e)
    (hab : Van I (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (a - b))) :
    ∀ᵐ x ∂cyl, x.1 ∈ I → valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (w - b) x = -e := by
  have e1 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) w a
  have e2 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) w b
  have e3 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) a b
  filter_upwards [hP, hab, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) w)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) a),
    Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) w)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) b),
    Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) a)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) b)] with x x1 x2 x3 x4 x5 hx
  have k1 := x1 hx
  have k2 := x2 hx
  erw [e1, x3, Pi.sub_apply] at k1
  erw [e3, x5, Pi.sub_apply] at k2
  erw [e2, x4, Pi.sub_apply]
  linarith

/-- **The reading of the shrunk disks, shifted once more, is the equal shift by `H ≥ 1`**:
`sdgSh_{h_y, h_x} ∘ sdlSH_{h_x, h_y} = sdgSh_{H, H}`, `H = h_x + h_y`. -/
lemma sdlSh_comp {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (hH1 : 1 ≤ hx + hy)
    (hH : 0 ≤ hx + hy) (x : (scPair δ h0 hmono) 0) :
    sdgSh δ h0 hmono hy0.le hx0.le 0 (sdlSH δ h0 hmono hx0 hy0 0 x) =
      sdgSh δ h0 hmono hH hH 0 x := by
  rw [sdlSH_apply, sdgSh_comp hx0.le hy0.le hH rfl]
  obtain ⟨c, p, q⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u, qP δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨v, rfl⟩ : ∃ u, qN δ h0 hmono 0 u = q := Submodule.mkQ_surjective _ q
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (LP δ h0 hmono 0).mkQ (shH (-(hx + hy)) (-0)
        (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)) =
      (LP δ h0 hmono 0).mkQ (shH (-(hx + hy)) (-0) u)
    rw [neg_zero]
    exact (Submodule.Quotient.eq _).2 (memL.2 (sdl_van_shP_mu (δ := δ) (h0 := h0)
      (hmono := hmono) hx0 hH1 (by linarith) u))
  · change (LN δ h0 hmono 0).mkQ (shH (hx + hy) (-0)
        (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) v)) =
      (LN δ h0 hmono 0).mkQ (shH (hx + hy) (-0) v)
    rw [neg_zero]
    exact (Submodule.Quotient.eq _).2 (memL.2 (sdl_van_shN_mu (δ := δ) (h0 := h0)
      (hmono := hmono) hy0 hH1 (by linarith) v))

/-- Agreement of representatives on `(H, H + R')` gives equality after the shift by `H`. -/
lemma sdl_saShZ_eq {R R' H : ℝ} (hH : 0 ≤ H) (hR : R' + H ≤ R) (X Y : H0)
    (h : ∀ᵐ x ∂cyl, x.1 ∈ Ioo H (H + R') → (vl X) x = (vl Y) x) :
    saShZ δ h0 hmono hH 0 hR (qZ δ h0 hmono (R := R) 0 X) =
      saShZ δ h0 hmono hH 0 hR (qZ δ h0 hmono (R := R) 0 Y) := by
  change (LZ δ h0 hmono R' 0).mkQ (shH (-H) 0 X) = (LZ δ h0 hmono R' 0).mkQ (shH (-H) 0 Y)
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  erw [(map_sub (shH (-H) 0 : H0 →L[ℝ] H0) X Y).symm]
  refine van_shH (I := Ioo H (H + R')) ?_ (-H) 0 fun s hs => by
    simp only [mem_Ioo] at hs ⊢; constructor <;> linarith [hs.1, hs.2]
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) X Y
  filter_upwards [h, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) X)
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) Y)] with x x1 x2 hx
  erw [e0, x2, Pi.sub_apply, x1 hx, sub_self]

/-- **Far from the ends the de-weighted pair has the same glued part**: for `H ≥ max(1, h_x,
h_y)` and `R' + 2H ≤ R`, `θ_H(⊕_R(P̃ ξ)) = θ_H(⊕_R(ξ))`. -/
lemma sdl_glue_MM {β : ℝ → ℝ} (hβ : IsCutoff β) {hx hy H R R' : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)
    (hH : 0 ≤ H) (hH1 : 1 ≤ H) (hxH : hx ≤ H) (hyH : hy ≤ H) (hR2 : 2 ≤ R) (ϑ : ℝ)
    (hR : R' + H ≤ R) (hR' : R' + 2 * H ≤ R) (ξ : (scPair δ h0 hmono) 0) :
    saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ hR2 ϑ 0 (sdlM δ h0 hmono hx0 hy0 0 ξ)).1 =
      saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ hR2 ϑ 0 ξ).1 := by
  obtain ⟨c, p, q⟩ := ξ
  obtain ⟨u, rfl⟩ : ∃ u, qP δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ u, qN δ h0 hmono 0 u = q := Submodule.mkQ_surjective _ q
  change saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ hR2 ϑ 0 (c, qP δ h0 hmono 0
      (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u), qN δ h0 hmono 0
      (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w))).1 =
    saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ hR2 ϑ 0 (c, qP δ h0 hmono 0 u,
      qN δ h0 hmono 0 w)).1
  rw [tr257_phi_fst, tr257_phi_fst]
  refine sdl_saShZ_eq hH hR _ _ ?_
  have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ c
      (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
      (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w),
    tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ c u w,
    val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u,
    hq.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)]
    with x x1 x2 x3 x4 hx'
  simp only [mem_Ioo] at hx'
  simp only [Function.comp] at x4
  rw [x1, x2, x3, x4]
  have hf : (Neck.shT R ϑ x).1 = x.1 - R := rfl
  rw [hf, sdlMu_one (by linarith) (by linarith), sdlMu_one (by linarith) (by linarith)]
  ring

/-- **A section reading vanishing up to `σ` gives the weighted constant difference on
`[h, σ]`**: `μ_h (r₁ - r₂) = -(d₁ - d₂)` there, since `μ_h β = 1` on `s ≥ h`. -/
lemma sdl_van_sec2 {σ h : ℝ} (hσ : 0 ≤ σ) (hh : 0 < h) (b1 b2 : (Neck.scCylC δ h0 hmono) 0)
    (hv : Van (Iic σ) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (sdgSec δ h0 hmono hσ (b1 - b2)))) :
    ∀ᵐ x ∂cyl, x.1 ∈ Icc h σ →
      sdlMu h x.1 * ((vl (show H0 from b1.2)) x - (vl (show H0 from b2.2)) x) =
        -(b1.1 - b2.1) := by
  set E := saEP δ h0 hmono hσ 0 with hE
  have e1 : sdgSec δ h0 hmono hσ (b1 - b2) =
      (show H0 from b1.2) - (show H0 from b2.2) + (b1.1 - b2.1) • E := rfl
  rw [e1] at hv
  have e2 := map_add (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    ((show H0 from b1.2) - (show H0 from b2.2)) ((b1.1 - b2.1) • E)
  have e3 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    (show H0 from b1.2) (show H0 from b2.2)
  have e4 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (b1.1 - b2.1) E
  filter_upwards [hv, Lp.coeFn_add (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      ((show H0 from b1.2) - (show H0 from b2.2)))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) ((b1.1 - b2.1) • E)),
    Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (show H0 from b1.2))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (show H0 from b2.2)),
    Lp.coeFn_smul (b1.1 - b2.1) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) E),
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)]
    with x x1 x2 x3 x4 x5 hx
  have k := x1 hx.2
  erw [e2, x2, Pi.add_apply, e3, x3, Pi.sub_apply, e4, x4, Pi.smul_apply, smul_eq_mul] at k
  have k5 : (vl E) x = saEPsi σ x.1 := x5
  have k6 : saEPsi σ x.1 = Real.smoothTransition x.1 := by
    simp only [saEPsi]
    rw [reinsCut_zero hx.2, sub_zero]
  rw [k5, k6] at k
  have hμβ := sdlMu_mul_st hh hx.1
  linear_combination sdlMu h x.1 * k - (b1.1 - b2.1) * hμβ

/-- **Over `a = 0`, Theorem 2.57 for the change of disks is the shift**: `Φ(0, ξ) = sdgSh ξ`. -/
theorem sdlΦ_zero {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (ξ : (scPair δ h0 hmono) 0) :
    sdlΦ δ h0 hmono hx0 hy0 hβ 0 ξ = sdgSh δ h0 hmono hx0.le hy0.le 0 ξ := by
  refine tr257_sol_eq ?_
  change tr257_Solves δ h0 hmono hβ hβ 0 _ (tr257_cylMap fun z => z + (hx : ℂ))
    (tr257_cylMap fun z => z - (hy : ℂ)) ξ _
  rw [sdg_fp, sdg_fm]
  unfold tr257_Solves
  rw [dif_pos rfl]
  intro u u' v v' hu hu' hv hv'
  rw [sdgSh_apply] at hu' hv' ⊢
  rw [← hu] at hu'
  rw [← hv] at hv'
  have h1 : (LP δ h0 hmono 0).mkQ u' = (LP δ h0 hmono 0).mkQ (shH (-hx) 0 u) := hu'
  have h2 : (LN δ h0 hmono 0).mkQ v' = (LN δ h0 hmono 0).mkQ (shH hy 0 v) := hv'
  have k1 := memL.1 ((Submodule.Quotient.eq _).1 h1)
  have k2 := memL.1 ((Submodule.Quotient.eq _).1 h2)
  have e1 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) u' (shH (-hx) 0 u)
  have e2 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) v' (shH hy 0 v)
  refine ⟨?_, ?_⟩
  · filter_upwards [k1, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u')
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH (-hx) 0 u)), val_shH (-hx) 0 u]
      with x x1 x2 x3 hx'
    have := x1 hx'
    erw [e1, x2, Pi.sub_apply, x3] at this
    change ξ.1 + _ = ξ.1 + _
    linarith
  · filter_upwards [k2, Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) v')
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (shH hy 0 v)), val_shH hy 0 v]
      with x x1 x2 x3 hx'
    have := x1 hx'
    erw [e2, x2, Pi.sub_apply, x3] at this
    change ξ.1 + _ = ξ.1 + _
    linarith

end Help

/-! ## 3. The inverse transition -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (hH1 : 1 ≤ hx + hy)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Ep" => Neck.scPair δ h0 hmono
local notation "LG" => sdlInsOp J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0
local notation "SH" => sdlSH δ h0 hmono hx0 hy0
local notation "MM" => sdlM δ h0 hmono hx0 hy0
local notation "SHH" => sdgSh δ h0 hmono (sdlH_nonneg hx0 hy0) (sdlH_nonneg hx0 hy0)
local notation "UN" => sdgUn δ h0 hmono (hx := hx) (hy := hy)
local notation "UH" => sdgUn δ h0 hmono (hx := hx + hy) (hy := hx + hy)

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The inverse transition** `(a'', v') ↦ (A_h(a''), ζ(a'', v'))`,
`ζ = v' + ∑_k L_k (U_H (Φ₂(α_h(a''), sdgSh (P_k v')) - sh_H (P_k v')))`. -/
def sdlTr2 (p : (linFamDom SE) 0) : (linFamDom SE) 0 :=
  (h257_A ((hx + hy) / 2) p.1, p.2 + ∑ k, LG k 0 (UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ
    (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) - SHH 0 (PK k 0 p.2))))

section Pair

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)

include hx0 hy0 hH1 ha0 hρ in
/-- **The node pairs of `ζ(a'', v')` in the coordinates of the disks shrunk by `H`** are the
solutions of Theorem 2.57 for the second change of disks:
`sh_H (P_k ζ) = Φ₂(α_h(a''), sdgSh (P_k v'))`. -/
theorem sdl_tr2_pair (v : SE 0) (k : Fin (Module.finrank ℝ E)) :
    SHH 0 (PK k 0 (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2) =
      sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx a) (SH 0 (PK k 0 v)) := by
  set ξ := PK k 0 v with hξd
  set η := sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx a) (SH 0 ξ) with hηd
  have hH := sdlH_nonneg hx0 hy0
  set w : Fin (Module.finrank ℝ E) → Ep 0 := fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ
    (sdgκ hy hx a) (SH 0 (PK k1 0 v)) - SHH 0 (PK k1 0 v)) with hw
  have e1 : PK k 0 (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 =
      ξ + sdgNI δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w k) := by
    change PK k 0 (v + ∑ k1, LG k1 0 (w k1)) = _
    rw [map_add, map_sum]
    simp only [sdl_pair_ins, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  rw [e1, map_add]
  obtain ⟨u1, hu1⟩ : ∃ u, qP δ h0 hmono 0 u = ξ.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u2, hu2⟩ : ∃ u, qN δ h0 hmono 0 u = ξ.2.2 := Submodule.mkQ_surjective _ _
  obtain ⟨u3, hu3⟩ : ∃ u, qP δ h0 hmono 0 u = η.2.1 := Submodule.mkQ_surjective _ _
  obtain ⟨u4, hu4⟩ : ∃ u, qN δ h0 hmono 0 u = η.2.2 := Submodule.mkQ_surjective _ _
  have hξ : ξ = (ξ.1, qP δ h0 hmono 0 u1, qN δ h0 hmono 0 u2) :=
    Prod.ext rfl (Prod.ext hu1.symm hu2.symm)
  have hη : η = (η.1, qP δ h0 hmono 0 u3, qN δ h0 hmono 0 u4) :=
    Prod.ext rfl (Prod.ext hu3.symm hu4.symm)
  have hξ'' : SH 0 ξ = (ξ.1,
      qP δ h0 hmono 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1)),
      qN δ h0 hmono 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) u2))) := by
    rw [sdlSH_apply, sdgSh_apply]
    conv_lhs => rw [hξ]
    rfl
  have ePP : shH (-hy) 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1)) =
      shH (-(hx + hy)) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u1) := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) _
  have eNN : shH hx 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) u2)) =
      shH (hx + hy) 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) u2) := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) _
  have hz : η - SHH 0 ξ = (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 u1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 u2)) := by
    rw [sdgSh_apply]
    conv_lhs => rw [hη, hξ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (map_sub (qP δ h0 hmono 0) u3 (shH (-(hx + hy)) 0 u1)).symm
    · exact (map_sub (qN δ h0 hmono 0) u4 (shH (hx + hy) 0 u2)).symm
  have hS := sdl_solves δ h0 hmono hG hy0 hx0 hβ ha0 hρ (SH 0 ξ)
  have hm := sdl_mem_a hG hy0 hx0 ha0 hρ
  have hm' := sdl_mem_κ hG hy0 hx0 ha0 hρ
  have hlen := sdl_len hG hy0 hx0 ha0 hρ
  have htw := sdl_twist hG hy0 hx0 ha0 hρ
  have hbig := sdl_lenbig hG hy0 hx0 ha0 hρ
  rw [sdgSig_comm] at hbig
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hP := sdg_condP hβ hy0.le hm'.1 hm'.2 hm.1 hm.2 hlen hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  have hN := sdg_condN hβ hy0.le hx0.le hm'.1 hm'.2 hm.1 hm.2 hlen htw hS
    (S := sdgSig hG hx hy + 1 - (hx + hy)) (by linarith) (by linarith) hξ'' hη
  rw [ePP] at hP
  rw [eNN] at hN
  have hP' := sdl_cond_congr (δ := δ) (h0 := h0) (hmono := hmono) hP
    (fun_mono_van (sdl_van_shP_mu (δ := δ) (h0 := h0)
    (hmono := hmono) hx0 hH1 (by linarith) u1) fun s hs => hs.1)
  have hN' := sdl_cond_congr (δ := δ) (h0 := h0) (hmono := hmono) hN
    (fun_mono_van (sdl_van_shN_mu (δ := δ) (h0 := h0)
    (hmono := hmono) hy0 hH1 (by linarith) u2) fun s hs => hs.2)
  have hex := sdg_exact (δ := δ) (h0 := h0) (hmono := hmono) hH hH (hH1)
    (hH1) (by linarith) (by linarith)
    (e := η.1 - ξ.1) (u3 - shH (-(hx + hy)) 0 u1) (u4 - shH (hx + hy) 0 u2) hP' hN'
  have hw' : w k = UH 0 (η.1 - ξ.1, qP δ h0 hmono 0 (u3 - shH (-(hx + hy)) 0 u1),
      qN δ h0 hmono 0 (u4 - shH (hx + hy) 0 u2)) := by
    simp only [hw]; rw [← hz]
  rw [hw', hex, ← hz]
  abel

end Pair


/-! ## 4. Reinsertions do not change the disc blocks nor the sections up to the cut -/

section Ins

lemma sdl_ins_sub (p : SE 0) (x : Fin (Module.finrank ℝ E) → Ep 0) :
    (p + ∑ k, LG k 0 (x k)).1 - p.1 =
      ∑ k, saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k (x k) := by
  let ι : SE 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  change ι (p + ∑ k, LG k 0 (x k)) - ι p = _
  rw [map_add, map_sum, add_sub_cancel_left]
  rfl

/-- **A sum of reinsertions at the cut `σ`** leaves the disc blocks unchanged, and, as a
section, the neck blocks on `s ≤ σ`. -/
theorem sdl_ins_near (p : SE 0) (x : Fin (Module.finrank ℝ E) → Ep 0) :
    (p + ∑ k, LG k 0 (x k)).1.1 = p.1.1 ∧ ∀ k,
      Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0)
          (((p + ∑ k, LG k 0 (x k)).1 - p.1).2 (glNodeX A, k)))) ∧
      Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0)
          (((p + ∑ k, LG k 0 (x k)).1 - p.1).2 (glNodeY A, k)))) := by
  have e := sdl_ins_sub J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 p x
  have hsec : ∀ (d : ℝ) (w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)),
      sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0)
        (d, w - d • saEP δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0) = w := fun d w => by
    simp only [sdgSec]; abel
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · have e1 := congrArg (sdgDisc δ h0 hmono) e
    rw [map_sub, map_sum] at e1
    have e2 : ∀ k1, sdgDisc δ h0 hmono (saIns A δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1
        (x k1)) = 0 := fun k1 => saIns_fst δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 k1 _
    simp only [e2, Finset.sum_const_zero] at e1
    exact sub_eq_zero.1 e1
  · rw [e, sdl_sum_blk δ h0 hmono hG hx0 hy0, saIns_x, saLamX_apply]
    erw [hsec]
    exact van_saLX δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 _
  · rw [e, sdl_sum_blk δ h0 hmono hG hx0 hy0, saIns_y, saLamY_apply]
    erw [hsec]
    exact van_saLY δ h0 hmono (sdlSig_nonneg hG hx0 hy0) 0 _

end Ins

/-! ## 5. Over `a = 0` -/

section Zero

/-- **Over `a = 0` the transition is the identity.** -/
theorem sdl_tr_zero (v : SE 0) :
    sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (0, v) = (0, v) := by
  have e : ∀ k, sdlΦ δ h0 hmono hx0 hy0 hβ 0 (MM 0 (PK k 0 v)) - SH 0 (PK k 0 v) = 0 :=
    fun k => by rw [sdlΦ_zero, sdlSH_apply, sub_self]
  simp only [sdlTr, sdgκ, h257_α_zero, e, map_zero, Finset.sum_const_zero, add_zero]

include hH1 in
/-- **Over `a'' = 0` the inverse transition is the identity.** -/
theorem sdl_tr2_zero (v : SE 0) :
    sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (0, v) = (0, v) := by
  have e : ∀ k, sdlΦ δ h0 hmono hy0 hx0 hβ 0 (SH 0 (PK k 0 v)) -
      SHH 0 (PK k 0 v) = 0 := fun k => by
    rw [sdlΦ_zero, sdlSh_comp hx0 hy0 hH1 (sdlH_nonneg hx0 hy0), sub_self]
  simp only [sdlTr2, sdgκ, h257_α_zero, e, map_zero, Finset.sum_const_zero, add_zero,
    h257_A_zero]

end Zero

/-! ## 6. The inverse transition lands in the core of `D`, and is sc-smooth -/

section Core

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hy hx)
  (hρH : ‖h257_A ((hx + hy) / 2) a‖ < h257_ρ (hx + hy))

include hx0 hy0 hρH in
lemma sdl_ok_A : h257_Ok ((hx + hy) / 2) (h257_A ((hx + hy) / 2) a) := by
  rcases h257_ok_of_le (sdlH_nonneg hx0 hy0) hρH.le with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

include hx0 hy0 hρH in
/-- `α_H(A_h(a'')) = α_h(a'')`, `H = h_x + h_y = 2h`. -/
lemma sdl_αH_A : h257_α (hx + hy) (h257_A ((hx + hy) / 2) a) = sdgκ hy hx a := by
  have e := sdg_α_α (h := (hx + hy) / 2) (h' := (hy + hx) / 2) (H := hx + hy)
    (by linarith) (by ring) (h257_ok_of_le (sdlH_nonneg hx0 hy0) hρH.le)
  rw [h257_α_A (by linarith) (sdl_ok_A hx0 hy0 hρH)] at e
  exact e.symm

include hx0 hy0 hH1 ha0 hρ hρH in
/-- **`ζ(a'', v')` lies in the core of `D` over `A_h(a'')`.** -/
theorem sdl_tr2_core (v : SE 0) :
    SaK A δ h0 hmono hβ (h257_A ((hx + hy) / 2) a)
      (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2.1 := by
  have hH := sdlH_nonneg hx0 hy0
  have hA0 : h257_A ((hx + hy) / 2) a ≠ 0 := h257_A_ne (by linarith) ha0
  rw [sa_K_iff hβ hH hA0 hρH, sdl_αH_A hx0 hy0 hρH]
  intro k
  have hm := sdl_mem_a hG hy0 hx0 ha0 hρ
  have hm' := sdl_mem_κ hG hy0 hx0 ha0 hρ
  change piSc δ h0 hmono hβ (sdgκ hy hx a,
      saSh δ h0 hmono hH 0 (PK k 0 (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)) =
    saSh δ h0 hmono hH 0 (PK k 0 (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2)
  rw [← sdgSh_eq_saSh, sdl_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ ha0 hρ,
    piSc_of_mem hβ hm']
  exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
    (sdg_anti hβ hm'.1 hm'.2 hm.1 hm.2 (sdl_solves δ h0 hmono hG hy0 hx0 hβ ha0 hρ _))

end Core

/-- **The inverse transition is sc-smooth** on `B_ρ ⊕ H^{3,δ₀}_c`, `ρ = sdgRho h_y h_x`. -/
theorem sdl_isScSmooth_tr2 :
    IsScSmooth (linFamU SE (sdgRho hG hy hx))
      (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ) := by
  have hU : IsScDomain (linFamDom SE) (linFamU SE (sdgRho hG hy hx)) := isScDomain_linFamU
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < sdgRho hG hy hx} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen
      (isOpen_lt continuous_norm continuous_const : IsOpen {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    rwa [univ_inter] at this
  have hκs : ContDiffOn ℝ ∞ (sdgκ hy hx) {a : ℂ | ‖a‖ < sdgRho hG hy hx} :=
    (h257_contDiffOn_α (sdl_h hy0 hx0)).mono fun a ha =>
      lt_of_lt_of_le ha (sdgRho_le_ρ hG)
  have hfst : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hA1 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := linFamU SE (sdgRho hG hy hx))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    (g := fun a : (ScBanach.const ℂ) 0 => (h257_A ((hx + hy) / 2) a : (ScBanach.const ℂ) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB
      (h257_contDiff_A (by linarith)).contDiffOn) hfst fun p hp => hp
  have hκ2 := IsScSmooth.comp (E := linFamDom SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const (ℂ × ℝ)) (U := linFamU SE (sdgRho hG hy hx))
    (V := {a : ℂ | ‖a‖ < sdgRho hG hy hx})
    (g := fun a : (ScBanach.const ℂ) 0 => ((sdgκ hy hx a, (0 : ℝ)) : (ScBanach.const (ℂ × ℝ)) 0))
    (f := fun p : (linFamDom SE) 0 => p.1) hU hB
    (isScSmooth_of_contDiffOn_const_finiteDim hB (hκs.prodMk contDiffOn_const)) hfst
    fun p hp => hp
  have hT := sdg257_theorem hy0.le hx0.le δ h0 hmono hβ hβ hδ0
  unfold MemoirTheorem257 at hT
  have hV := isScDomain_famDom (X := Ep) (sdg257_data hy0.le hx0.le).isOpen_dom
  have hk : ∀ k, IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
      LG k 0 (UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx p.1) (SH 0 (PK k 0 p.2)) -
        SHH 0 (PK k 0 p.2))) := fun k => by
    have hP : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
        SH 0 (PK k 0 p.2) :=
      (((SH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hY := hκ2.scPair hU hP
    have hΦ := hT.comp hU hV hY fun p hp => by
      refine ⟨?_, mem_univ _⟩
      change ‖sdgκ hy hx p.1‖ < 1 / 2
      exact lem314_norm_α (sdl_h hy0 hx0) (lt_of_lt_of_le hp (sdgRho_le_ρ hG))
    have hSH : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 =>
        SHH 0 (PK k 0 p.2) :=
      (((SHH).comp (PK k)).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hsub := hΦ.sub hU hSH
    have hun := ((UH).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
    exact ((LG k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hun
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (sdgRho hG hy hx)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  exact (hA1.scPair hU (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k))).congr
    hU fun p _ => rfl


/-! ## 7. The inverse transition undoes the transition on the core of `D` -/

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

section TrTr

variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < sdgRho hG hx hy)
  (hρ2 : ‖sdgκ hx hy a‖ < sdgRho hG hy hx) (hρH : ‖a‖ < h257_ρ (hx + hy))

include hx0 hy0 hρH in
/-- `α_h(α_h(a)) = α_H(a)`. -/
lemma sdl_κκ : sdgκ hy hx (sdgκ hx hy a) = h257_α (hx + hy) a :=
  sdg_α_α (h := (hx + hy) / 2) (h' := (hy + hx) / 2) (by linarith) (by ring)
    (h257_ok_of_le (sdlH_nonneg hx0 hy0) hρH.le)

include hx0 hy0 hH1 ha0 hρ hρ2 hρH in
/-- **`ζ(α_h(a), η'(a, v)) = v`** on the core of `D` over `a ≠ 0`: the node pairs of both read
by `sh_H` lie in the core over `α_H(a)` and have the same glued part
(`glued''' = glued'' ∘ θ_y = glued ∘ θ_x ∘ θ_y`), and both agree with `v` up to the cut. -/
theorem sdl_tr2_tr (v : SE 0) (hK : SaK A δ h0 hmono hβ a v.1) :
    sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)) = (a, v) := by
  have hH := sdlH_nonneg hx0 hy0
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm2 := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hm2' := sdl_mem_a hG hy0 hx0 hm2.1 hρ2
  have hm3 := sdl_mem_κ hG hy0 hx0 hm2.1 hρ2
  set v1 := (sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (a, v)).2 with hv1
  set w := (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v1)).2 with hw
  have hlen2 := sdl_len hG hy0 hx0 hm2.1 hρ2
  -- the node pairs read in the coordinates of `D'''` agree
  have hpair : ∀ k, SHH 0 (PK k 0 w) = SHH 0 (PK k 0 v) := fun k => by
    have hR2 := two_le_glLength hm3.1 hm3.2
    have h1 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 w)) = SHH 0 (PK k 0 w) := by
      rw [sdl_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hm2.1 hρ2]
      exact (piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
        (sdg_anti hβ hm3.1 hm3.2 hm2'.1 hm2'.2 (sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 _))
    have h2 : piLvl δ h0 hmono hβ hR2 (glTwist (sdgκ hy hx (sdgκ hx hy a))) 0
        (SHH 0 (PK k 0 v)) = SHH 0 (PK k 0 v) := by
      have hKs := (sa_K_iff hβ hH ha0 hρH v.1).1 hK k
      rw [← sdl_κκ hx0 hy0 hρH, piSc_of_mem hβ hm3] at hKs
      rw [sdgSh_eq_saSh]
      exact hKs
    refine piLvl_eq_of_glue hβ hR2 _ h1 h2 ?_
    have hS2 := sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 (SH 0 (PK k 0 v1))
    have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
      linarith
    have g1 := sdg_glue hβ hy0.le hm3.1 hm3.2 hm2'.1 hm2'.2 hS2 hRa
    have g2 := sdl_tr_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ v k
    have hlenH := sdl_len hG hx0 hy0 ha0 hρ
    have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
    have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
        (hR : glLength b + (hx + hy) ≤ glLength a),
        (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (saSh δ h0 hmono hH 0 (PK k 0 v))).1 =
          saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
            (PK k 0 v)).1 := by
      intro b eb
      subst eb
      intro hb2 hR
      exact sa_glue_shift hβ hH ha0 hρH v.1 k
    have g3 := key _ (sdl_κκ hx0 hy0 hρH).symm hR2 hR3
    rw [sdl_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hm2.1 hρ2, sdgSh_eq_saSh]
    erw [g1, g2, g3]
    exact (sdg_saShZ_comp hx0.le hy0.le hH rfl _ _ hR3 _).trans
      (sdl_glue_MM (δ := δ) (h0 := h0) (hmono := hmono) hβ hx0 hy0 hH hH1 (by linarith)
        (by linarith) _ _ hR3 (by linarith) _)
  -- the sections agree up to the cut
  obtain ⟨hd1, hn1⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v _
  obtain ⟨hd2, hn2⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v1 _
  have hσH : hx + hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hX : ∀ k, w.1.2 (glNodeX A, k) = v.1.2 (glNodeX A, k) := fun k => by
    have e := hpair k
    rw [sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.1) e
    have ec : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ep : saShP δ h0 hmono hH 0 ((LP δ h0 hmono 0).mkQ (w.1.2 (glNodeX A, k)).2) =
        saShP δ h0 hmono hH 0 ((LP δ h0 hmono 0).mkQ (v.1.2 (glNodeX A, k)).2) := ep'
    have hfar := sa_van_of_saShP hH ep
    have es := sdgSec_add_eq δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w.1.2 (glNodeX A, k))
      (v1.1.2 (glNodeX A, k)) (v.1.2 (glNodeX A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeX A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeX A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).1 (hn1 k).1
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  have hY : ∀ k, w.1.2 (glNodeY A, k) = v.1.2 (glNodeY A, k) := fun k => by
    have e := hpair k
    rw [sdgSh_apply, sdgSh_apply] at e
    have ec' := congrArg Prod.fst e
    have ep' := congrArg (fun x => x.2.2) e
    have ec0 : (w.1.2 (glNodeX A, k)).1 = (v.1.2 (glNodeX A, k)).1 := ec'
    have ec : (w.1.2 (glNodeY A, k)).1 = (v.1.2 (glNodeY A, k)).1 := by
      rw [sa_const_eq w.2 k, sa_const_eq v.2 k]; exact ec0
    have ep : saShN δ h0 hmono hH 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (w.1.2 (glNodeY A, k)).2)) =
        saShN δ h0 hmono hH 0 ((LN δ h0 hmono 0).mkQ (reflH 0 0 (v.1.2 (glNodeY A, k)).2)) :=
      ep'
    have hfar := sa_van_of_saShN hH ep
    have es := sdgSec_add_eq δ h0 hmono (sdlSig_nonneg hG hx0 hy0) (w.1.2 (glNodeY A, k))
      (v1.1.2 (glNodeY A, k)) (v.1.2 (glNodeY A, k)) ec
    have hn : Van (Iic (sdgSig hG hx hy)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (w.1.2 (glNodeY A, k)).2) -
          (show H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) from (v.1.2 (glNodeY A, k)).2))) := by
      rw [← es, map_add]; exact fun_add_van (hn2 k).2 (hn1 k).2
    exact Prod.ext ec (sub_eq_zero.1 (sa_eq_of_van (δ := δ) (h0 := h0) (hmono := hmono)
      (fun_mono_van hn (Iic_subset_Iic.2 hσH)) hfar))
  refine Prod.ext (sdl_Aκ hG hx0 hy0 hρ) ?_
  change w = v
  refine Subtype.ext (Prod.ext (hd2.trans hd1) (funext fun jk => ?_))
  obtain ⟨j, k⟩ := jk
  rcases sa_neck_cases hG j with rfl | rfl
  · exact hX k
  · exact hY k

include hx0 hy0 hH1 ha0 hρ hρ2 hρH in
/-- **The glued part of `v'` over `α_h(a)` is the shifted glued part of the de-weighted pair of
`ζ(α_h(a), v')` over `a`**: on `(h_y, R(a'') - h_x)` both read in the coordinates of `D'''`
give the glued part of `ζ` over `α_H(a)`, and near the two ends of `Z_{a''}` the gluing is the
section itself, where `ζ` and `v'` agree up to the cut. -/
theorem sdl_tr2_glue (v' : SE 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sdl_mem_κ hG hx0 hy0 ha0 hρ).1
        (sdl_mem_κ hG hx0 hy0 ha0 hρ).2) (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono hx0.le 0 (sdl_hR hG hx0 hy0 ha0 hρ)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sdl_mem_a hG hx0 hy0 ha0 hρ).2) (glTwist a) 0
          (MM 0 (PK k 0 (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
            (sdgκ hx hy a, v')).2))).1 := by
  have hH := sdlH_nonneg hx0 hy0
  have hm := sdl_mem_a hG hx0 hy0 ha0 hρ
  have hm2 := sdl_mem_κ hG hx0 hy0 ha0 hρ
  have hm2' := sdl_mem_a hG hy0 hx0 hm2.1 hρ2
  have hm3 := sdl_mem_κ hG hy0 hx0 hm2.1 hρ2
  set ζ := (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v')).2 with hζ
  have hlen := sdl_len hG hx0 hy0 ha0 hρ
  have hlen2 := sdl_len hG hy0 hx0 hm2.1 hρ2
  have htw := sdl_twist hG hx0 hy0 ha0 hρ
  have hbig := sdl_lenbig hG hx0 hy0 ha0 hρ
  have hσ1 := saSig_one hG
  have hσd : sdgSig hG hx hy = saSig hG + hx + hy + 1 := rfl
  have hσ := sdlSig_nonneg hG hx0 hy0
  have hR1 := sdl_hR hG hx0 hy0 ha0 hρ
  have hR2 := two_le_glLength hm3.1 hm3.2
  have hRa : glLength (sdgκ hy hx (sdgκ hx hy a)) + hy ≤ glLength (sdgκ hx hy a) := by
    linarith
  have hR3 : glLength (sdgκ hy hx (sdgκ hx hy a)) + (hx + hy) ≤ glLength a := by linarith
  -- the middle: both sides read in the coordinates of `D'''`
  have g1 := sdg_glue hβ hy0.le hm3.1 hm3.2 hm2'.1 hm2'.2
    (sdl_solves δ h0 hmono hG hy0 hx0 hβ hm2.1 hρ2 (SH 0 (PK k 0 v'))) hRa
  have key : ∀ (b : ℂ) (eb : h257_α (hx + hy) a = b) (hb2 : 2 ≤ glLength b)
      (hR : glLength b + (hx + hy) ≤ glLength a),
      (Phi δ h0 hmono hβ hb2 (glTwist b) 0 (saSh δ h0 hmono hH 0 (PK k 0 ζ))).1 =
        saShZ δ h0 hmono hH 0 hR (Phi δ h0 hmono hβ (two_le_glLength ha0 hm.2) (glTwist a) 0
          (PK k 0 ζ)).1 := by
    intro b eb
    subst eb
    intro hb2 hR
    exact sa_glue_shift hβ hH ha0 hρH ζ.1 k
  have g3 := key _ (sdl_κκ hx0 hy0 hρH).symm hR2 hR3
  have hMid : saShZ δ h0 hmono hy0.le 0 hRa (Phi δ h0 hmono hβ (two_le_glLength hm2.1 hm2.2)
      (glTwist (sdgκ hx hy a)) 0 (SH 0 (PK k 0 v'))).1 =
      saShZ δ h0 hmono hy0.le 0 hRa (saShZ δ h0 hmono hx0.le 0 hR1 (Phi δ h0 hmono hβ
        (two_le_glLength ha0 hm.2) (glTwist a) 0 (MM 0 (PK k 0 ζ))).1) := by
    rw [← g1, ← sdl_tr2_pair J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hm2.1 hρ2 v' k,
      sdgSh_eq_saSh]
    erw [g3]
    rw [sdg_saShZ_comp hx0.le hy0.le hH rfl _ _ hR3]
    exact (sdl_glue_MM (δ := δ) (h0 := h0) (hmono := hmono) hβ hx0 hy0 hH hH1 (by linarith)
      (by linarith) _ _ hR3 (by linarith) _).symm
  -- representatives
  set u' : H0 := (v'.1.2 (glNodeX A, k)).2 with hu'
  set w' : H0 := reflH 0 0 (v'.1.2 (glNodeY A, k)).2 with hw'
  set c' := (v'.1.2 (glNodeX A, k)).1 with hc'
  set u : H0 := (ζ.1.2 (glNodeX A, k)).2 with hu
  set w : H0 := reflH 0 0 (ζ.1.2 (glNodeY A, k)).2 with hw
  set c := (ζ.1.2 (glNodeX A, k)).1 with hc
  have hξ' : SH 0 (PK k 0 v') = (c',
      qP δ h0 hmono 0 (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u')),
      qN δ h0 hmono 0 (shH hy 0 (mulHL (fun s => sdlMu hy (-s))
        (mult_sdlMuN hy0 (3 + 0)) w'))) := by
    rw [sdlSH_apply, sdgSh_apply]; rfl
  have hξ : MM 0 (PK k 0 ζ) = (c, qP δ h0 hmono 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u),
      qN δ h0 hmono 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)) := rfl
  set Rb := glLength (sdgκ hx hy a) with hRb
  set ϑb := glTwist (sdgκ hx hy a) with hϑb
  have hU := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength hm2.1 hm2.2)
    ϑb c' (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'))
    (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hV := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ (two_le_glLength ha0 hm.2)
    (glTwist a) c (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
    (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  rw [hξ', hξ, hU, hV] at hMid
  rw [hξ', hξ, hU, hV]
  have hM := sdg_van_of_saShZ δ h0 hmono hy0.le hx0.le hR1 hRa _ _ hMid
  refine sdg_qZ_eq δ h0 hmono hx0.le _ _ _ ?_
  -- expansions
  have hgb := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ Rb Rb ϑb c'
    (shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'))
    (shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hga := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ (glLength a) (glLength a)
    (glTwist a) c (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
    (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  have hq := (measurePreserving_shT (-hx) 0).quasiMeasurePreserving
  have hga' := hq.ae_eq_comp hga
  have hqb := (measurePreserving_shT Rb ϑb).quasiMeasurePreserving
  have hw'sh := hqb.ae_eq_comp
    (val_shH hy 0 (mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w'))
  have hqc := ((measurePreserving_shT hy 0).comp
    (measurePreserving_shT Rb ϑb)).quasiMeasurePreserving
  have m1 := hq.ae_eq_comp (val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u')
  have m2 := hq.ae_eq_comp (val_mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u)
  have m3 := hqc.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w')
  have m4 := hqc.ae_eq_comp (val_mulHL (fun s => sdlMu hy (-s)) (mult_sdlMuN hy0 (3 + 0)) w)
  -- the sections agree up to the cut
  obtain ⟨-, hn⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v'
    (fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hX0 := sdl_van_sec2 (δ := δ) (h0 := h0) (hmono := hmono) hσ hx0 (ζ.1.2 (glNodeX A, k))
    (v'.1.2 (glNodeX A, k)) (hn k).1
  have hX1 := hq.ae hX0
  have hY0 := sdl_van_sec2 (δ := δ) (h0 := h0) (hmono := hmono) hσ hy0 (ζ.1.2 (glNodeY A, k))
    (v'.1.2 (glNodeY A, k)) (hn k).2
  have hY1 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae hY0
  have hY2 : ∀ᵐ y ∂cyl, y.1 ∈ Icc (-sdgSig hG hx hy) (-hy) →
      sdlMu hy (-y.1) * ((vl w) y - (vl w') y) =
        -((ζ.1.2 (glNodeY A, k)).1 - (v'.1.2 (glNodeY A, k)).1) := by
    filter_upwards [hY1, val_reflH 0 0 (show H0 from (ζ.1.2 (glNodeY A, k)).2),
      val_reflH 0 0 (show H0 from (v'.1.2 (glNodeY A, k)).2)] with y y1 y2 y3 hy'
    rw [y2, y3]
    have hf : (rfT 0 0 y).1 = -y.1 := by simp [rfT]
    have := y1 (by rw [hf]; exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩)
    rwa [hf] at this
  have hY3 := (measurePreserving_shT hy 0).quasiMeasurePreserving.ae hY2
  have hY4 := hqb.ae hY3
  have hcY : (ζ.1.2 (glNodeY A, k)).1 = c := sa_const_eq ζ.2 k
  have hcY' : (v'.1.2 (glNodeY A, k)).1 = c' := sa_const_eq v'.2 k
  rw [hcY, hcY'] at hY4
  filter_upwards [hM, hgb, hga', val_shH (-hx) 0 (mulHL (sdlMu hx) (mult_sdlMu hx0 (3 + 0)) u'),
    hw'sh, hX1, hY4, m1, m2, m3, m4]
    with x xM xb xa xu xw xX xY x1 x2 x3 x4 hx'
  simp only [mem_Ioo] at hx'
  simp only [Function.comp] at xa xw x1 x2 x3 x4
  have hfst : (Neck.shT (-hx) 0 x).1 = x.1 + hx := by simp [Neck.shT]
  by_cases hL : x.1 ≤ hy
  · rw [xb, xa, xu, x1, x2, hfst, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
      chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
    have hb1 : βa β Rb x.1 = 1 := hβ.one_of_le _ (by linarith)
    have hb2 : βa β (glLength a) (x.1 + hx) = 1 := hβ.one_of_le _ (by linarith)
    rw [hb1, hb2]
    have := xX (by rw [hfst]; exact ⟨by linarith, by linarith⟩)
    rw [hfst] at this
    linear_combination (-1 : ℝ) * this
  by_cases hMm : x.1 < Rb - hx
  · exact xM ⟨lt_of_not_ge hL, by linarith⟩
  push Not at hMm
  have hsh : Neck.shT (glLength a) (glTwist a) (Neck.shT (-hx) 0 x) =
      Neck.shT hy 0 (Neck.shT Rb ϑb x) := by
    simp only [Neck.shT, rot_rot, htw, hlen]
    refine Prod.ext ?_ ?_
    · simp only [hRb]; ring
    · simp only [hϑb, add_zero, zero_add]
  rw [xb, xa, hfst, hsh, xw, x3, x4, chiZ_one (R := Rb) ⟨hx'.1.le, hx'.2.le⟩,
    chiZ_one (R := glLength a) ⟨by linarith, by linarith⟩]
  have hb1 : βa β Rb x.1 = 0 := hβ.zero_of_ge (by linarith)
  have hb2 : βa β (glLength a) (x.1 + hx) = 0 := hβ.zero_of_ge (by linarith)
  rw [hb1, hb2]
  have hf2 : (Neck.shT hy 0 (Neck.shT Rb ϑb x)).1 = x.1 - Rb - hy := rfl
  have := xY (by rw [hf2]; exact ⟨by linarith, by linarith⟩)
  linear_combination (-1 : ℝ) * this

include hx0 hy0 hH1 ha0 hρ hρ2 hρH in
/-- **`η'(a, ζ(α_h(a), v')) = v'`** on the core of `D''` over `α_h(a)`. -/
theorem sdl_tr_tr2' (v' : SE 0)
    (hK : SaKLow A δ h0 hmono hx0 hy0 hβ (sdgκ hx hy a) v'.1) :
    sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (a, (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (sdgκ hx hy a, v')).2) =
      (sdgκ hx hy a, v') := by
  have hσx : hx ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  have hσy : hy ≤ sdgSig hG hx hy := by
    have := saSig_one hG; simp only [sdgSig]; linarith
  obtain ⟨hd, hn⟩ := sdl_ins_near J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 v'
    (fun k1 => UH 0 (sdlΦ δ h0 hmono hy0 hx0 hβ (sdgκ hy hx (sdgκ hx hy a))
      (SH 0 (PK k1 0 v')) - SHH 0 (PK k1 0 v')))
  have hneg : ∀ (B1 B2 : (blocks A δ h0 hmono) 0) j,
      sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((B2 - B1).2 j) =
        -sdgSec δ h0 hmono (sdlSig_nonneg hG hx0 hy0) ((B1 - B2).2 j) := fun B1 B2 j => by
    rw [← sdgSec_neg, ← neg_sub]; rfl
  refine Prod.ext rfl ?_
  refine (sdl_tr_unique J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ ha0 hρ _ v' hK
    (fun k => sdl_tr2_glue J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ ha0 hρ hρ2 hρH v' k)
    hd.symm fun k => ⟨?_, ?_⟩).symm
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).1 (Iic_subset_Iic.2 hσx))
  · rw [hneg, map_neg]
    exact fun_neg_van (fun_mono_van (hn k).2 (Iic_subset_Iic.2 hσy))

end TrTr

include hx0 hy0 hH1 in
/-- **`η'(ζ(a'', v')) = v'`** on the core of `D''` over `a'' ≠ 0`, for `A_h(a'')` in the
domain of the transition. -/
theorem sdl_tr_tr2 {b : ℂ} (hb0 : b ≠ 0) (hρb : ‖b‖ < sdgRho hG hy hx)
    (hρA : ‖h257_A ((hx + hy) / 2) b‖ < sdgRho hG hx hy)
    (hρH : ‖h257_A ((hx + hy) / 2) b‖ < h257_ρ (hx + hy)) (v' : SE 0)
    (hK : SaKLow A δ h0 hmono hx0 hy0 hβ b v'.1) :
    sdlTr J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ
      (sdlTr2 J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hβ (b, v')) = (b, v') := by
  have e : sdgκ hx hy (h257_A ((hx + hy) / 2) b) = b :=
    h257_α_A (by linarith) (sdl_ok_A hx0 hy0 hρH)
  have hA0 : h257_A ((hx + hy) / 2) b ≠ 0 := h257_A_ne (by linarith) hb0
  have := sdl_tr_tr2' J hsm G δ h0 hmono hA hδ hδ0 hG hx0 hy0 hH1 hβ hA0 hρA (by rw [e]; exact hρb)
    hρH v' (by rw [e]; exact hK)
  rw [e] at this
  exact this

end Main

end GWMemoir
