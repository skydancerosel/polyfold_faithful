import GWMemoir.GlueEquationsLeibniz

/-!
# The exchange of the two half-cylinders commutes with the splicing projection `π_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the total gluing
`Φ_a = (⊕_a, ⊖_a)` and the projection `π_a` of Theorem 2.49, pp. 45–50) and §3.1 (p. 68).

At a nodal pair `{x, y}` the memoir takes positive polar coordinates `(s, t)` at `x` and negative
ones `(s', t')` at `y`.  Exchanging the roles of `x` and `y` reads a pair `(c, r⁺, r⁻)` of
`E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` as
`(c, r⁻(-s, -t), r⁺(-s', -t'))` (`gwIsoK_swap`).  With `β(-s) + β(s) = 1` the glued and the
anti-glued maps transform under the reflection `(s, t) ↦ (R - s, ϑ - t)` of `Z_a` and `C_a`:

  `⊕_a(swap h) = ⊕_a(h)(R - s, ϑ - t)`,  `[swap h]` averages agree,
  `⊖_a(swap h) = -⊖_a(h)(R - s, ϑ - t)`         (`gwIsoK_phi_swap`).

Hence `π_a`, the projection onto `ker ⊖_a` along `ker ⊕_a`, commutes with the exchange
(**`gwIsoK_piLvl_swap`**, **`gwIsoK_piSc_swap`**) for every gluing parameter `a`, the twist
included.  This is what the involution `z ↦ 1/z` of the self-node needs: it fixes `a` and
exchanges the two half-cylinders.

* `gwIsoK_reflH_mulHL`, `gwIsoK_trH_reflH`: the reflection against multiplications and circle
  averages, `[u(c - s, ϑ - t)]_σ = [u]_{c - σ}`.
* `gwIsoK_rNP`, `gwIsoK_rPN`, `gwIsoK_rZ`: the reflections on the quotients
  `H(ℝ^± × S¹)` and `H(Z_a)`.
* `gwIsoK_swap_swap`: the exchange is an involution.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The reflection against multiplications and circle averages -/

section Refl

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- `(f u)(c - s, ϑ - t) = r · g(s) u(c - s, ϑ - t)` when `f(c - s) = r g(s)`. -/
lemma gwIsoK_reflH_mulHL (c ϑ r : ℝ) {f g : ℝ → ℝ} (hf : Mult m f) (hg : Mult m g)
    (hfg : ∀ s, f (c - s) = r * g s) (u : H m hd) :
    reflH c ϑ (mulHL f hf u) = r • mulHL g hg (reflH c ϑ u) := by
  apply valCLM_injective
  rw [map_smul]
  apply Lp.ext
  have hq := (measurePreserving_rfT c ϑ).quasiMeasurePreserving
  filter_upwards [val_reflH (hδ := hd) c ϑ (mulHL f hf u), hq.ae_eq_comp (val_mulHL f hf u),
    Lp.coeFn_smul r (valCLM m hd (mulHL g hg (reflH c ϑ u))),
    val_mulHL g hg (reflH c ϑ u), val_reflH (hδ := hd) c ϑ u] with x h1 h2 h3 h4 h5
  rw [h1, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  simp only [Function.comp] at h2
  rw [h2]
  change f (c - x.1) * _ = _
  rw [hfg]; ring

/-- `f u = r · g u` when `f = r g`. -/
lemma gwIsoK_mulHL_eq_smul (r : ℝ) {f g : ℝ → ℝ} (hf : Mult m f) (hg : Mult m g)
    (hfg : ∀ s, f s = r * g s) (u : H m hd) : mulHL f hf u = r • mulHL g hg u := by
  apply valCLM_injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [val_mulHL f hf u, Lp.coeFn_smul r (valCLM m hd (mulHL g hg u)),
    val_mulHL g hg u] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, hfg]; ring

/-- **`[u(c - s, ϑ - t)]_σ = [u]_{c - σ}`.** -/
theorem gwIsoK_trH_reflH (hm : 1 ≤ m) (σ c ϑ : ℝ) (u : H m hd) :
    trH hm σ (reflH c ϑ u) = trH hm (c - σ) u := by
  have := Continuous.ext_on (dense_test m hd)
    ((trH hm σ).comp (reflH c ϑ)).continuous (trH (hδ := hd) hm (c - σ)).continuous
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      simp only [ContinuousLinearMap.comp_apply]
      rw [reflH_toH_csub, trH_toH, trH_toH]
      have hp : Function.Periodic (fun t => φ (c - σ, t)) 1 := fun t => hφ.periodic _ t
      rw [← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one]
      simp only [Prod.mk_sub_mk]
      rw [intervalIntegral.integral_comp_sub_left (fun t => φ (c - σ, t)) ϑ]
      have h := hp.intervalIntegral_add_eq (ϑ - 1) 0
      rw [sub_add_cancel, zero_add] at h
      rw [sub_zero, h])
  exact congrFun this u

end Refl

/-! ## 2. The reflections on the quotients and the exchange of the half-cylinders -/

section Swap

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)

local notation "Hm" => H (3 + m) (δ_nonneg δ h0 hmono m)

/-- The class of `u` in `H^{3+m,δ_m}(ℝ⁺ × S¹)`. -/
def gwIsoK_qP : Hm →L[ℝ] (scHalfPos δ h0 hmono) m := (LP δ h0 hmono m).mkQL

/-- The class of `u` in `H^{3+m,δ_m}(ℝ⁻ × S¹)`. -/
def gwIsoK_qN : Hm →L[ℝ] (scHalfNeg δ h0 hmono) m := (LN δ h0 hmono m).mkQL

/-- The class of `u` in `H^{3+m}(Z_a)`. -/
def gwIsoK_qZ (R : ℝ) : Hm →L[ℝ] (scFin δ h0 hmono R) m := (LZ δ h0 hmono R m).mkQL

/-- `[u⁻] ↦ [u⁻(-s, -t)]`, from `H^{3+m,δ_m}(ℝ⁻ × S¹)` to `H^{3+m,δ_m}(ℝ⁺ × S¹)`. -/
def gwIsoK_rNP : (scHalfNeg δ h0 hmono) m →L[ℝ] (scHalfPos δ h0 hmono) m :=
  (LN δ h0 hmono m).liftQL ((gwIsoK_qP δ h0 hmono m).comp (reflH 0 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_reflH (memL.1 hu) 0 0 fun s hs => by
      simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith))

/-- `[u⁺] ↦ [u⁺(-s', -t')]`, from `H^{3+m,δ_m}(ℝ⁺ × S¹)` to `H^{3+m,δ_m}(ℝ⁻ × S¹)`. -/
def gwIsoK_rPN : (scHalfPos δ h0 hmono) m →L[ℝ] (scHalfNeg δ h0 hmono) m :=
  (LP δ h0 hmono m).liftQL ((gwIsoK_qN δ h0 hmono m).comp (reflH 0 0)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_reflH (memL.1 hu) 0 0 fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith))

/-- `[v] ↦ [v(R - s, ϑ - t)]` on `H^{3+m}(Z_a)`, `Z_a = [0, R] × S¹`. -/
def gwIsoK_rZ (R ϑ : ℝ) : (scFin δ h0 hmono R) m →L[ℝ] (scFin δ h0 hmono R) m :=
  (LZ δ h0 hmono R m).liftQL ((gwIsoK_qZ δ h0 hmono m R).comp (reflH R ϑ)) fun u hu =>
    (Submodule.Quotient.mk_eq_zero _).2 (memL.2 (van_reflH (memL.1 hu) R ϑ fun s hs => by
      simp only [mem_Ioo] at hs ⊢; constructor <;> linarith [hs.1, hs.2]))

/-- **The exchange of the two half-cylinders**: `(c, r⁺, r⁻) ↦ (c, r⁻(-s, -t), r⁺(-s', -t'))`. -/
def gwIsoK_swap : (scPair δ h0 hmono) m →L[ℝ] (scPair δ h0 hmono) m :=
  (prC δ h0 hmono m).prod (((gwIsoK_rNP δ h0 hmono m).comp (prN δ h0 hmono m)).prod
    ((gwIsoK_rPN δ h0 hmono m).comp (prP δ h0 hmono m)))

/-- The reflection of `G^a = H(Z_a) ⊕ ℝ ⊕ H(C_a)`: `(v, c', w) ↦ (v(R - s, ϑ - t), c',
-w(R - s, ϑ - t))`. -/
def gwIsoK_refG (R ϑ : ℝ) : (scG δ h0 hmono R) m →L[ℝ] (scG δ h0 hmono R) m :=
  ((gwIsoK_rZ δ h0 hmono m R ϑ).comp (qrV δ h0 hmono (R := R) m)).prod
    ((qrC δ h0 hmono (R := R) m).prod (-((reflH R ϑ).comp (qrW δ h0 hmono (R := R) m))))

variable {δ h0 hmono m}

lemma gwIsoK_rNP_mk (u : Hm) :
    gwIsoK_rNP δ h0 hmono m (gwIsoK_qN δ h0 hmono m u) = gwIsoK_qP δ h0 hmono m (reflH 0 0 u) :=
  rfl

lemma gwIsoK_rPN_mk (u : Hm) :
    gwIsoK_rPN δ h0 hmono m (gwIsoK_qP δ h0 hmono m u) = gwIsoK_qN δ h0 hmono m (reflH 0 0 u) :=
  rfl

lemma gwIsoK_rZ_mk (R ϑ : ℝ) (u : Hm) :
    gwIsoK_rZ δ h0 hmono m R ϑ (gwIsoK_qZ δ h0 hmono m R u) =
      gwIsoK_qZ δ h0 hmono m R (reflH R ϑ u) := rfl

lemma gwIsoK_swap_mk (c : ℝ) (u w : Hm) :
    gwIsoK_swap δ h0 hmono m (c, gwIsoK_qP δ h0 hmono m u, gwIsoK_qN δ h0 hmono m w) =
      (c, gwIsoK_qP δ h0 hmono m (reflH 0 0 w), gwIsoK_qN δ h0 hmono m (reflH 0 0 u)) := rfl

lemma gwIsoK_exists_mk (x : (scPair δ h0 hmono) m) : ∃ (c : ℝ) (u w : Hm),
    x = (c, gwIsoK_qP δ h0 hmono m u, gwIsoK_qN δ h0 hmono m w) := by
  obtain ⟨c, p, q⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : Hm, gwIsoK_qP δ h0 hmono m u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : Hm, gwIsoK_qN δ h0 hmono m w = q := Submodule.mkQ_surjective _ q
  exact ⟨c, u, w, rfl⟩

/-- **The exchange is an involution.** -/
theorem gwIsoK_swap_swap (x : (scPair δ h0 hmono) m) :
    gwIsoK_swap δ h0 hmono m (gwIsoK_swap δ h0 hmono m x) = x := by
  obtain ⟨c, u, w, rfl⟩ := gwIsoK_exists_mk x
  rw [gwIsoK_swap_mk, gwIsoK_swap_mk, reflH_reflH, reflH_reflH]

end Swap

/-! ## 3. The total gluing transforms under the reflection of `Z_a` and `C_a` -/

section Phi

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

local notation "Hm" => H (3 + m) (δ_nonneg δ h0 hmono m)
local notation "qP" => gwIsoK_qP δ h0 hmono m
local notation "qN" => gwIsoK_qN δ h0 hmono m
local notation "qZ" => gwIsoK_qZ δ h0 hmono m R

include hβ in
lemma gwIsoK_βa_refl (s : ℝ) : βa β R (R - s) = 1 * (1 - βa β R s) := by
  simp only [βa, one_mul]
  have := hβ.symm (s - R / 2)
  rw [show R - s - R / 2 = -(s - R / 2) by ring]
  linarith

omit hR2 in
/-- `χ_Z` and its reflection agree on `Z_a`. -/
lemma gwIsoK_rZ_gZ : gwIsoK_rZ δ h0 hmono m R ϑ (gZ δ h0 hmono (R := R) m) =
    gZ δ h0 hmono (R := R) m := by
  have e : gZ δ h0 hmono (R := R) m = qZ (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R)) :=
    rfl
  rw [e, gwIsoK_rZ_mk, reflH_toH_csub]
  refine (Submodule.Quotient.eq _).2 (memL.2 ?_)
  change Van (Ioo 0 R) (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
    ((toH (3 + m) (δ_nonneg δ h0 hmono m) ((isTest_chiZ R).csub (R, ϑ)) : Hm) -
      toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R)))
  rw [map_sub]
  refine van_of_ae (φ := fun x => chiZ R (R - x.1) - chiZ R x.1) ?_ fun x hx => ?_
  · filter_upwards [Lp.coeFn_sub (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
        (toH (3 + m) (δ_nonneg δ h0 hmono m) ((isTest_chiZ R).csub (R, ϑ))))
        (valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (toH (3 + m) (δ_nonneg δ h0 hmono m) (isTest_chiZ R))),
      val_toH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) ((isTest_chiZ R).csub (R, ϑ)),
      val_toH (m := 3 + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_chiZ R)] with x h0' h1 h2
    rw [h0', Pi.sub_apply]
    exact congrArg₂ (· - ·) h1 h2
  · simp only [mem_Ioo] at hx
    rw [chiZ_one ⟨by linarith, by linarith⟩, chiZ_one ⟨hx.1.le, hx.2.le⟩, sub_self]

/-- **The total gluing transforms under the exchange**: `Φ_a(swap h) = refl(Φ_a h)`. -/
theorem gwIsoK_phi_swap (x : (scPair δ h0 hmono) m) :
    Phi δ h0 hmono hβ hR2 ϑ m (gwIsoK_swap δ h0 hmono m x) =
      gwIsoK_refG δ h0 hmono m R ϑ (Phi δ h0 hmono hβ hR2 ϑ m x) := by
  obtain ⟨c, u, w, rfl⟩ := gwIsoK_exists_mk x
  rw [gwIsoK_swap_mk, phi_apply, phi_apply]
  have hb1 := gwIsoK_βa_refl hβ (R := R)
  have hb2 : ∀ s, (1 - βa β R (R - s)) = 1 * βa β R s := fun s => by rw [hb1]; ring
  have hb5 : ∀ s, (βa β R (R - s) - 1) = (-1) * βa β R s := fun s => by rw [hb1]; ring
  have hb52 : ∀ s, (βa β R s - 1) = (-1) * (1 - βa β R s) := fun s => by ring
  have m1' := m1 hβ R (3 + m)
  have m2' := m2 hβ R (3 + m)
  have m5' := m5 hβ R (3 + m)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change c • gZ δ h0 hmono (R := R) m + qZ (mulHL _ m1' (reflH 0 0 w)) +
        qZ (mulHL _ m2' (shH R ϑ (reflH 0 0 u))) =
      gwIsoK_rZ δ h0 hmono m R ϑ (c • gZ δ h0 hmono (R := R) m +
        qZ (mulHL _ m1' u) + qZ (mulHL _ m2' (shH R ϑ w)))
    rw [map_add, map_add, map_smul, gwIsoK_rZ_gZ, gwIsoK_rZ_mk, gwIsoK_rZ_mk,
      gwIsoK_reflH_mulHL R ϑ 1 m1' m2' hb1, one_smul,
      gwIsoK_reflH_mulHL R ϑ 1 m2' m1' hb2, one_smul, reflH_comp_shH, sub_self, sub_self,
      shH_comp_reflH, zero_add, zero_add]
    abel
  · change (1 / 2 : ℝ) • trH (hm3 m) (R / 2) (reflH 0 0 w) +
        (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) (reflH 0 0 u) =
      (1 / 2 : ℝ) • trH (hm3 m) (R / 2) u + (1 / 2 : ℝ) • trH (hm3 m) (-(R / 2)) w
    rw [gwIsoK_trH_reflH, gwIsoK_trH_reflH, zero_sub, zero_sub, neg_neg, add_comm]
  · change mulHL _ m5' (reflH 0 0 w) + mulHL _ m1' (shH R ϑ (reflH 0 0 u)) =
      -(reflH R ϑ (mulHL _ m5' u + mulHL _ m1' (shH R ϑ w)))
    rw [map_add, gwIsoK_reflH_mulHL R ϑ (-1) m5' m1' hb5,
      gwIsoK_reflH_mulHL R ϑ 1 m1' m2' hb1, reflH_comp_shH, sub_self, sub_self,
      shH_comp_reflH, zero_add, zero_add, gwIsoK_mulHL_eq_smul (-1) m5' m2' hb52]
    simp only [neg_smul, one_smul, neg_add_rev, neg_neg]

/-- **`π_a` commutes with the exchange of the half-cylinders**, on every level. -/
theorem gwIsoK_piLvl_swap (x : (scPair δ h0 hmono) m) :
    piLvl δ h0 hmono hβ hR2 ϑ m (gwIsoK_swap δ h0 hmono m x) =
      gwIsoK_swap δ h0 hmono m (piLvl δ h0 hmono hβ hR2 ϑ m x) := by
  apply (gluingScIso δ h0 hmono hβ hR2 ϑ m).injective
  change Phi δ h0 hmono hβ hR2 ϑ m _ = Phi δ h0 hmono hβ hR2 ϑ m _
  rw [phi_piLvl, gwIsoK_phi_swap, gwIsoK_phi_swap, phi_piLvl]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (0 : Hm) = -reflH R ϑ (0 : Hm)
  rw [map_zero, neg_zero]

/-- The anti-gluing part vanishes on `swap h` exactly when it vanishes on `h`. -/
theorem gwIsoK_antiGlue_swap_iff (x : (scPair δ h0 hmono) m) :
    (Phi δ h0 hmono hβ hR2 ϑ m (gwIsoK_swap δ h0 hmono m x)).2 = 0 ↔
      (Phi δ h0 hmono hβ hR2 ϑ m x).2 = 0 := by
  rw [← piLvl_eq_self_iff, ← piLvl_eq_self_iff, gwIsoK_piLvl_swap]
  constructor
  · intro h
    have := congrArg (gwIsoK_swap δ h0 hmono m) h
    rwa [gwIsoK_swap_swap, gwIsoK_swap_swap] at this
  · intro h; rw [h]

end Phi

/-! ## 4. The splicing `(a, h) ↦ π_a h` -/

section Sc

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The splicing `π` commutes with the exchange of the half-cylinders**, for every
parameter `a` (`π_a = id` unless `0 < |a| < 1/2`). -/
theorem gwIsoK_piSc_swap (a : ℂ) (x : (scPair δ h0 hmono) 0) :
    piSc δ h0 hmono hβ (a, gwIsoK_swap δ h0 hmono 0 x) =
      gwIsoK_swap δ h0 hmono 0 (piSc δ h0 hmono hβ (a, x)) := by
  by_cases ha : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · simp only [piSc, dif_pos ha]
    exact gwIsoK_piLvl_swap hβ _ _ x
  · simp only [piSc, dif_neg ha]

/-- `π_a h = h` exactly when `π_a(swap h) = swap h`. -/
theorem gwIsoK_piSc_swap_iff (a : ℂ) (x : (scPair δ h0 hmono) 0) :
    piSc δ h0 hmono hβ (a, gwIsoK_swap δ h0 hmono 0 x) = gwIsoK_swap δ h0 hmono 0 x ↔
      piSc δ h0 hmono hβ (a, x) = x := by
  rw [gwIsoK_piSc_swap]
  constructor
  · intro h
    have := congrArg (gwIsoK_swap δ h0 hmono 0) h
    rwa [gwIsoK_swap_swap, gwIsoK_swap_swap] at this
  · intro h; rw [h]

end Sc

end GWMemoir
