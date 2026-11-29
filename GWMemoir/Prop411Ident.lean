import GWMemoir.Prop411Def

/-!
# Proposition 4.11: the identities of Appendix 5.5 on representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.5 (pp. 160–164).

For `0 < |a| < 1/2` and `η = (c, [u], [v]) ∈ E_m` (`u, v ∈ H^{3+m,δ_m}(ℝ × S¹)`):

* `∂_t(⊕_a η) = ⊕̂_a(∂_t η)` and `∂_t(⊖_a η) = ⊖̂_a(∂_t η)` (`p411_glue_dt`, `p411_anti_dt`);
* `∂_s(⊕_a η) = ⊕̂_a(∂_s η) + [β_a'(u - τv)]_{Z_a}` (`p411_glue_ds`), as on p. 161;
* `∂_s(⊖_a η) = ⊖̂_a(∂_s η) + β_a'(u + τv) - 2c'β_a'`, `c' = ½([u]_{R/2} + [v]_{-R/2})`
  (`p411_anti_ds`).

With these, `D^a_t = π̂_a ∘ ∂_t`, `C^a_t = (1 - π̂_a) ∘ ∂_t` (this is `ξ = π̂_a(∂_t η)` of p. 160),
and `D^a_s = π̂_a ∘ ∂_s + Φ̂_a⁻¹([β_a'(u - τv)], 0)`,
`C^a_s = (1 - π̂_a) ∘ ∂_s + Φ̂_a⁻¹(0, β_a'(u + τv) - 2c'β_a')` on representatives
(`p411_Dt_rep`, `p411_Ct_rep`, `p411_Ds_rep`, `p411_Cs_rep` in `GWMemoir.Prop411Fam`).
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. `∂` against shifts, multipliers and test functions -/

section Tool

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The inclusion `H^{(ℓ+1)+m,δ_m} → H^{ℓ+m,δ_m}`. -/
abbrev p411_low (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ℓ m : ℕ) :
    H (ℓ + 1 + m) (δ_nonneg δ h0 hmono m) →L[ℝ] H (ℓ + m) (δ_nonneg δ h0 hmono m) :=
  inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) (show ℓ + m ≤ ℓ + 1 + m by omega) le_rfl

lemma p411_dZ_eq (ℓ : ℕ) (b : Bool) (m : ℕ) (u : H (ℓ + 1 + m) (hdm m)) :
    p411_dZ δ h0 hmono ℓ b m u =
      (cond b (GWMemoir.dtH (ℓ + m) (hdm m)) (GWMemoir.dsH (ℓ + m) (hdm m)))
        (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl u) := by
  cases b <;> rfl

lemma p411_dZ_shH (ℓ : ℕ) (b : Bool) (m : ℕ) (r θ : ℝ) (u : H (ℓ + 1 + m) (hdm m)) :
    p411_dZ δ h0 hmono ℓ b m (shH r θ u) = shH r θ (p411_dZ δ h0 hmono ℓ b m u) := by
  rw [p411_dZ_eq, p411_dZ_eq, inclH_shH]
  cases b
  · exact dsH_shH r θ _
  · exact dtH_shH r θ _

lemma p411_dZ_mul_t (ℓ : ℕ) (m : ℕ) {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ)
    (u : H (ℓ + 1 + m) (hdm m)) :
    p411_dZ δ h0 hmono ℓ true m (mulHL χ (hχ (ℓ + 1 + m)) u) =
      mulHL χ (hχ (ℓ + m)) (p411_dZ δ h0 hmono ℓ true m u) := by
  rw [p411_dZ_eq, p411_dZ_eq]
  change GWMemoir.dtH (ℓ + m) (hdm m) _ = _
  rw [inclH_mulHL _ _ (hχ _) (hχ (ℓ + m + 1)), NeckNeg.dtH_mulHL (hχ _) (hχ _)]
  rfl

lemma p411_dZ_mul_s (ℓ : ℕ) (m : ℕ) {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ)
    (hχ' : ∀ n, Mult n (deriv χ)) (u : H (ℓ + 1 + m) (hdm m)) :
    p411_dZ δ h0 hmono ℓ false m (mulHL χ (hχ (ℓ + 1 + m)) u) =
      mulHL (deriv χ) (hχ' (ℓ + m)) (p411_low δ h0 hmono ℓ m u) +
        mulHL χ (hχ (ℓ + m)) (p411_dZ δ h0 hmono ℓ false m u) := by
  rw [p411_dZ_eq, p411_dZ_eq]
  change GWMemoir.dsH (ℓ + m) (hdm m) _ = _
  rw [inclH_mulHL _ _ (hχ _) (hχ (ℓ + m + 1)), NeckNeg.dsH_mulHL (hχ _) (hχ _) (hχ' _)]
  exact congrArg (· + _) (congrArg _ (valCLM_injective rfl))

lemma p411_dZ_toH_s (ℓ : ℕ) (m : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    p411_dZ δ h0 hmono ℓ false m (toH (ℓ + 1 + m) (hdm m) hφ) = toH (ℓ + m) (hdm m) hφ.ds := by
  rw [p411_dZ_eq, GWMemoir.inclH_toH]
  exact GWMemoir.dsH_toH hφ

lemma p411_dZ_toH_t (ℓ : ℕ) (m : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    p411_dZ δ h0 hmono ℓ true m (toH (ℓ + 1 + m) (hdm m) hφ) = toH (ℓ + m) (hdm m) hφ.dt := by
  rw [p411_dZ_eq, GWMemoir.inclH_toH]
  exact GWMemoir.dtH_toH hφ

variable {d : ℝ} {hd : 0 ≤ d} {n : ℕ}

lemma p411_mulHL_mulHL {f g : ℝ → ℝ} (hf : Mult n f) (hg : Mult n g)
    (hfg : Mult n fun s => f s * g s) (u : H n hd) :
    mulHL f hf (mulHL g hg u) = mulHL (fun s => f s * g s) hfg u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_mulHL f hf (mulHL g hg u), val_mulHL g hg u,
    val_mulHL (fun s => f s * g s) hfg u] with x h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

end Tool

/-! ## 2. The multipliers -/

section Mul

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ)
include hβ

lemma p411_hasCompactSupport_dβa : HasCompactSupport (dβa β R) :=
  HasCompactSupport.intro isCompact_Icc fun _ hs => dβa_eq_zero hβ hs

lemma p411_mdβ (n : ℕ) : Mult n (dβa β R) :=
  mult_of_hasCompactSupport (contDiff_dβa hβ) (p411_hasCompactSupport_dβa hβ R) n

lemma p411_mndβ (n : ℕ) : Mult n fun s => -dβa β R s :=
  mult_of_hasCompactSupport (contDiff_dβa hβ).neg (p411_hasCompactSupport_dβa hβ R).neg n

lemma p411_deriv_β : deriv (fun s => βa β R s) = dβa β R := rfl

lemma p411_deriv_one_sub : deriv (fun s => 1 - βa β R s) = fun s => -dβa β R s := by
  funext s
  rw [deriv_const_sub]; rfl

lemma p411_deriv_sub_one : deriv (fun s => βa β R s - 1) = dβa β R := by
  funext s
  rw [deriv_sub_const]; rfl

lemma p411_mdβ' (n : ℕ) : Mult n (deriv fun s => βa β R s) := p411_mdβ hβ R n

lemma p411_m1β' (n : ℕ) : Mult n (deriv fun s => 1 - βa β R s) := by
  rw [p411_deriv_one_sub hβ R]; exact p411_mndβ hβ R n

lemma p411_mβ1' (n : ℕ) : Mult n (deriv fun s => βa β R s - 1) := by
  rw [p411_deriv_sub_one hβ R]; exact p411_mdβ hβ R n


end Mul

/-! ## 3. The identities on representatives -/

section Ident

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "Hm" => H (3 + m) (δ_nonneg δ h0 hmono m)
local notation "QZ2" => qZo 2 δ h0 hmono (R := R) m

/-- `∂_s` (`b = false`) or `∂_t` (`b = true`) as a map `H^{3+m,δ_m} → H^{2+m,δ_m}`. -/
abbrev p411_d3 (b : Bool) : H (3 + m) (hdm m) →L[ℝ] H (2 + m) (hdm m) := p411_dZ δ h0 hmono 2 b m

lemma p411_dFin_qZ (b : Bool) (w : Hm) :
    p411_dFin δ h0 hmono 2 R b m (qZ δ h0 hmono (R := R) m w) = QZ2 (p411_d3 δ h0 hmono m b w) := rfl

lemma p411_dE_q (b : Bool) (c : ℝ) (u v : Hm) :
    p411_dE δ h0 hmono b m (c, qP δ h0 hmono m u, qN δ h0 hmono m v) =
      (qPo 2 δ h0 hmono m (p411_d3 δ h0 hmono m b u), qNo 2 δ h0 hmono m (p411_d3 δ h0 hmono m b v)) :=
  rfl

/-- The glued map on representatives. -/
lemma p411_glue_rep (c : ℝ) (u v : Hm) :
    (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1 =
      qZ δ h0 hmono (R := R) m (c • toH (3 + m) (hdm m) (isTest_chiZ R) +
        mulHL _ (m1 hβ R (3 + m)) u + mulHL _ (m2 hβ R (3 + m)) (shH R ϑ v)) := by
  simp only [map_add, map_smul]; rfl

/-- The anti-glued map on representatives: `(c', w)` with `c' = ½([u]_{R/2} + [v]_{-R/2})`,
`w = (β_a - 1) u + β_a τ v`. -/
lemma p411_anti_rep (c : ℝ) (u v : Hm) :
    (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).2 =
      ((1 / 2 : ℝ) * trH (hm3 m) (R / 2) u + (1 / 2 : ℝ) * trH (hm3 m) (-(R / 2)) v,
        mulHL _ (m5 hβ R (3 + m)) u + mulHL _ (m1 hβ R (3 + m)) (shH R ϑ v)) := rfl

/-- The hat gluing of `∂η` on representatives. -/
lemma p411_hatGlue_rep (b : Bool) (c : ℝ) (u v : Hm) :
    PhiHat 2 δ h0 hmono hβ hR2 ϑ m (p411_dE δ h0 hmono b m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)) =
      (QZ2 (mulHL _ (m1 hβ R (2 + m)) (p411_d3 δ h0 hmono m b u) +
          mulHL _ (m2 hβ R (2 + m)) (shH R ϑ (p411_d3 δ h0 hmono m b v))),
        mulHL _ (m5 hβ R (2 + m)) (p411_d3 δ h0 hmono m b u) +
          mulHL _ (m1 hβ R (2 + m)) (shH R ϑ (p411_d3 δ h0 hmono m b v))) := by
  refine Prod.ext ?_ ?_
  · change QZ2 _ + QZ2 _ = _
    rw [map_add]; rfl
  · rfl

/-- The inclusion `H^{3+m,δ_m} → H^{2+m,δ_m}`. -/
abbrev p411_lo : H (3 + m) (hdm m) →L[ℝ] H (2 + m) (hdm m) := p411_low δ h0 hmono 2 m

lemma p411_dZ3_mul_t {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (u : Hm) :
    p411_d3 δ h0 hmono m true (mulHL χ (hχ (3 + m)) u) =
      mulHL χ (hχ (2 + m)) (p411_d3 δ h0 hmono m true u) :=
  p411_dZ_mul_t 2 m hχ u

lemma p411_dZ3_mul_s {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (hχ' : ∀ n, Mult n (deriv χ)) (u : Hm) :
    p411_d3 δ h0 hmono m false (mulHL χ (hχ (3 + m)) u) =
      mulHL (deriv χ) (hχ' (2 + m)) (p411_lo δ h0 hmono m u) +
        mulHL χ (hχ (2 + m)) (p411_d3 δ h0 hmono m false u) :=
  p411_dZ_mul_s 2 m hχ hχ' u

lemma p411_dZ3_shH (b : Bool) (r θ : ℝ) (u : Hm) :
    p411_d3 δ h0 hmono m b (shH r θ u) = shH r θ (p411_d3 δ h0 hmono m b u) :=
  p411_dZ_shH 2 b m r θ u

lemma p411_low_shH (r θ : ℝ) (u : Hm) :
    p411_lo δ h0 hmono m (shH r θ u) = shH r θ (p411_lo δ h0 hmono m u) :=
  inclH_shH _ _ r θ u

lemma p411_dZ_chiZ_t :
    p411_d3 δ h0 hmono m true (toH (3 + m) (hdm m) (isTest_chiZ R)) = 0 := by
  rw [show p411_d3 δ h0 hmono m true (toH (3 + m) (hdm m) (isTest_chiZ R)) =
    toH (2 + m) (hdm m) (isTest_chiZ R).dt from p411_dZ_toH_t 2 m _]
  have e : Dt (fun x : ℝ × ℝ => chiZ R x.1) = 0 :=
    Dt_fst ((chiZ_spec R).1.differentiable (by simp))
  have : valCLM (2 + m) (hdm m) (toH (2 + m) (hdm m) (isTest_chiZ R).dt) = 0 := by
    apply Lp.ext
    filter_upwards [val_toH (m := 2 + m) (hδ := hdm m) (isTest_chiZ R).dt,
      Lp.coeFn_zero ℝ 2 cyl] with x h1 h2
    rw [h1, e, h2]
  exact valCLM_injective (this.trans (map_zero _).symm)

lemma p411_qZ_dZ_chiZ_s :
    QZ2 (p411_d3 δ h0 hmono m false (toH (3 + m) (hdm m) (isTest_chiZ R))) = 0 := by
  rw [show p411_d3 δ h0 hmono m false (toH (3 + m) (hdm m) (isTest_chiZ R)) =
    toH (2 + m) (hdm m) (isTest_chiZ R).ds from p411_dZ_toH_s 2 m _]
  refine (Submodule.Quotient.mk_eq_zero _).2 (memLo.2 ?_)
  have e : Ds (fun x : ℝ × ℝ => chiZ R x.1) = fun x => deriv (chiZ R) x.1 :=
    Ds_fst ((chiZ_spec R).1.differentiable (by simp))
  filter_upwards [val_toH (m := 2 + m) (hδ := hdm m) (isTest_chiZ R).ds] with x h1 hx
  rw [h1, e]
  have hev : chiZ R =ᶠ[𝓝 x.1] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact chiZ_one ⟨hy.1.le, hy.2.le⟩
  simp only [hev.deriv_eq, deriv_const]

/-- **`∂_t(⊕_a η) = ⊕̂_a(∂_t η)`.** -/
theorem p411_glue_dt (c : ℝ) (u v : Hm) :
    p411_dFin δ h0 hmono 2 R true m
        (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1 =
      (PhiHat 2 δ h0 hmono hβ hR2 ϑ m
        (p411_dE δ h0 hmono true m (c, qP δ h0 hmono m u, qN δ h0 hmono m v))).1 := by
  rw [p411_glue_rep, p411_hatGlue_rep, p411_dFin_qZ]
  simp only [map_add, map_smul, p411_dZ_chiZ_t, smul_zero, zero_add,
    p411_dZ3_mul_t δ h0 hmono m (m1 hβ R), p411_dZ3_mul_t δ h0 hmono m (m2 hβ R), p411_dZ3_shH δ h0 hmono m]
  rfl

/-- **`∂_t(⊖_a η) = ⊖̂_a(∂_t η)`.** -/
theorem p411_anti_dt (c : ℝ) (u v : Hm) :
    p411_dCylC δ h0 hmono hβ R true m
        (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).2 =
      (PhiHat 2 δ h0 hmono hβ hR2 ϑ m
        (p411_dE δ h0 hmono true m (c, qP δ h0 hmono m u, qN δ h0 hmono m v))).2 := by
  rw [p411_anti_rep, p411_hatGlue_rep]
  change p411_d3 δ h0 hmono m true (_ + _) = _
  simp only [map_add, p411_dZ3_mul_t δ h0 hmono m (m5 hβ R), p411_dZ3_mul_t δ h0 hmono m (m1 hβ R), p411_dZ3_shH δ h0 hmono m]

/-- The extra term `β_a'(u - τv)` of `∂_s(⊕_a η)` (Memoir p. 161). -/
def p411_eZ (u v : Hm) : H (2 + m) (hdm m) :=
  mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (p411_lo δ h0 hmono m u) -
    mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (shH R ϑ (p411_lo δ h0 hmono m v))

/-- The extra term `β_a'(u + τv) - 2c'β_a'` of `∂_s(⊖_a η)`. -/
def p411_eC (c' : ℝ) (u v : Hm) : (scCylOff 2 δ h0 hmono) m :=
  mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (p411_lo δ h0 hmono m u) +
    mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (shH R ϑ (p411_lo δ h0 hmono m v)) +
    c' • ((-2 : ℝ) • toH (2 + m) (hdm m) (p411_isTest_dβa hβ R))

/-- **`∂_s(⊕_a η) = ⊕̂_a(∂_s η) + [β_a'(u - τv)]_{Z_a}`** (Memoir p. 161). -/
theorem p411_glue_ds (c : ℝ) (u v : Hm) :
    p411_dFin δ h0 hmono 2 R false m
        (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).1 =
      (PhiHat 2 δ h0 hmono hβ hR2 ϑ m
        (p411_dE δ h0 hmono false m (c, qP δ h0 hmono m u, qN δ h0 hmono m v))).1 +
        QZ2 (p411_eZ δ h0 hmono hβ (R := R) ϑ m u v) := by
  rw [p411_glue_rep, p411_hatGlue_rep, p411_dFin_qZ]
  have e1 := p411_dZ3_mul_s δ h0 hmono m (m1 hβ R) (p411_mdβ' hβ R) u
  have e2 := p411_dZ3_mul_s δ h0 hmono m (m2 hβ R) (p411_m1β' hβ R) (shH R ϑ v)
  have e3 : mulHL (deriv fun s => 1 - βa β R s) (p411_m1β' hβ R (2 + m))
      (p411_lo δ h0 hmono m (shH R ϑ v)) =
      -mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (shH R ϑ (p411_lo δ h0 hmono m v)) := by
    rw [mulHL_congr_fn (p411_deriv_one_sub hβ R) _ (p411_mndβ hβ R (2 + m)),
      mulHL_neg_fn (p411_mdβ hβ R (2 + m)), p411_low_shH]
  have e0 : ∀ w : H (2 + m) (hdm m), mulHL (deriv fun s => βa β R s) (p411_mdβ' hβ R (2 + m)) w =
      mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) w := fun _ => rfl
  simp only [map_add, map_smul, p411_qZ_dZ_chiZ_s, smul_zero, zero_add, e1, e2, e3, e0,
    p411_dZ3_shH δ h0 hmono m, p411_eZ, map_sub, map_neg]
  change _ = QZ2 _ + QZ2 _ + (QZ2 _ - QZ2 _)
  abel

/-- **`∂_s(⊖_a η) = ⊖̂_a(∂_s η) + β_a'(u + τv) - 2c'β_a'`**, `c' = ½([u]_{R/2} + [v]_{-R/2})`. -/
theorem p411_anti_ds (c : ℝ) (u v : Hm) :
    p411_dCylC δ h0 hmono hβ R false m
        (Phi δ h0 hmono hβ hR2 ϑ m (c, qP δ h0 hmono m u, qN δ h0 hmono m v)).2 =
      (PhiHat 2 δ h0 hmono hβ hR2 ϑ m
        (p411_dE δ h0 hmono false m (c, qP δ h0 hmono m u, qN δ h0 hmono m v))).2 +
        (p411_eC δ h0 hmono hβ (R := R) ϑ m ((1 / 2 : ℝ) * trH (hm3 m) (R / 2) u +
          (1 / 2 : ℝ) * trH (hm3 m) (-(R / 2)) v) u v) := by
  rw [p411_anti_rep, p411_hatGlue_rep]
  have e1 := p411_dZ3_mul_s δ h0 hmono m (m5 hβ R) (p411_mβ1' hβ R) u
  have e2 := p411_dZ3_mul_s δ h0 hmono m (m1 hβ R) (p411_mdβ' hβ R) (shH R ϑ v)
  have e3 : mulHL (deriv fun s => βa β R s - 1) (p411_mβ1' hβ R (2 + m))
      (p411_lo δ h0 hmono m u) = mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) (p411_lo δ h0 hmono m u) :=
    mulHL_congr_fn (p411_deriv_sub_one hβ R) _ _ _
  have e0 : ∀ w : H (2 + m) (hdm m), mulHL (deriv fun s => βa β R s) (p411_mdβ' hβ R (2 + m)) w =
      mulHL (dβa β R) (p411_mdβ hβ R (2 + m)) w := fun _ => rfl
  change _ + p411_d3 δ h0 hmono m false (_ + _) = _
  simp only [map_add, e1, e2, e3, e0, p411_dZ3_shH δ h0 hmono m, p411_low_shH, p411_eC, p411_dβH]
  erw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
  dsimp only
  change (_ : H (2 + m) (hdm m)) + ((_ : H (2 + m) (hdm m)) + (_ : H (2 + m) (hdm m)) +
      ((_ : H (2 + m) (hdm m)) + (_ : H (2 + m) (hdm m)))) =
    ((_ : H (2 + m) (hdm m)) + (_ : H (2 + m) (hdm m))) +
      ((_ : H (2 + m) (hdm m)) + (_ : H (2 + m) (hdm m)) + (_ : H (2 + m) (hdm m)))
  ac_rfl

end Ident

end GWMemoir.Neck
