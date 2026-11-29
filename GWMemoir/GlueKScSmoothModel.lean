import GWMemoir.GlueKScSmoothTerms

/-!
# The node pair of `K_a η` as the sum of the twelve terms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116).

* `gk_val_fst`, `gk_val_snd`: the values of `ξ⁺ = ½(…)` and of `ξ⁻ = τ_{-R,-ϑ}(τξ⁻)` are the sums
  of the values of the six terms of their side (`glKP_conj`, `glKN_conj`, the circle average
  through its two kernels, `∂_s` through `dsZ`).
* `gkSide_eq_nodePair`: for `0 < |a| < 1/2`, the twelve families at `a` give the node pair of
  `K_a η`, coordinate `k`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal Manifold

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

section Aux

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma shLp_neg_shLp (c : ℝ) (f : Lp ℝ 2 cyl) : shLp (-c) 0 (shLp c 0 f) = f := by
  have := shLp_shLp c 0 f; rwa [neg_zero] at this

/-- `u(c - s, ϑ - t)` reflected again: a shift. -/
lemma reflH_reflH_eq_shH (c c' ϑ ϑ' : ℝ) (w : H m hd) :
    reflH c ϑ (reflH c' ϑ' w) = shH (c - c') (ϑ - ϑ') w := by
  rw [reflH_eq_shH c' ϑ', reflH_comp_shH, reflH_eq_shH, reflH_reflH]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `∂_s` through `dsZ` on level `0`. -/
lemma dvCLM_dsZ (u : H (3 + 0) (δ_nonneg δ h0 hmono 0)) :
    dvCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (p10 (hm3 0)) u =
      valCLM (2 + 0) (δ_nonneg δ h0 hmono 0) (dsZ δ h0 hmono 2 0 u) := by
  apply Lp.ext
  filter_upwards [coeFn_dvCLM (p10 (hm3 0)) u,
    GWMemoir.coeFn_dsH (inclH (δ_nonneg δ h0 hmono 0) (δ_nonneg δ h0 hmono 0)
      (le_of_eq (by omega : 2 + 0 + 1 = 2 + 1 + 0)) le_rfl u)] with x h1 h2
  rw [h1]
  exact h2.symm

/-- The value of a multiplication term. -/
lemma val_stK_mul {β : ℝ → ℝ} (hβ : IsCutoff β) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (u : H m hd) :
    valCLM m hd (stK (gkMul hβ hF) α γ m hd c u) =
      shLp (α c).1 (α c).2 (mulχ (kq β 0 F) (mult_kq hβ hF m)
        (shLp (γ c).1 (γ c).2 (valCLM m hd u))) := rfl

/-- The value of a rank-one term. -/
lemma val_stK_rk {K : ℝ × ℝ → ℝ} (hK : MemLp K 2 cyl) {χ : ℝ × ℝ → ℝ} (hχ : IsTest χ)
    (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (u : H m hd) :
    valCLM m hd (stK (rkMidK K hK hχ) α γ m hd c u) =
      pairing K hK (shLp (γ c).1 (γ c).2 (valCLM m hd u)) •
        shLp (α c).1 (α c).2 (valCLM m hd (toH m hd hχ)) := by
  simp only [stK, ContinuousLinearMap.comp_apply, rkMidK_P, map_smul]
  rfl

end Aux

end GWMemoir.Neck

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL trH kq stdCutoff isCutoff_stdCutoff Zs stK lA lB lC lD
  gkMul gkRk1 gkRk2 gkK1 gkK2 memLp_gkK1 memLp_gkK2 dsZ shLp val_stK_mul val_stK_rk dvCLM_dsZ
  dvCLM_shH)

section Val

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn)
  (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0)

local notation "hd0" => Neck.δ_nonneg δ h0 hmono 0
local notation "hd1" => Neck.δ_nonneg δ h0 hmono 1
local notation "PP" => neckWL δ h0 hmono 0 (jx, k) v
local notation "QQ" => reflH 0 0 (neckWL δ h0 hmono 0 (jy, k) v)

/-- `[τ_{-R/2} r⁺]_0` and `[τ_{-R/2} τr⁻]_0` through the two kernels. -/
lemma glC0_eq : glC0 δ h0 hmono R ϑ jx jy 0 k v =
    (1 / 2 : ℝ) * (pairing gkK1 memLp_gkK1 (shLp (-(R / 2)) 0
        (valCLM (2 + 0) hd0 (dsZ δ h0 hmono 2 0 PP))) +
      pairing gkK2 memLp_gkK2 (shLp (-(R / 2)) 0 (valCLM (3 + 0) hd0 PP)) +
      (pairing gkK1 memLp_gkK1 (shLp (R / 2) ϑ (valCLM (2 + 0) hd0 (dsZ δ h0 hmono 2 0 QQ))) +
      pairing gkK2 memLp_gkK2 (shLp (R / 2) ϑ (valCLM (3 + 0) hd0 QQ)))) := by
  simp only [glC0, glSP, glSN, trH, add_apply, ContinuousLinearMap.comp_apply,
    dvCLM_shH, ← dvCLM_dsZ, neg_zero]
  rfl

lemma val_glSP : valCLM (3 + 0) hd0 (glSP δ h0 hmono R jx 0 k v) =
    shLp (-(R / 2)) 0 (valCLM (3 + 0) hd0 PP) := by
  simp only [glSP, neg_zero]; rfl

lemma val_glSN : valCLM (3 + 0) hd0 (glSN δ h0 hmono R ϑ jy 0 k v) =
    shLp (R / 2) ϑ (valCLM (3 + 0) hd0 QQ) := rfl

lemma val_shH_glMulW0 (c : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (u : H (3 + 0) hd0) : valCLM (3 + 0) hd1 (shH c 0 (glMulW0 δ h0 hmono hβ 0 F hF u)) =
      shLp c 0 (mulχ (kq β 0 F) (Neck.mult_kq hβ hF (3 + 0)) (valCLM (3 + 0) hd0 u)) := rfl

lemma val_shH_glMulW0' (c c' : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (u : H (3 + 0) hd0) : valCLM (3 + 0) hd1 (shH c c' (glMulW0 δ h0 hmono hβ 0 F hF u)) =
      shLp c c' (mulχ (kq β 0 F) (Neck.mult_kq hβ hF (3 + 0)) (valCLM (3 + 0) hd0 u)) := rfl

lemma val_shH_glTestW0 (c c' : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    valCLM (3 + 0) hd1 (shH c c' (glTestW0 δ h0 hmono hβ 0 F hF)) =
      shLp c c' (valCLM (2 + 0) hd0 (toH (2 + 0) hd0 (Neck.isTest_kq (R := 0) hβ hF))) :=
  congrArg (shLp c c') (val_toH_eq _)

/-- **The value of `ξ⁺`**: the six terms of the side `0`. -/
theorem gk_val_fst : valCLM (3 + 0) hd1 (glKP δ h0 hmono hβ R ϑ jx jy 0 k v) =
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG1) lA lB (3 + 0) hd0 (R, ϑ) PP) +
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG2) lA lC (3 + 0) hd0 (R, ϑ) QQ) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_F4) lA lB (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 PP)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_F4) lA lB (3 + 0) hd0 (R, ϑ) PP) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_F4) lA lC (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 QQ)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_F4) lA lC (3 + 0) hd0 (R, ϑ) QQ) := by
  rw [glKP_conj]
  simp only [map_add, map_smul]
  rw [glC0_eq, val_shH_glMulW0, val_shH_glMulW0, val_shH_glTestW0, val_stK_mul, val_stK_mul]
  unfold gkRk1 gkRk2
  have hχ := Neck.isTest_kq (R := 0) hβ Neck.contDiff_F4
  rw [val_stK_rk memLp_gkK1 hχ lA lB (R, ϑ) (dsZ δ h0 hmono 2 0 PP),
    val_stK_rk memLp_gkK2 hχ lA lB (R, ϑ) PP,
    val_stK_rk memLp_gkK1 hχ lA lC (R, ϑ) (dsZ δ h0 hmono 2 0 QQ),
    val_stK_rk memLp_gkK2 hχ lA lC (R, ϑ) QQ, val_toH_eq (k := 3 + 0) (he := hd0)]
  simp only [Neck.lA_apply, Neck.lB_apply, Neck.lC_apply]
  rw [val_glSP, val_glSN]
  module

/-- **The value of `ξ⁻ = τ_{-R,-ϑ}(τξ⁻)`**: the six terms of the side `1`. -/
theorem gk_val_snd : valCLM (3 + 0) hd1 (shH (-R) (-ϑ) (glKN δ h0 hmono hβ R ϑ jx jy 0 k v)) =
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG4) lD lB (3 + 0) hd0 (R, ϑ) PP) +
    valCLM (3 + 0) hd0 (stK (gkMul hβ Neck.contDiff_kG1) lD lC (3 + 0) hd0 (R, ϑ) QQ) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_kG6) lD lB (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 PP)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_kG6) lD lB (3 + 0) hd0 (R, ϑ) PP) +
    (1 / 2 : ℝ) • valCLM (2 + 0) hd0 (stK (gkRk1 hβ Neck.contDiff_kG6) lD lC (2 + 0) hd0 (R, ϑ)
      (dsZ δ h0 hmono 2 0 QQ)) +
    (1 / 2 : ℝ) • valCLM (3 + 0) hd0 (stK (gkRk2 hβ Neck.contDiff_kG6) lD lC (3 + 0) hd0 (R, ϑ) QQ) := by
  have hsh : ∀ X : H (3 + 0) hd1, shH (-R) (-ϑ) (shH (R / 2) 0 X) = shH (-(R / 2)) (-ϑ) X :=
    fun X => by rw [Neck.shH_comp_shH]; exact Neck.shH_congr (by ring) (by ring) X
  rw [glKN_conj]
  simp only [map_add, map_smul, hsh]
  rw [glC0_eq, val_shH_glMulW0', val_shH_glMulW0', val_shH_glTestW0, val_stK_mul, val_stK_mul]
  unfold gkRk1 gkRk2
  have hχ := Neck.isTest_kq (R := 0) hβ Neck.contDiff_kG6
  rw [val_stK_rk memLp_gkK1 hχ lD lB (R, ϑ) (dsZ δ h0 hmono 2 0 PP),
    val_stK_rk memLp_gkK2 hχ lD lB (R, ϑ) PP,
    val_stK_rk memLp_gkK1 hχ lD lC (R, ϑ) (dsZ δ h0 hmono 2 0 QQ),
    val_stK_rk memLp_gkK2 hχ lD lC (R, ϑ) QQ, val_toH_eq (k := 3 + 0) (he := hd0)]
  simp only [Neck.lD_apply, Neck.lB_apply, Neck.lC_apply]
  rw [val_glSP, val_glSN]
  module

end Val

end GWMemoir
