import GWMemoir.IndexOkPert
import GWMemoir.S2BlkSc

/-!
# `TS² ≅ O(2)`: the bundle map onto the quotient of `S² × ℂ²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) at
`u = id : S² → S²`: the bundle `u*TS² = TS²` has Chern number `2`.  The library's line bundle
`O(2)` is `ker P₂ ⊂ S² × ℂ²`, `P₂ = projK 2` the projection onto `ℓ₂(y) = ℂ (1, z²)`,
`z = σ(y)` (`GWMemoir.IndexOkSphere`).  Its quotient coordinate is `π_z(x) = x₁ − z² x₀` in the
chart `σ` and `π'_w(x) = x₀ − w² x₁` in the chart `τ = σ₋₁` (`w = 1/z`), with `π_z = −z² π'_w`;
the tangent coordinate `dσ(v)` of `TS²` changes by `dσ = −z² dτ`.  So

  `Ψ(y) v = (1 − P₂(y)) (0, dσ_y v)`  (`y ≠ e₂`),  `Ψ(e₂) v = (1 − P₂(e₂)) (dτ_{e₂} v, 0)`

is a bundle isomorphism `TS² → ker P₂`, complex linear for `jStd` and `i`, with inverse
`Ψ⁻¹(y) x = (dσ_y)⁻¹ π_{σ(y)}(x)` (and `(dτ_y)⁻¹ π'_{τ(y)}(x)` at `e₂`).

* `s2Psi`, `s2PsiInv`; `s2Psi_eq_tau`, `s2PsiInv_eq_tau`: the `τ`-formulas hold on the whole
  source of `τ` (the two formulas agree off the poles);
* **`P2_s2Psi`**: `Ψ(y) v ∈ ker P₂(y)`;
* **`s2PsiInv_s2Psi`**, **`s2Psi_s2PsiInv`**: `Ψ⁻¹ Ψ = 1` and `Ψ Ψ⁻¹ = 1` on `ker P₂`;
* **`s2Psi_j`**: `Ψ(y)(j_y v) = i Ψ(y) v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Linear maps of `ℂ²` -/

/-- `c ↦ (0, c)`. -/
def s2vR : ℂ →L[ℝ] C2 :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 1 (1 : ℂ) : C2)).restrictScalars ℝ

/-- `c ↦ (c, 0)`. -/
def s2vL : ℂ →L[ℝ] C2 :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ) : C2)).restrictScalars ℝ

lemma s2vR_apply (c : ℂ) : s2vR c = vec2 0 c := by
  rw [vec2_eq]; simp [s2vR]

lemma s2vL_apply (c : ℂ) : s2vL c = vec2 c 0 := by
  rw [vec2_eq]; simp [s2vL]

/-- The quotient coordinate in the chart `σ`: `x ↦ x₁ − z² x₀`. -/
def s2piP (z : ℂ) : C2 →L[ℝ] ℂ :=
  ((EuclideanSpace.proj 1 : C2 →L[ℂ] ℂ) - (z ^ 2) • (EuclideanSpace.proj 0 : C2 →L[ℂ] ℂ)
    ).restrictScalars ℝ

/-- The quotient coordinate in the chart `τ`: `x ↦ x₀ − w² x₁`. -/
def s2piM (w : ℂ) : C2 →L[ℝ] ℂ :=
  ((EuclideanSpace.proj 0 : C2 →L[ℂ] ℂ) - (w ^ 2) • (EuclideanSpace.proj 1 : C2 →L[ℂ] ℂ)
    ).restrictScalars ℝ

lemma s2piP_apply (z : ℂ) (x : C2) : s2piP z x = x 1 - z ^ 2 * x 0 := by
  simp [s2piP]

lemma s2piM_apply (w : ℂ) (x : C2) : s2piM w x = x 0 - w ^ 2 * x 1 := by
  simp [s2piM]

lemma s2piP_smul (z a : ℂ) (x : C2) : s2piP z (a • x) = a * s2piP z x := by
  simp only [s2piP_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma s2piM_smul (w a : ℂ) (x : C2) : s2piM w (a • x) = a * s2piM w x := by
  simp only [s2piM_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma s2piP_eP (z : ℂ) : s2piP z (eP 2 z) = 0 := by simp [s2piP_apply, eP]
lemma s2piM_eM (w : ℂ) : s2piM w (eM 2 w) = 0 := by simp [s2piM_apply, eM]

lemma s2piP_prj (z : ℂ) (x : C2) : s2piP z (prj (eP 2 z) x) = 0 := by
  obtain ⟨a, ha⟩ := prj_eq_smul (eP 2 z) x
  rw [ha, s2piP_smul, s2piP_eP, mul_zero]

lemma s2piM_prj (w : ℂ) (x : C2) : s2piM w (prj (eM 2 w) x) = 0 := by
  obtain ⟨a, ha⟩ := prj_eq_smul (eM 2 w) x
  rw [ha, s2piM_smul, s2piM_eM, mul_zero]

/-- `(1 − prj e) (a • e) = 0`. -/
lemma s2_one_sub_prj_smul {e : C2} (he : e ≠ 0) (a : ℂ) :
    (1 - prj e) (a • e) = 0 := by
  rw [_root_.sub_apply, one_apply_eq_self]
  exact prj_sub_smul_self he a

/-- In the chart `σ`: `(1 − prj eₚ)(0, πx) = x` when `prj eₚ x = 0`. -/
lemma s2_sec_sig (z : ℂ) {x : C2} (hx : prj (eP 2 z) x = 0) :
    (1 - prj (eP 2 z)) (s2vR (s2piP z x)) = x := by
  have h : s2vR (s2piP z x) = x + (-(x 0)) • eP 2 z := by
    apply C2_ext <;> simp [s2vR_apply, s2piP_apply, eP, vec2]
    ring
  rw [h, map_add, s2_one_sub_prj_smul (eP_ne_zero 2 z), add_zero, _root_.sub_apply,
    one_apply_eq_self, hx, sub_zero]

/-- In the chart `τ`: `(1 − prj eₘ)(π'x, 0) = x` when `prj eₘ x = 0`. -/
lemma s2_sec_tau (w : ℂ) {x : C2} (hx : prj (eM 2 w) x = 0) :
    (1 - prj (eM 2 w)) (s2vL (s2piM w x)) = x := by
  have h : s2vL (s2piM w x) = x + (-(x 1)) • eM 2 w := by
    apply C2_ext <;> simp [s2vL_apply, s2piM_apply, eM, vec2]
    ring
  rw [h, map_add, s2_one_sub_prj_smul (eM_ne_zero 2 w), add_zero, _root_.sub_apply,
    one_apply_eq_self, hx, sub_zero]

lemma s2piP_one_sub (z c : ℂ) : s2piP z ((1 - prj (eP 2 z)) (s2vR c)) = c := by
  rw [_root_.sub_apply, one_apply_eq_self, map_sub, s2piP_prj, sub_zero,
    s2piP_apply, s2vR_apply]
  simp [vec2]

lemma s2piM_one_sub (w c : ℂ) : s2piM w ((1 - prj (eM 2 w)) (s2vL c)) = c := by
  rw [_root_.sub_apply, one_apply_eq_self, map_sub, s2piM_prj, sub_zero,
    s2piM_apply, s2vL_apply]
  simp [vec2]

/-! ## 2. The charts -/

/-- The chart `τ = σ₋₁` at `e₂`. -/
abbrev tauC : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num)

lemma pt2_mem_tauC : pt 2 ∈ tauC.source := by
  rw [← holChart_neg_symm_zero]; exact holChart_symm_mem (-1) _ 0

lemma tauC_pt2 : tauC (pt 2) = 0 := by
  rw [← holChart_neg_symm_zero]; exact holChart_holChart_symm (-1) _ 0

lemma tauC_ne_zero {y : S2} (hy : y ∈ tauC.source) (hy2 : y ≠ pt 2) : tauC y ≠ 0 := by
  intro h
  apply hy2
  rw [← tauC.left_inv hy, h]
  exact holChart_neg_symm_zero

lemma tauC_eq_sig_symm {y : S2} (hy : y ∈ tauC.source) (hy2 : y ≠ pt 2) :
    y = sig.symm (tauC y)⁻¹ := by
  conv_lhs => rw [← tauC.left_inv hy]
  exact tau_neg_eq (tauC_ne_zero hy hy2)

lemma sig_eq_tauC_inv {y : S2} (hy : y ∈ tauC.source) (hy2 : y ≠ pt 2) :
    sig y = (tauC y)⁻¹ := by
  conv_lhs => rw [tauC_eq_sig_symm hy hy2]
  exact sig_sig_symm _

lemma DtauS_DsigS' {s : ℝ} (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (v : E2) : DtauS s hs (holChart s hs y) (DsigS s hs y v) = v := by
  have h := DtauS_DsigS s hs (holChart s hs y) v
  rwa [(holChart s hs).left_inv hy] at h

lemma DsigS_DtauS' {s : ℝ} (hs : s ^ 2 = 1) {y : S2} (hy : y ∈ (holChart s hs).source)
    (c : ℂ) : DsigS s hs y (DtauS s hs (holChart s hs y) c) = c := by
  have h := DsigS_DtauS s hs (holChart s hs y) c
  rwa [(holChart s hs).left_inv hy] at h

/-! ## 3. The bundle map -/

/-- `P₂ = projK 2`, the projection onto `ℓ₂`. -/
abbrev P2 (y : S2) : C2 →L[ℝ] C2 := projK 2 y

/-- **`Ψ(y) : T_yS² → ker P₂(y)`**: `(1 − P₂)(0, dσ v)`, and `(1 − P₂)(dτ v, 0)` at `e₂`. -/
def s2Psi (y : S2) : E2 →L[ℝ] C2 :=
  if y = pt 2 then (1 - P2 y) ∘L s2vL ∘L DsigS (-1) (by norm_num) y
  else (1 - P2 y) ∘L s2vR ∘L DsigS 1 (by norm_num) y

/-- **`Ψ⁻¹(y) : ℂ² → T_yS²`**: `(dσ)⁻¹ π_{σ(y)}`, and `(dτ)⁻¹ π'_{τ(y)}` at `e₂`. -/
def s2PsiInv (y : S2) : C2 →L[ℝ] E2 :=
  if y = pt 2 then DtauS (-1) (by norm_num) (tauC y) ∘L s2piM (tauC y)
  else DtauS 1 (by norm_num) (sig y) ∘L s2piP (sig y)

lemma P2_sig {y : S2} (hy : y ≠ pt 2) : P2 y = prj (eP 2 (sig y)) := by
  simp only [P2, projK, if_neg hy]

lemma P2_tau {y : S2} (hy : y ∈ tauC.source) : P2 y = prj (eM 2 (tauC y)) := by
  have h := projK_tau 2 (tauC y)
  rwa [show tauM (tauC y) = y from tauC.left_inv hy] at h

lemma s2Psi_sig {y : S2} (hy : y ≠ pt 2) :
    s2Psi y = (1 - P2 y) ∘L s2vR ∘L DsigS 1 (by norm_num) y := by
  rw [s2Psi, if_neg hy]

lemma s2PsiInv_sig {y : S2} (hy : y ≠ pt 2) :
    s2PsiInv y = DtauS 1 (by norm_num) (sig y) ∘L s2piP (sig y) := by
  rw [s2PsiInv, if_neg hy]

/-- `dτ = −w² dσ` off the poles, `w = τ(y)`. -/
lemma DsigS_neg_eq {y : S2} (hy : y ∈ tauC.source) (hy2 : y ≠ pt 2) (v : E2) :
    DsigS (-1) (by norm_num) y v = -(tauC y) ^ 2 * DsigS 1 (by norm_num) y v := by
  set w := tauC y with hw
  have hw0 : w ≠ 0 := tauC_ne_zero hy hy2
  have hz : sig y = w⁻¹ := sig_eq_tauC_inv hy hy2
  have hsy : y ∈ sig.source := (mem_sig_source_iff y).2 hy2
  have key : DtauS (-1) (by norm_num) w (-w ^ 2 * DsigS 1 (by norm_num) y v) = v := by
    rw [DtauS_neg hw0]
    have : -(w ^ 2)⁻¹ * (-w ^ 2 * DsigS 1 (by norm_num) y v) = DsigS 1 (by norm_num) y v := by
      field_simp
    rw [this]
    have h := DtauS_DsigS' (by norm_num : (1 : ℝ) ^ 2 = 1) hsy v
    rwa [hz] at h
  have h := DsigS_DtauS' (by norm_num : (-1 : ℝ) ^ 2 = 1) hy (-w ^ 2 * DsigS 1 (by norm_num) y v)
  rw [key] at h
  exact h

/-- The `τ`-formula for `Ψ` holds on the whole source of `τ`. -/
lemma s2Psi_tau {y : S2} (hy : y ∈ tauC.source) :
    s2Psi y = (1 - P2 y) ∘L s2vL ∘L DsigS (-1) (by norm_num) y := by
  by_cases hy2 : y = pt 2
  · rw [s2Psi, if_pos hy2]
  rw [s2Psi_sig hy2]
  ext1 v
  set w := tauC y
  have hw0 : w ≠ 0 := tauC_ne_zero hy hy2
  have hz : sig y = w⁻¹ := sig_eq_tauC_inv hy hy2
  simp only [ContinuousLinearMap.comp_apply]
  rw [DsigS_neg_eq hy hy2, P2_sig hy2, hz]
  set a := DsigS 1 (by norm_num) y v
  have h : s2vR a = s2vL (-w ^ 2 * a) + (w ^ 2 * a) • eP 2 w⁻¹ := by
    apply C2_ext <;> simp [s2vR_apply, s2vL_apply, eP, vec2]
    field_simp
  rw [h, map_add, s2_one_sub_prj_smul (eP_ne_zero 2 _), add_zero]

/-- The `τ`-formula for `Ψ⁻¹` holds on the whole source of `τ`. -/
lemma s2PsiInv_tau {y : S2} (hy : y ∈ tauC.source) :
    s2PsiInv y = DtauS (-1) (by norm_num) (tauC y) ∘L s2piM (tauC y) := by
  by_cases hy2 : y = pt 2
  · rw [s2PsiInv, if_pos hy2]
  rw [s2PsiInv_sig hy2]
  ext1 x
  set w := tauC y
  have hw0 : w ≠ 0 := tauC_ne_zero hy hy2
  have hz : sig y = w⁻¹ := sig_eq_tauC_inv hy hy2
  simp only [ContinuousLinearMap.comp_apply]
  rw [DtauS_neg hw0, hz]
  congr 1
  rw [s2piP_apply, s2piM_apply]
  field_simp
  ring

/-! ## 4. The identities -/

/-- **`Ψ(y) v` lies in `ker P₂(y)`.** -/
theorem P2_s2Psi (y : S2) (v : E2) : P2 y (s2Psi y v) = 0 := by
  have h : ∀ x, P2 y ((1 - P2 y) x) = 0 := fun x => by
    rw [_root_.sub_apply, one_apply_eq_self, map_sub, P2,
      projK_idem, sub_self]
  unfold s2Psi
  split_ifs <;> exact h _

/-- **`Ψ⁻¹ Ψ = 1`.** -/
theorem s2PsiInv_s2Psi (y : S2) (v : E2) : s2PsiInv y (s2Psi y v) = v := by
  by_cases hy2 : y = pt 2
  · have hy : y ∈ tauC.source := hy2 ▸ pt2_mem_tauC
    rw [s2PsiInv_tau hy, s2Psi_tau hy, P2_tau hy]
    simp only [ContinuousLinearMap.comp_apply]
    rw [s2piM_one_sub]
    exact DtauS_DsigS' _ hy v
  · rw [s2PsiInv_sig hy2, s2Psi_sig hy2, P2_sig hy2]
    simp only [ContinuousLinearMap.comp_apply]
    rw [s2piP_one_sub]
    exact DtauS_DsigS' _ ((mem_sig_source_iff y).2 hy2) v

/-- **`Ψ Ψ⁻¹ = 1` on `ker P₂`.** -/
theorem s2Psi_s2PsiInv (y : S2) {x : C2} (hx : P2 y x = 0) : s2Psi y (s2PsiInv y x) = x := by
  by_cases hy2 : y = pt 2
  · have hy : y ∈ tauC.source := hy2 ▸ pt2_mem_tauC
    rw [s2PsiInv_tau hy, s2Psi_tau hy, P2_tau hy]
    rw [P2_tau hy] at hx
    simp only [ContinuousLinearMap.comp_apply]
    have e : DsigS (-1) (by norm_num) y (DtauS (-1) (by norm_num) (tauC y) (s2piM (tauC y) x)) =
        s2piM (tauC y) x := DsigS_DtauS' _ hy _
    rw [e]
    exact s2_sec_tau _ hx
  · rw [s2PsiInv_sig hy2, s2Psi_sig hy2, P2_sig hy2]
    rw [P2_sig hy2] at hx
    simp only [ContinuousLinearMap.comp_apply]
    have e : DsigS 1 (by norm_num) y (DtauS 1 (by norm_num) (sig y) (s2piP (sig y) x)) =
        s2piP (sig y) x := DsigS_DtauS' _ ((mem_sig_source_iff y).2 hy2) _
    rw [e]
    exact s2_sec_sig _ hx

lemma s2vR_smul (a c : ℂ) : s2vR (a * c) = a • s2vR c := by
  simp only [s2vR_apply]; apply C2_ext <;> simp [vec2]

lemma s2vL_smul (a c : ℂ) : s2vL (a * c) = a • s2vL c := by
  simp only [s2vL_apply]; apply C2_ext <;> simp [vec2]

lemma one_sub_P2_smul (y : S2) (a : ℂ) (x : C2) :
    (1 - P2 y) (a • x) = a • (1 - P2 y) x := by
  simp only [_root_.sub_apply, one_apply_eq_self, P2, projK_smul,
    smul_sub]

/-- **`Ψ` is complex linear**: `Ψ(y)(j_y v) = i Ψ(y) v`. -/
theorem s2Psi_j (y : S2) (v : E2) : s2Psi y (jStdMap y v) = Complex.I • s2Psi y v := by
  by_cases hy2 : y = pt 2
  · have hy : y ∈ tauC.source := hy2 ▸ pt2_mem_tauC
    rw [s2Psi_tau hy]
    simp only [ContinuousLinearMap.comp_apply]
    rw [DsigS_j (-1) _ y hy, s2vL_smul, one_sub_P2_smul]
  · rw [s2Psi_sig hy2]
    simp only [ContinuousLinearMap.comp_apply]
    rw [DsigS_j 1 _ y ((mem_sig_source_iff y).2 hy2), s2vR_smul, one_sub_P2_smul]

end GWMemoir
