import GWMemoir.IndexOkLine
import GWMemoir.IndexOkProj
import GWMemoir.NodeSecSmooth

/-!
# The index of `∂̄` on the line bundles `O(k)` over the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101):
the index of the linearized Cauchy–Riemann operator is `n(2 − 2g) + 2c₁`; here `n = 1`, `g = 0`
and the bundle is the line bundle `O(k)`, `k ≥ 0`, of Chern number `k`: the index is `2 + 2k`.

## The bundle

On `ℂ²` with the constant complex structure `i` (`jC2`), `projK k y` is the orthogonal projection
onto the line `ℓ_k(y) = ℂ (1, zᵏ)`, `z = σ(y)`, and onto `ℂ (wᵏ, 1)` at `y = e₂` (`w = 0`).  It is
a holomorphic projection field (`isHoloProj_projK`), so `ℓ_k` is a holomorphic subbundle of
`S² × ℂ²`; its transition function is `z⁻ᵏ` (`GWMemoir.eM_inv`), so `ℓ_k ≅ O(−k)`, and the quotient
`S² × ℂ² / ℓ_k ≅ ℓ_k^⊥ = ker projK` has transition function `zᵏ` (`GWMemoir.piP_clutch`): it is
`O(k)`.  The operator `D_k = (1 − P) ∂̄` of `GWMemoir.IndexOkProj` on sections of `ker P` is the
Cauchy–Riemann operator of `O(k)` (the holomorphic structure of the quotient).

## The kernel

`xiK k c`, for `c ∈ ℂ^{k+1}`, is the section of `ker P` which is `(1 − P)(0, p(z))` in the
chart `σ`, `p(z) = ∑ cⱼ zʲ`, and `(1 − P)(−q(w), 0)` in the chart at `e₂`, `q(w) = wᵏ p(1/w)`.
It lies in the kernel of `D_k` (`okOp_xiSecK`).  Conversely, for `ξ` in the kernel, the quotient
coordinate `z ↦ ξ(σ⁻¹ z)₁ − zᵏ ξ(σ⁻¹ z)₀` is entire and of growth `O(|z|ᵏ)` (`ξ` is bounded), so
it is a polynomial of degree `≤ k` (`GWMemoir.liouville_poly`), and `ξ = xiK k c`
(`eq_xiK_of_holo`, `exists_xiKer`).  So the kernel is `ℂ^{k+1}` (`kerOkEquiv`).

## Main results

* **`okOp_index`**: for every `k : ℕ`, every atlas and gluing data, and weights `0 < δ₀`, `D_k` is
  sc-Fredholm of index `2 + 2k`, onto on every level, and every level map
  `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index `2 + 2k`.
* `okOp_index_witness`: the hypotheses are satisfiable (an atlas, gluing data, `δ_n = n + 1`).
* `okOp_index_two`: `k = 2`, the line bundle `O(2) ≅ TS²`: index `6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `ℂ²` with the complex structure `i` -/

/-- Multiplication by `i` on `ℂ²`. -/
def J0C : C2 →L[ℝ] C2 := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ

@[simp] lemma J0C_apply (x : C2) : J0C x = Complex.I • x := rfl

/-- The constant complex structure `i` on `Q = ℂ²`. -/
def jC2 : AlmostComplexStructure C2 C2 where
  J _ := J0C
  sq _ := by ext1 x; simp [smul_smul]
  smooth x₀ := by rw [inTangentCoordinates_model_space]; exact contMDiffAt_const

/-! ## 2. The charts -/

/-- The chart at `e₂`, `w ↦ σ₋₁⁻¹(w)`. -/
abbrev tauM : ℂ → S2 := (holChart (-1) (by norm_num : (-1 : ℝ) ^ 2 = 1)).symm

lemma tauM_zero : tauM 0 = pt 2 := holChart_neg_symm_zero

lemma tauM_ne {w : ℂ} (hw : w ≠ 0) : tauM w = sig.symm w⁻¹ := tau_neg_eq hw

lemma sig_symm_ne (z : ℂ) : sig.symm z ≠ pt 2 := (mem_sig_source_iff _).1 (sig_symm_mem z)

/-- The derivative of a map of the sphere in a holomorphic chart. -/
lemma iok_mfderiv_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}
    (hs : s ^ 2 = 1) {f : S2 → F} {g : ℂ → F} (z : ℂ)
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f ((holChart s hs).symm z))
    (hcomp : f ∘ (holChart s hs).symm = g) (c : ℂ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) f ((holChart s hs).symm z) (DtauS s hs z c) = fderiv ℝ g z c := by
  have h := mfderiv_comp z hf (mdifferentiable_holChart_symm s hs z)
  rw [hcomp, mfderiv_eq_fderiv] at h
  exact (congrArg (fun L => L c) h).symm

/-- `∂̄ξ` in a holomorphic chart: `½ (dF(c) + i dF(ic))`, `F = ξ ∘ σ_s⁻¹`. -/
lemma iok_projF_chart {ξ : S2 → C2} (hξ : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, C2) ξ) {s : ℝ}
    (hs : s ^ 2 = 1) {F : ℂ → C2} (hcomp : ξ ∘ (holChart s hs).symm = F) (z c : ℂ) :
    projF (X := sphere3) J0C (dForm (X := sphere3) ξ) ((holChart s hs).symm z) (DtauS s hs z c) =
      (1 / 2 : ℝ) • (fderiv ℝ F z c + Complex.I • fderiv ℝ F z (Complex.I * c)) := by
  have hj : sphere3.j.J ((holChart s hs).symm z) (DtauS s hs z c) =
      DtauS s hs z (Complex.I * c) := (DtauS_I s hs z c).symm
  change (1 / 2 : ℝ) • (dForm (X := sphere3) ξ _ (DtauS s hs z c) +
    J0C (dForm (X := sphere3) ξ _ (sphere3.j.J _ (DtauS s hs z c)))) = _
  have hD : ∀ c', dForm (X := sphere3) ξ ((holChart s hs).symm z) (DtauS s hs z c') =
      fderiv ℝ F z c' := fun c' => iok_mfderiv_chart hs z (hξ _) hcomp c'
  rw [hj, hD, hD, J0C_apply]

/-! ## 3. The holomorphic projection field `projK` -/

variable (k : ℕ)

/-- **The projection onto `ℓ_k`**: onto `ℂ (1, zᵏ)` at `σ⁻¹(z)`, onto `ℂ (0ᵏ, 1)` at `e₂`. -/
def projK (y : S2) : C2 →L[ℝ] C2 := if y = pt 2 then prj (eM k 0) else prj (eP k (sig y))

lemma projK_sig (z : ℂ) : projK k (sig.symm z) = prj (eP k z) := by
  rw [projK, if_neg (sig_symm_ne z), sig_sig_symm]

lemma prj_eM_eq {w : ℂ} (hw : w ≠ 0) : prj (eM k w) = prj (eP k w⁻¹) := by
  have h := eM_inv k (inv_ne_zero hw)
  rw [inv_inv] at h
  rw [h, prj_smul_left _ (pow_ne_zero _ hw)]

lemma projK_tau (w : ℂ) : projK k (tauM w) = prj (eM k w) := by
  by_cases hw : w = 0
  · subst hw; rw [projK, tauM_zero, if_pos rfl]
  · rw [tauM_ne hw, projK_sig, prj_eM_eq k hw]

lemma projK_idem (y : S2) (x : C2) : projK k y (projK k y x) = projK k y x := by
  unfold projK
  split_ifs
  · exact prj_idem (eM_ne_zero k 0) x
  · exact prj_idem (eP_ne_zero k _) x

lemma projK_smul (y : S2) (a : ℂ) (x : C2) : projK k y (a • x) = a • projK k y x := by
  unfold projK
  split_ifs <;> exact prj_smul _ a x

lemma contDiff_prj_eP : ContDiff ℝ ∞ fun z => prj (eP k z) :=
  contDiff_prj (contDiff_of_differentiable (differentiable_eP k)) (eP_ne_zero k)

lemma contDiff_prj_eM : ContDiff ℝ ∞ fun w => prj (eM k w) :=
  contDiff_prj (contDiff_of_differentiable (differentiable_eM k)) (eM_ne_zero k)

theorem isSmoothMat_projK : IsSmoothMat (projK k) := by
  refine nodeSec_contMDiff_of_charts ?_ ?_
  · have : (projK k ∘ nodeU_chart.symm) = fun w => prj (eM k w) := funext (projK_tau k)
    rw [this]; exact contDiff_prj_eM k
  · have : (projK k ∘ sig.symm) = fun z => prj (eP k z) := funext (projK_sig k)
    rw [this]; exact contDiff_prj_eP k

lemma projK_holo_chart {s : ℝ} (hs : s ^ 2 = 1) {e : ℂ → C2} (he : Differentiable ℂ e)
    (hne : ∀ z, e z ≠ 0) (hcomp : ∀ z, projK k ((holChart s hs).symm z) = prj (e z)) (z : ℂ)
    (x : C2) (v : E2) :
    projK k ((holChart s hs).symm z) (zConj J0C (projK k) ((holChart s hs).symm z) x v) =
      zConj J0C (projK k) ((holChart s hs).symm z) x v := by
  set y := (holChart s hs).symm z
  rw [← DtauS_DsigS s hs z v]
  set c := DsigS s hs y v
  have hsm := isSmoothMat_projK k
  have hD : ∀ c', dC (projK k) y (DtauS s hs z c') x =
      fderiv ℝ (fun z' => prj (e z') x) z c' := by
    intro c'
    refine (mfderiv_apply_const hsm y x (DtauS s hs z c')).symm.trans ?_
    refine iok_mfderiv_chart hs z ?_ (funext fun z' => ?_) c'
    · exact ((hsm.clm_apply contMDiff_const) y).mdifferentiableAt (by simp)
    · change projK k ((holChart s hs).symm z') x = prj (e z') x
      rw [hcomp]
  have hj : sphere3.j.J y (DtauS s hs z c) = DtauS s hs z (Complex.I * c) :=
    (DtauS_I s hs z c).symm
  change projK k y ((1 / 2 : ℝ) • (dC (projK k) y (DtauS s hs z c) x +
      J0C (dC (projK k) y (sphere3.j.J y (DtauS s hs z c)) x))) =
    (1 / 2 : ℝ) • (dC (projK k) y (DtauS s hs z c) x +
      J0C (dC (projK k) y (sphere3.j.J y (DtauS s hs z c)) x))
  rw [hj, hD, hD, show projK k y = prj (e z) from hcomp z, J0C_apply, map_smul, prj_holo he hne]

/-- **`ℓ_k` is a holomorphic subbundle of `S² × ℂ²`.** -/
theorem isHoloProj_projK : IsHoloProj (jC2.J 0) (projK k) where
  smooth := isSmoothMat_projK k
  idem y := by ext1 x; exact projK_idem k y x
  comm y := by ext1 x; exact (projK_smul k y Complex.I x).symm
  holo y x v := by
    by_cases hy : y = pt 2
    · subst hy
      rw [← tauM_zero]
      exact projK_holo_chart k (s := -1) (by norm_num) (differentiable_eM k) (eM_ne_zero k)
        (projK_tau k) 0 x v
    · rw [← sig.left_inv ((mem_sig_source_iff y).2 hy)]
      exact projK_holo_chart k (s := 1) (by norm_num) (differentiable_eP k) (eP_ne_zero k)
        (projK_sig k) _ x v

/-! ## 4. The holomorphic sections `xiK k c` of `O(k)` -/

/-- The vector `(0, p(z))` at `σ⁻¹(z)`, `(−q(0), 0)` at `e₂`. -/
def vK (c : Fin (k + 1) → ℂ) (y : S2) : C2 :=
  if y = pt 2 then vec2 (-hq k c 0) 0 else vec2 0 (hp k c (sig y))

/-- **The section of `ker projK` with quotient coordinate `p(z) = ∑ cⱼ zʲ`**. -/
def xiK (c : Fin (k + 1) → ℂ) (y : S2) : C2 := vK k c y - projK k y (vK k c y)

lemma sub_prj_eq {e a b : C2} {t : ℂ} (he : e ≠ 0) (h : a - b = t • e) :
    a - prj e a = b - prj e b := by
  have ha : a = b + t • e := by rw [← h]; abel
  rw [ha, map_add, prj_smul_self he]; abel

lemma xiK_sig (c : Fin (k + 1) → ℂ) (z : ℂ) :
    xiK k c (sig.symm z) = vec2 0 (hp k c z) - prj (eP k z) (vec2 0 (hp k c z)) := by
  rw [xiK, projK_sig, vK, if_neg (sig_symm_ne z), sig_sig_symm]

lemma xiK_tau (c : Fin (k + 1) → ℂ) (w : ℂ) :
    xiK k c (tauM w) = vec2 (-hq k c w) 0 - prj (eM k w) (vec2 (-hq k c w) 0) := by
  rw [xiK, projK_tau]
  by_cases hw : w = 0
  · subst hw; rw [vK, tauM_zero, if_pos rfl]
  rw [vK, tauM_ne hw, if_neg (sig_symm_ne _), sig_sig_symm]
  refine sub_prj_eq (eM_ne_zero k w) (t := (w⁻¹) ^ k * hq k c w) (C2_ext ?_ ?_)
  · simp only [eM, PiLp.sub_apply, vec2_apply_zero, PiLp.smul_apply, smul_eq_mul]
    rw [inv_pow]
    field_simp
    ring
  · simp only [eM, PiLp.sub_apply, vec2_apply_one, PiLp.smul_apply, smul_eq_mul, mul_one,
      sub_zero]
    exact hp_inv k c hw

lemma projK_xiK (c : Fin (k + 1) → ℂ) (y : S2) : projK k y (xiK k c y) = 0 := by
  rw [xiK, map_sub, projK_idem, sub_self]

lemma differentiable_gP (c : Fin (k + 1) → ℂ) : Differentiable ℂ fun z => vec2 0 (hp k c z) :=
  differentiable_vec2 (differentiable_const _) (differentiable_hp k c)

lemma differentiable_gM (c : Fin (k + 1) → ℂ) :
    Differentiable ℂ fun w => vec2 (-hq k c w) 0 :=
  differentiable_vec2 (differentiable_hq k c).neg (differentiable_const _)

theorem contMDiff_xiK (c : Fin (k + 1) → ℂ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ (xiK k c) := by
  refine nodeSec_contMDiff_of_charts ?_ ?_
  · have : (xiK k c ∘ nodeU_chart.symm) =
        fun w => vec2 (-hq k c w) 0 - prj (eM k w) (vec2 (-hq k c w) 0) := funext (xiK_tau k c)
    rw [this]
    have hg := contDiff_of_differentiable (differentiable_gM k c)
    exact hg.sub ((contDiff_prj_eM k).clm_apply hg)
  · have : (xiK k c ∘ sig.symm) =
        fun z => vec2 0 (hp k c z) - prj (eP k z) (vec2 0 (hp k c z)) := funext (xiK_sig k c)
    rw [this]
    have hg := contDiff_of_differentiable (differentiable_gP k c)
    exact hg.sub ((contDiff_prj_eP k).clm_apply hg)

lemma vK_add (c c' : Fin (k + 1) → ℂ) (y : S2) : vK k (c + c') y = vK k c y + vK k c' y := by
  unfold vK
  split_ifs
  · refine C2_ext ?_ ?_ <;> simp [hq_add]; ring
  · refine C2_ext ?_ ?_ <;> simp [hp_add]

lemma vK_smul (r : ℝ) (c : Fin (k + 1) → ℂ) (y : S2) : vK k (r • c) y = r • vK k c y := by
  unfold vK
  split_ifs
  · refine C2_ext ?_ ?_ <;> simp [hq_smul, Complex.real_smul]
  · refine C2_ext ?_ ?_ <;> simp [hp_smul, Complex.real_smul]

lemma xiK_add (c c' : Fin (k + 1) → ℂ) : xiK k (c + c') = xiK k c + xiK k c' := by
  funext y; simp only [xiK, vK_add, map_add, Pi.add_apply]; abel

lemma xiK_smul (r : ℝ) (c : Fin (k + 1) → ℂ) : xiK k (r • c) = r • xiK k c := by
  funext y; simp only [xiK, vK_smul, map_smul, Pi.smul_apply, smul_sub]

/-- **`xiK k c` is holomorphic as a section of the quotient**, in a chart. -/
lemma quotDbar_chart {s : ℝ} (hs : s ^ 2 = 1) {ξ : S2 → C2}
    (hξ : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, C2) ξ) {e g : ℂ → C2} (he : Differentiable ℂ e)
    (hne : ∀ z, e z ≠ 0) (hg : Differentiable ℂ g)
    (hP : ∀ z, projK k ((holChart s hs).symm z) = prj (e z))
    (hcomp : ξ ∘ (holChart s hs).symm = fun z => g z - prj (e z) (g z)) (z : ℂ) (v : E2) :
    projF (X := sphere3) J0C (dForm (X := sphere3) ξ) ((holChart s hs).symm z) v -
      projK k ((holChart s hs).symm z)
        (projF (X := sphere3) J0C (dForm (X := sphere3) ξ) ((holChart s hs).symm z) v) = 0 := by
  rw [← DtauS_DsigS s hs z v, iok_projF_chart hξ hs hcomp, hP, map_smul, ← smul_sub,
    quot_holo he hne hg, smul_zero]

theorem quotDbar_xiK (c : Fin (k + 1) → ℂ) (y : S2) :
    projF (X := sphere3) J0C (dForm (X := sphere3) (xiK k c)) y -
      (projK k y).comp (projF (X := sphere3) J0C (dForm (X := sphere3) (xiK k c)) y) = 0 := by
  have hmd : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, C2) (xiK k c) :=
    (contMDiff_xiK k c).mdifferentiable (by simp)
  ext1 v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply]
  by_cases hy : y = pt 2
  · subst hy
    rw [← tauM_zero]
    exact quotDbar_chart k (s := -1) (by norm_num) hmd (differentiable_eM k) (eM_ne_zero k)
      (differentiable_gM k c) (projK_tau k) (funext (xiK_tau k c)) 0 v
  · rw [← sig.left_inv ((mem_sig_source_iff y).2 hy)]
    exact quotDbar_chart k (s := 1) (by norm_num) hmd (differentiable_eP k) (eP_ne_zero k)
      (differentiable_gP k c) (projK_sig k) (funext (xiK_sig k c)) _ v

/-! ## 5. The kernel of `D_k` -/

section Kernel

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The Cauchy–Riemann operator of `O(k)`**: `D_k = (1 − projK) ∂̄` on the sections of
`ker projK ≅ O(k)` (`GWMemoir.iokOp`). -/
abbrev okOp : ScOperator (iokSec jC2 A δ h0 hmono (isHoloProj_projK k))
    (iokFib jC2 A δ h0 hmono (isHoloProj_projK k)) :=
  iokOp jC2 A G δ h0 hmono (isHoloProj_projK k)

lemma isContSection_of_contMDiff {ξ : S2 → C2} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ ξ) :
    IsContSection (X := sphere3) (fun _ => (0 : C2)) ξ := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, C2)) (0 : C2))]
  exact hξ.continuous.continuousAt

/-- `xiK k c` in `H^{3,δ₀}_c(S², ℂ²)`. -/
def xiSec (c : Fin (k + 1) → ℂ) : (secSc A δ h0 hmono) 0 :=
  ⟨smoothBlocks A δ h0 hmono (contMDiff_xiK k c), smoothBlocks_mem A δ h0 hmono _⟩

lemma mulLvl_xiSec (c : Fin (k + 1) → ℂ) :
    mulLvl A δ h0 hmono (isSmoothMat_projK k) 0 (xiSec k A δ h0 hmono c) = 0 := by
  apply Subtype.ext
  refine (mulLvl_val A δ h0 hmono (isSmoothMat_projK k) 0 _).trans ?_
  have h := isRep_mulSec A δ h0 hmono (isSmoothMat_projK k)
    (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c))
  have hz : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y : sphere3.S => projK k y (xiK k c y)) 0 := by
    convert isRep_zero (A := A) (δ := δ) (h0 := h0) (hmono := hmono) using 1
    funext y
    exact projK_xiK k c y
  exact isRep_unique rfl h hz

/-- `xiK k c` as a section of `ker projK`. -/
def xiSecK (c : Fin (k + 1) → ℂ) : (iokSec jC2 A δ h0 hmono (isHoloProj_projK k)) 0 :=
  ⟨xiSec k A δ h0 hmono c,
    (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 (mulLvl_xiSec k A δ h0 hmono c)⟩

/-- **`xiK k c` lies in the kernel of `D_k`.** -/
theorem okOp_xiSecK (c : Fin (k + 1) → ℂ) :
    okOp k A G δ h0 hmono 0 (xiSecK k A δ h0 hmono c) = 0 := by
  apply Subtype.ext
  change crSc jC2 G δ h0 hmono 0 (xiSec k A δ h0 hmono c) -
    iokMulF jC2 A δ h0 hmono (isHoloProj_projK k) 0
      (crSc jC2 G δ h0 hmono 0 (xiSec k A δ h0 hmono c)) = 0
  apply Subtype.ext
  have hc := isContSection_of_contMDiff (contMDiff_xiK k c)
  have hr := isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c)
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (jC2.J 0)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (isSmoothMat_projK k) h1
  have h3 := h1.sub h2
  have hz : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (projF (jC2.J 0) (dForm (X := sphere3) (xiK k c)) - fun y : sphere3.S =>
        (projK k y).comp (projF (jC2.J 0) (dForm (X := sphere3) (xiK k c)) y)) 0 := by
    convert isFormRep_zero (A := A) (δ := δ) (h0 := h0) (hmono := hmono) using 1
    funext y
    exact quotDbar_xiK k c y
  rw [crSc_zero]
  exact h3.unique hz

/-- `xiK k c` in the kernel of `D_k`. -/
def xiKer (c : Fin (k + 1) → ℂ) : LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap :=
  ⟨xiSecK k A δ h0 hmono c, okOp_xiSecK k A G δ h0 hmono c⟩

lemma piP_xiK_sig (c : Fin (k + 1) → ℂ) (z : ℂ) : piP k z (xiK k c (sig.symm z)) = hp k c z := by
  rw [xiK_sig, piP_sub, piP_prj]; simp [piP]

/-- **A section of `ker projK` with `(1 − projK) ∂̄η = 0` is one of the `xiK k c`**: its quotient
coordinate in the chart `σ` is entire, of growth `O(|z|ᵏ)`, hence a polynomial of degree `≤ k`. -/
theorem eq_xiK_of_holo {η : S2 → C2} (hηc : Continuous η)
    (hd : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, C2) η) (hP : ∀ y, projK k y (η y) = 0)
    (hq : ∀ y v, projF (X := sphere3) J0C (dForm (X := sphere3) η) y v -
      projK k y (projF (X := sphere3) J0C (dForm (X := sphere3) η) y v) = 0) :
    ∃ c, η = xiK k c := by
  set f : ℂ → C2 := fun z => η (sig.symm z)
  have hcomp : η ∘ sig.symm = f := rfl
  have hf : Differentiable ℝ f := fun z => mdifferentiableAt_iff_differentiableAt.1
    ((hd _).comp z (mdifferentiable_holChart_symm 1 (by norm_num) z))
  have hcr : ∀ z c, piP k z (fderiv ℝ f z c + Complex.I • fderiv ℝ f z (Complex.I * c)) = 0 := by
    intro z c
    have h := hq (sig.symm z) (DtauS 1 (by norm_num) z c)
    rw [iok_projF_chart hd (s := 1) (by norm_num) hcomp, projK_sig, map_smul, ← smul_sub] at h
    have h' := sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (by norm_num))
    rw [h']
    exact piP_prj k z _
  obtain ⟨M, hM⟩ := (isCompact_range hηc).isBounded.exists_norm_le
  have hb : ∀ z, ‖piP k z (f z)‖ ≤ M * (1 + ‖z‖ ^ k) := by
    intro z
    have h0' := (PiLp.norm_apply_le (f z) 0).trans (hM _ ⟨_, rfl⟩)
    have h1' := (PiLp.norm_apply_le (f z) 1).trans (hM _ ⟨_, rfl⟩)
    simp only [piP]
    calc ‖f z 1 - z ^ k * f z 0‖ ≤ ‖f z 1‖ + ‖z‖ ^ k * ‖f z 0‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_pow]
      _ ≤ M + ‖z‖ ^ k * M := by gcongr
      _ = M * (1 + ‖z‖ ^ k) := by ring
  obtain ⟨c, hc⟩ := liouville_poly (differentiable_piP k hf hcr) hb
  have hsig : ∀ z, η (sig.symm z) = xiK k c (sig.symm z) := by
    intro z
    refine eq_of_prj_piP k (z := z) ?_ ?_ ?_
    · rw [← projK_sig]; exact hP _
    · rw [← projK_sig]; exact projK_xiK k c _
    · rw [piP_xiK_sig]; exact congrFun hc z
  have hne : ∀ y, y ≠ pt 2 → η y = xiK k c y := fun y hy => by
    rw [← sig.left_inv ((mem_sig_source_iff y).2 hy)]; exact hsig _
  refine ⟨c, funext fun y => ?_⟩
  by_cases hy : y = pt 2
  swap
  · exact hne y hy
  subst hy
  have htc : Continuous tauM := continuous_iff_continuousAt.2 fun w =>
    (mdifferentiable_holChart_symm (-1) (by norm_num) w).continuousAt
  have hx := (contMDiff_xiK k c).continuous
  have he := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hηc.comp htc) (hx.comp htc)
    fun w hw => by
      have hw' : w ≠ 0 := hw
      simp only [Function.comp_apply]
      exact hne _ (by rw [tauM_ne hw']; exact sig_symm_ne _)
  have := congrFun he 0
  simp only [Function.comp_apply, tauM_zero] at this
  exact this

/-- **Every element of the kernel of `D_k` is one of the `xiK k c`.** -/
theorem exists_xiKer (x : LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) :
    ∃ c, xiKer k A G δ h0 hmono c = x := by
  have hP0 : mulLvl A δ h0 hmono (isSmoothMat_projK k) 0 x.1.1 = 0 :=
    (ScBanach.mem_levelSub (secSc A δ h0 hmono)).1 x.1.2
  have hD0 : okOp k A G δ h0 hmono 0 x.1 = 0 := x.2
  obtain ⟨η, hc, hr, hd⟩ := iok_exists_rep (show x.1.1.1 ∈ sectionSpace A δ h0 hmono from x.1.1.2)
  have hηc := continuous_of_isContSection (X := sphere3) (fun _ => rfl) hc
  have hr' := isRep_mulSec A δ h0 hmono (isSmoothMat_projK k) hr
  have hm : mulSecL A δ h0 hmono (isSmoothMat_projK k) 0 x.1.1.1 = 0 := congrArg Subtype.val hP0
  rw [hm] at hr'
  have hz := iok_eq_zero_of_isRep (isContSection_mul (isSmoothMat_projK k) hc) hr'
  have hPη : ∀ y, projK k y (η y) = 0 := fun y => congrFun hz y
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (jC2.J 0)
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (isSmoothMat_projK k) h1
  have h3 := h1.sub h2
  have hzero : linOp sphere3_chartsOnto G δ h0 hmono (jC2.J 0) x.1.1.1 -
      ncGen_mulF δ h0 hmono (isSmoothMat_projK k) 0
        (linOp sphere3_chartsOnto G δ h0 hmono (jC2.J 0) x.1.1.1) = 0 := by
    have h : ((okOp k A G δ h0 hmono 0 x.1).1 : (fibSc jC2 A δ h0 hmono) 0).1 = 0 := by
      rw [hD0]; rfl
    change (crSc jC2 G δ h0 hmono 0 x.1.1 - iokMulF jC2 A δ h0 hmono (isHoloProj_projK k) 0
      (crSc jC2 G δ h0 hmono 0 x.1.1) : (fibSc jC2 A δ h0 hmono) 0).1 = 0 at h
    rw [crSc_zero] at h
    exact h
  rw [hzero] at h3
  have hC : IsSmoothMat fun y => ContinuousLinearMap.id ℝ C2 - projK k y :=
    contMDiff_const.sub (isSmoothMat_projK k)
  have hform : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun y : sphere3.S => (ContinuousLinearMap.id ℝ C2 - projK k y).comp
        (projF (jC2.J 0) (dForm (X := sphere3) η) y)) 0 := by
    convert h3 using 1
    funext y
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      Pi.sub_apply]
  have hq0 := iok_form_eq_zero hC (jC2.J 0) hc hr hform
  have hq : ∀ y v, projF (X := sphere3) J0C (dForm (X := sphere3) η) y v -
      projK k y (projF (X := sphere3) J0C (dForm (X := sphere3) η) y v) = 0 := fun y v => by
    have := congrArg (fun L => L v) (hq0 y)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      zero_apply] at this
    exact this
  obtain ⟨c, hcη⟩ := eq_xiK_of_holo k hηc hd hPη hq
  refine ⟨c, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  exact (isRep_unique rfl (hcη ▸ hr) (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c))).symm

/-- The sections `xiK k c` in the kernel of `D_k`, as a real linear map of `c ∈ ℂ^{k+1}`. -/
def xiKerL : (Fin (k + 1) → ℂ) →ₗ[ℝ] LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap where
  toFun := xiKer k A G δ h0 hmono
  map_add' c c' := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    have h := (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c)).add
      (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c'))
    exact isRep_unique rfl (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k (c + c')))
      ((xiK_add k c c').symm ▸ h)
  map_smul' r c := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    have h := (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c)).smul r
    exact isRep_unique rfl (isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k (r • c)))
      ((xiK_smul k r c).symm ▸ h)

theorem xiKerL_injective : Injective (xiKerL k A G δ h0 hmono) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have h0' : smoothBlocks A δ h0 hmono (contMDiff_xiK k c) = 0 :=
    congrArg (fun t : LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap => t.1.1.1) hc
  have hr := isRep_smoothBlocks A δ h0 hmono (contMDiff_xiK k c)
  rw [h0'] at hr
  have hz := iok_eq_zero_of_isRep (isContSection_of_contMDiff (contMDiff_xiK k c)) hr
  refine hp_eq_zero fun z => ?_
  rw [← piP_xiK_sig, congrFun hz (sig.symm z)]
  change piP k z (0 : C2) = 0
  simp [piP]

/-- **The kernel of `D_k` is `ℂ^{k+1}`**: `c ↦ xiK k c`. -/
def kerOkEquiv : (Fin (k + 1) → ℂ) ≃ₗ[ℝ] LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap :=
  LinearEquiv.ofBijective (xiKerL k A G δ h0 hmono)
    ⟨xiKerL_injective k A G δ h0 hmono, fun x => exists_xiKer k A G δ h0 hmono x⟩

lemma finrank_coef : Module.finrank ℝ (Fin (k + 1) → ℂ) = 2 + 2 * k := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring

end Kernel

/-! ## 6. The index -/

section Index

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The index of `∂̄` on `O(k)` is `2 + 2k`** (Memoir Theorem 4.6, p. 101, for the line bundle
`O(k)` over `S²`: `n(2 − 2g) + 2c₁ = 2 + 2k`), `0 < δ₀`: the Cauchy–Riemann operator `D_k` of
`O(k) ≅ ker projK` is sc-Fredholm of index `2 + 2k`, onto on every level, and every level map
`H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index `2 + 2k`; its kernel is `ℂ^{k+1}`. -/
theorem okOp_index (hδ : 0 < δ 0) :
    IsScFredholm (okOp k A G δ h0 hmono) ∧ scIndex (okOp k A G δ h0 hmono) = 2 + 2 * k ∧
      (∀ m, Surjective (okOp k A G δ h0 hmono m)) ∧
      (∀ m, (okOp k A G δ h0 hmono m).IsFredholm ∧
        fredholmIndex (okOp k A G δ h0 hmono m) = 2 + 2 * k) ∧
      Module.finrank ℝ (LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) = 2 + 2 * k := by
  have : FiniteDimensional ℝ (LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) :=
    (kerOkEquiv k A G δ h0 hmono).finiteDimensional
  have hfin : Module.finrank ℝ (LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) =
      2 + 2 * k := by
    rw [← (kerOkEquiv k A G δ h0 hmono).finrank_eq, finrank_coef]
  have hfinZ : (Module.finrank ℝ (LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) : ℤ) =
      2 + 2 * k := by
    rw [hfin]; push_cast; ring
  obtain ⟨h1, h2, h3⟩ := iokOp_isScFredholm jC2 A G δ h0 hmono (isHoloProj_projK k) hδ
  exact ⟨h1, h2.trans hfinZ, iokOp_surjective jC2 A G δ h0 hmono (isHoloProj_projK k) hδ,
    fun m => ⟨(h3 m).1, (h3 m).2.trans hfinZ⟩, hfin⟩

/-- **`k = 2`: the bundle `O(2) ≅ TS²`, index `6`.** -/
theorem okOp_index_two (hδ : 0 < δ 0) :
    IsScFredholm (okOp 2 A G δ h0 hmono) ∧ scIndex (okOp 2 A G δ h0 hmono) = 6 := by
  obtain ⟨h1, h2, -⟩ := okOp_index 2 A G δ h0 hmono hδ
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- **The hypotheses are satisfiable**: for every `k` there are an atlas and gluing data, and with
`δ_n = n + 1` the operator `D_k` is sc-Fredholm of index `2 + 2k`. -/
theorem okOp_index_witness :
    ∃ (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A),
      IsScFredholm (okOp k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) ∧
      scIndex (okOp k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) = 2 + 2 * k := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := C2) (0 : C2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨h1, h2, -⟩ := okOp_index k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
    (fun a b h => by simpa using h) (by norm_num)
  exact ⟨A, G, h1, h2⟩

end Index

end GWMemoir
