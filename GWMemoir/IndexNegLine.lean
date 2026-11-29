import GWMemoir.IndexNegSub
import GWMemoir.IndexOkSphere

/-!
# The index of `∂̄` on the line bundles `O(−k)` over the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), for
the line bundle `O(−k)` over `S²` (`n = 1`, `g = 0`, `c₁ = −k`): the index of the real
Cauchy–Riemann operator is `n(2 − 2g) + 2c₁ = 2 − 2k`.

The bundle `O(−k)` is the holomorphic subbundle `L_k = im projK` of `S² × ℂ²` spanned by
`(1, z^k)` over `ℂ` and by `(w^k, 1)` near `∞`, `w = 1/z` (`GWMemoir.IndexOkSphere`); its quotient
`ℂ²/L_k ≅ ker projK` is `O(k)`.  The operator `D_{−k}` is `∂̄_{J₀}` on the sections of `L_k`
(`GWMemoir.inegOp`).

* **`negOp_index`**: `D_{−k}` is sc-Fredholm of index `2 − 2k`, and every level map
  `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index `2 − 2k`.  By `GWMemoir.inegOp_isScFredholm`
  the index is `dim ℂ² − dim ker D_k = 4 − (2 + 2k)`.
* **`negOp_kernel_coker`**: for `k ≥ 1` the kernel of `D_{−k}` is `0` (a constant section of
  `S² × ℂ²` with values in `L_k` vanishes, since `L_k` is `ℂ(1, 0)` at `0` and `ℂ(0, 1)` at
  `∞`), and the cokernel has real dimension `2(k − 1)`.
* `negOp_index_witness`: the hypotheses are satisfiable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable (k : ℕ)

lemma finrank_C2 : Module.finrank ℝ C2 = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ C2, Complex.finrank_real_complex, finrank_euclideanSpace]
  simp

section Line

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The Cauchy–Riemann operator of `O(−k)`**: `D_{−k} = ∂̄` on the sections of
`im projK ≅ O(−k)` (`GWMemoir.inegOp`). -/
abbrev negOp : ScOperator (inegSec jC2 A δ h0 hmono (isHoloProj_projK k))
    (inegFib jC2 A δ h0 hmono (isHoloProj_projK k)) :=
  inegOp jC2 A G δ h0 hmono (isHoloProj_projK k)

instance negOp_kerQ_fd :
    FiniteDimensional ℝ (inegKQ jC2 A G δ h0 hmono (isHoloProj_projK k)) :=
  (kerOkEquiv k A G δ h0 hmono).finiteDimensional

/-- **The index of `∂̄` on `O(−k)` is `2 − 2k`** (Memoir Theorem 4.6, p. 101, for the line bundle
`O(−k)` over `S²`: `n(2 − 2g) + 2c₁ = 2 − 2k`), `0 < δ₀`: the operator `D_{−k}` is sc-Fredholm
of index `2 − 2k`, and every level map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index
`2 − 2k`. -/
theorem negOp_index (hδ : 0 < δ 0) :
    IsScFredholm (negOp k A G δ h0 hmono) ∧ scIndex (negOp k A G δ h0 hmono) = 2 - 2 * k ∧
      ∀ m, (negOp k A G δ h0 hmono m).IsFredholm ∧
        fredholmIndex (negOp k A G δ h0 hmono m) = 2 - 2 * k := by
  obtain ⟨h1, h2, h3, -⟩ := inegOp_isScFredholm jC2 A G δ h0 hmono (isHoloProj_projK k) hδ
  have hQ : Module.finrank ℝ (inegKQ jC2 A G δ h0 hmono (isHoloProj_projK k)) = 2 + 2 * k :=
    (okOp_index k A G δ h0 hmono hδ).2.2.2.2
  have he : (Module.finrank ℝ C2 : ℤ) -
      Module.finrank ℝ (inegKQ jC2 A G δ h0 hmono (isHoloProj_projK k)) = 2 - 2 * k := by
    rw [finrank_C2, hQ]; push_cast; ring
  exact ⟨h1, h2.trans he, fun m => ⟨(h3 m).1, (h3 m).2.trans he⟩⟩

/-- A constant vector `c` with `projK k y c = c` for every `y` vanishes, `k ≥ 1`. -/
lemma eq_zero_of_projK_const (hk : 1 ≤ k) {c : C2} (h : ∀ y, projK k y c = c) : c = 0 := by
  have hz : (0 : ℂ) ^ k = 0 := zero_pow (by omega)
  obtain ⟨a, ha⟩ := prj_eq_smul (eP k 0) c
  obtain ⟨b, hb⟩ := prj_eq_smul (eM k 0) c
  have h1 : c = a • eP k 0 := by rw [← ha, ← projK_sig k 0, h]
  have h2 : c = b • eM k 0 := by rw [← hb, ← projK_tau k 0, h]
  refine C2_ext ?_ ?_
  · rw [h2]; simp [eM, hz]
  · rw [h1]; simp [eP, hz]

/-- **For `k ≥ 1` the kernel of `D_{−k}` is `0`**: an element of the kernel is a constant
section of `S² × ℂ²` with values in `L_k` (`crSc_ker`). -/
theorem negOp_ker_eq_bot (hk : 1 ≤ k) :
    inegKL jC2 A G δ h0 hmono (isHoloProj_projK k) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun l hl => ?_
  have hD : crSc jC2 G δ h0 hmono 0 l.1 = 0 := congrArg Subtype.val hl
  obtain ⟨c, hc⟩ := crSc_ker jC2 G δ h0 hmono 0 l.1 hD
  have hcst : l.1 = cstSc0 δ h0 hmono c := Subtype.ext hc
  have hPl : mulLvl A δ h0 hmono (isSmoothMat_projK k) 0 l.1 = l.1 :=
    (mem_inegSec0 jC2 A δ h0 hmono (isHoloProj_projK k)).1 l.2
  have hr0 := isRep_constBlocks (δ := δ) (h0 := h0) (hmono := hmono) A c
  have hr1 := isRep_mulSec A δ h0 hmono (isSmoothMat_projK k) hr0
  have hcc : IsContSection (X := sphere3) (fun _ => (0 : C2)) (fun _ => c) :=
    isContSection_of_contMDiff contMDiff_const
  have hval : mulSecL A δ h0 hmono (isSmoothMat_projK k) 0 (constBlocks A δ h0 hmono c) =
      constBlocks A δ h0 hmono c := by
    have hc' : (l.1 : (secSc A δ h0 hmono) 0).1 = constBlocks A δ h0 hmono c := hc
    have h3 : mulSecL A δ h0 hmono (isSmoothMat_projK k) 0 (l.1 : (secSc A δ h0 hmono) 0).1 =
        (l.1 : (secSc A δ h0 hmono) 0).1 := congrArg Subtype.val hPl
    rw [hc'] at h3
    exact h3
  rw [hval] at hr1
  have hfun := eq_of_isRep rfl (fun _ => rfl) (isContSection_mul (isSmoothMat_projK k) hcc) hcc
    hr1 hr0
  have hc0 : c = 0 := eq_zero_of_projK_const k hk fun y => congrFun hfun y
  refine Subtype.ext ?_
  rw [hcst, hc0, map_zero]
  rfl

/-- **For `k ≥ 1`, `ker D_{−k} = 0` and `dim coker D_{−k} = 2(k − 1)`** (`0 < δ₀`). -/
theorem negOp_kernel_coker (hδ : 0 < δ 0) (hk : 1 ≤ k) :
    Module.finrank ℝ (inegKL jC2 A G δ h0 hmono (isHoloProj_projK k)) = 0 ∧
      Module.finrank ℝ (inegCL jC2 A G δ h0 hmono (isHoloProj_projK k)) = 2 * (k - 1) := by
  have hK : Module.finrank ℝ (inegKL jC2 A G δ h0 hmono (isHoloProj_projK k)) = 0 := by
    rw [negOp_ker_eq_bot k A G δ h0 hmono hk, finrank_bot]
  obtain ⟨-, -, -, hdim⟩ := inegOp_isScFredholm jC2 A G δ h0 hmono (isHoloProj_projK k) hδ
  have hQ : Module.finrank ℝ (inegKQ jC2 A G δ h0 hmono (isHoloProj_projK k)) = 2 + 2 * k :=
    (okOp_index k A G δ h0 hmono hδ).2.2.2.2
  rw [hK, hQ, finrank_C2] at hdim
  exact ⟨hK, by omega⟩

end Line

/-- **The hypotheses are satisfiable**: for every `k` there are an atlas and gluing data, and with
`δ_n = n + 1` the operator `D_{−k}` is sc-Fredholm of index `2 − 2k`; for `k ≥ 1` its kernel is
`0` and its cokernel has dimension `2(k − 1)`. -/
theorem negOp_index_witness :
    ∃ (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A),
      IsScFredholm (negOp k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) ∧
      scIndex (negOp k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h)) = 2 - 2 * k ∧
      (1 ≤ k → Module.finrank ℝ (inegCL jC2 A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) (isHoloProj_projK k)) = 2 * (k - 1)) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := C2) (0 : C2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨h1, h2, -⟩ := negOp_index k A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
    (fun a b h => by simpa using h) (by norm_num)
  exact ⟨A, G, h1, h2, fun hk => (negOp_kernel_coker k A G (fun n : ℕ => (n : ℝ) + 1)
    (by norm_num) (fun a b h => by simpa using h) (by norm_num) hk).2⟩

end GWMemoir
