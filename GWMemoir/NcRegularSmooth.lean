import GWMemoir.NcRegular

/-!
# The frozen operator at smooth coefficients is regularizing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
Theorem 4.17 (p. 110), continuing `GWMemoir.NcRegular`, for `sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0`.

At the blocks `v_η` of a smooth section `η` the frozen operator `L_{v_η}` (`ncReg_L`) is the
Cauchy–Riemann operator `C ∂̄_{J(η)}` with the smooth coefficients `C = Γ(η, 0)⁻¹`, `J(η(y))`.  This
is the operator `dbarCR` of `GWMemoir.VarCoeffCRFredholm` with zeroth-order term `0`
(`ncReg_D0`), which is sc-Fredholm of index `4` and regularizing.

* **`ncReg_D0_eq`**: `L_{v_η} = ncReg_D0 η` on `H^{3,δ₀}_c(S², u*TQ)`.  Both represent `C ∂̄_{J(η)} ξ`
  on the smooth `ξ` (`ncReg_isFormRep_L`, `isFormRep_varCR_dbar`), which are dense
  (`ncFull_sectionSpace_sub_closure`).
* **`ncReg_frozenAt_smooth`**: `NcRegFrozenAt m v` whenever `v` lies over `v_η`, `η` smooth;
  **`ncReg_frozenAt_smoothLvl`**: whenever `v` is a smooth point (with `ncFull_smoothPts`).
* **`memoir_proposition_4_7_nonconst_full_of_nonsmooth`**: Proposition 4.7 in full memoir form
  from `NcRegFrozenAt m v` at the points `v` that are not smooth (at the smooth points the
  regularizing clause holds trivially).
* **`ncReg_witness`**: the data exist, `J(w(y))` is not constant along `w = g e₂`, and the frozen
  operator at `v_w` is regularizing on every level.

What is left is `NcRegFrozenAt m v` at the points `v ∈ H^{3+m,δ_m}` that are not smooth, where the
coefficients `g_{kk'}(T_i v)` are of class `(3+m, δ_m)` only.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Smooth

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

/-- **The Cauchy–Riemann operator `ξ ↦ Γ(η, 0)⁻¹ ∂̄_{J(η)} ξ` with smooth coefficients**, as the
sc-operator `dbarCR` of `GWMemoir.VarCoeffCRFredholm` with `C = Γ(η, 0)⁻¹` and zeroth-order term
`0`. -/
def ncReg_D0 : ScOperator (secSc A δ h0 hmono) (fibSc jR4 A δ h0 hmono) :=
  dbarCR jR4 G δ h0 hmono (isSmoothMat_ncC hη) (isSmoothMat_ncC' hη) (ncC'_ncC (η := η))
    (ncC_ncC' (η := η)) isDiscSmooth_zero_E4 isAntiZ_zero_E4

include hη in
/-- `ncReg_D0` represents `C ∂̄_{J(η)} ξ` on the smooth sections. -/
theorem ncReg_isFormRep_D0 {ξ : Section Euc4 sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsFormRep (fun y => ncGinv (η y 2) ∘L dbarVar (ncJv η) ξ y)
      (ncReg_D0 G δ h0 hmono hη 0 (ncFull_pt δ h0 hmono hξ)).1 := by
  have h := isFormRep_varCR_dbar jR4 G δ h0 hmono (isSmoothMat_ncC hη) (isSmoothMat_ncC' hη)
    (ncC'_ncC (η := η)) (ncC_ncC' (η := η)) isDiscSmooth_zero_E4 isAntiZ_zero_E4
    (ncC_conj (η := η)) hξ
  have e : (fun y => (ncC η y).comp (dbarVar (ncJv η) ξ y) +
      (0 : sphere3.S → Euc4 →L[ℝ] E2 →L[ℝ] Euc4) y (ξ y)) =
      fun y => ncGinv (η y 2) ∘L dbarVar (ncJv η) ξ y := by
    funext y
    simp only [Pi.zero_apply, zero_apply, add_zero]
    rfl
  rw [e] at h
  exact h

lemma ncReg_isContSection {ξ : Section Euc4 sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsContSection (fun _ : sphere3.S => (0 : Euc4)) ξ := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : Euc4))]
  exact hξ.continuous.continuousAt

include hη in
/-- **At the blocks of a smooth `η`, the frozen operator is `ncReg_D0 η`** on
`H^{3,δ₀}_c(S², u*TQ)`. -/
theorem ncReg_D0_eq (x : (secSc A δ h0 hmono) 0) :
    (ncReg_D0 G δ h0 hmono hη 0 x).1 =
      ncReg_L G δ h0 hmono 0 (ncFull_pt δ h0 hmono hη).1 x.1 := by
  have key : ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) 0).subtypeL.comp
      (ncReg_D0 G δ h0 hmono hη 0) =
      (ncReg_L G δ h0 hmono 0 (ncFull_pt δ h0 hmono hη).1).comp
        ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL := by
    set s : Set ((secSc A δ h0 hmono) 0) := {x | x.1 ∈ ncFull_smoothSet A δ h0 hmono}
    have hd : Dense s := by
      refine Subtype.dense_iff.2 fun x hx => ?_
      refine closure_mono (fun v hv => ?_) (ncFull_sectionSpace_sub_closure A δ h0 hmono hx)
      obtain ⟨ξ, hξ, rfl⟩ := hv
      exact ⟨⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩, ⟨ξ, hξ, rfl⟩, rfl⟩
    refine ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span) fun x hx => ?_
    obtain ⟨ξ, hξ, hxξ⟩ := hx
    have e : x = ncFull_pt δ h0 hmono hξ := Subtype.ext hxξ
    subst e
    exact (ncReg_isFormRep_D0 G δ h0 hmono hη hξ).unique
      (ncReg_isFormRep_L G δ h0 hmono (ncReg_isContSection hξ)
        (isRep_smoothBlocks A δ h0 hmono hη) (isRep_smoothBlocks A δ h0 hmono hξ))
  exact congrArg (fun L => L x) key

include hη in
/-- **`ncReg_D0 η` is sc-Fredholm of index `4`, every level map is Fredholm of index `4`, and it
is regularizing** (`0 < δ₀`). -/
theorem ncReg_D0_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (ncReg_D0 G δ h0 hmono hη) ∧ scIndex (ncReg_D0 G δ h0 hmono hη) = 4 ∧
      (∀ m, (ncReg_D0 G δ h0 hmono hη m).IsFredholm ∧
        fredholmIndex (ncReg_D0 G δ h0 hmono hη m) = 4) ∧
      (ncReg_D0 G δ h0 hmono hη).IsRegularizing := by
  have h := dbarCR_isScFredholm jR4 G δ h0 hmono (isSmoothMat_ncC hη) (isSmoothMat_ncC' hη)
    (ncC'_ncC (η := η)) (ncC_ncC' (η := η)) isDiscSmooth_zero_E4 isAntiZ_zero_E4 hδ
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

include hη in
/-- **The frozen operator at smooth coefficients is regularizing**: `NcRegFrozenAt m v` whenever
`v` lies over the blocks of a smooth `η` (`0 < δ₀`). -/
theorem ncReg_frozenAt_smooth (hδ : 0 < δ 0) {m : ℕ} {v : (secSc A δ h0 hmono) m}
    (hv : (secSc A δ h0 hmono).toBase m v = ncFull_pt δ h0 hmono hη) :
    NcRegFrozenAt G δ h0 hmono m v := by
  intro ξ hL
  obtain ⟨y, hy⟩ := hL
  rw [ncReg_toBase_L, ← secSc_coe_toBase, ← secSc_coe_toBase, hv,
    ← ncReg_D0_eq G δ h0 hmono hη] at hy
  have hmem : y ∈ (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) (m + 1) := by
    rw [ScBanach.mem_levelSub, hy]
    exact (ncReg_D0 G δ h0 hmono hη 0 ((secSc A δ h0 hmono).toBase m ξ)).2
  refine (ncReg_D0_isScFredholm G δ h0 hmono hη hδ).2.2.2 (m + 1) _
    ⟨show (fibSc jR4 A δ h0 hmono) (m + 1) from ⟨y, hmem⟩, ?_⟩
  apply Subtype.ext
  rw [fibSc_coe_toBase]
  exact hy

/-- **`NcRegFrozenAt` holds at every smooth point** (`0 < δ₀`): a smooth point is the tuple of
blocks of a smooth section (`ncFull_smoothPts`). -/
theorem ncReg_frozenAt_smoothLvl (hδ : 0 < δ 0) {m : ℕ} {v : (secSc A δ h0 hmono) m}
    (hs : v ∈ (secSc A δ h0 hmono).smoothLvl m) : NcRegFrozenAt G δ h0 hmono m v := by
  obtain ⟨η', hη', e⟩ := ncFull_smoothPts δ h0 hmono _ hs
  exact ncReg_frozenAt_smooth G δ h0 hmono hη' hδ e

/-- **Memoir Proposition 4.7, p. 102, in full memoir form, from `NcRegFrozenAt` at the points that
are not smooth.**  At a smooth point the regularizing clause holds trivially. -/
theorem memoir_proposition_4_7_nonconst_full_of_nonsmooth
    (h : ∀ (m : ℕ) (v : (secSc A δ h0 hmono) m), v ∉ (secSc A δ h0 hmono).smoothLvl m →
      NcRegFrozenAt G δ h0 hmono m v) :
    Prop_4_7 univ (ncBlock_F G δ h0 hmono) := by
  refine ⟨ncFull_isScSmooth G δ h0 hmono, fun m x _ hfx => ?_⟩
  by_cases hs : x ∈ (secSc A δ h0 hmono).smoothLvl m
  · exact (secSc A δ h0 hmono).mem_smoothLvl_iff.1 hs (m + 1)
  · exact ncReg_regularizing_of G δ h0 hmono (h m x hs) hfx

end Smooth

/-- **Witness**: an atlas and gluing data exist; for them, with the weights `δ_n = n + 1`, the
section is its own frozen operator applied to itself on every level, `J(w(y))` is not constant along
`w = g e₂`, and the frozen operator at the blocks of `w` is the sc-Fredholm operator `ncReg_D0 w` of
index `4` and is regularizing on every level. -/
theorem ncReg_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      (∀ n (v : (blocks A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) n),
        ncBlock_FL G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono n v =
          ncReg_L G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono n v v) ∧
      (∃ y₁ y₂ : sphere3.S, ncJv ncW y₁ ≠ ncJv ncW y₂) ∧
      (∀ x : (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 0,
        (ncReg_D0 G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW 0 x).1 =
          ncReg_L G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono 0
            (ncFull_pt ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW).1 x.1) ∧
      IsScFredholm (ncReg_D0 G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW) ∧
      scIndex (ncReg_D0 G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW) = 4 ∧
      ∀ m, NcRegFrozenAt G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono m
        (ncFull_ptL ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW m) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hF := ncReg_D0_isScFredholm G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW
    ncFull_δ_pos
  refine ⟨A, G, fun n v => ncReg_FL_eq G _ _ _ n v, ?_,
    ncReg_D0_eq G _ _ _ contMDiff_ncW, hF.1, hF.2.1, fun m =>
      ncReg_frozenAt_smooth G _ _ _ contMDiff_ncW ncFull_δ_pos
        (ncFull_toBase_ptL _ _ _ contMDiff_ncW m)⟩
  obtain ⟨-, -, -, -, h, -⟩ := ncFull_witness
  exact h

end GWMemoir
